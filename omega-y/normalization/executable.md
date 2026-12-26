# 从自然数列到可执行的标准化定理

[ScaleNormalization.lean](lean/ScaleNormalization.lean) 中的 `normalize` 以任意合法的原式 $s$ 为输入，返回另一个合法的原式。定理 `normalization` 同时断言三件事。

* 结果属于由种子生成的标准式。
* 结果的原生展开秩与 $s$ 相同。
* 任何具有这两个性质的原式都与结果逐项相同。

第一个断言排除了只返回输入的做法。第二个断言涉及所有展开选择，并不要求每一步基本列逐项相同。最后一个断言保证不同保秩策略只要得到了标准式，输出必然一致。由 `normalize_iso`，两个输入得到相同的结果，当且仅当把各自的全部真后裔按字典序排列所得的良序同构。

## 一、输入和祖先表

在[地址模型](addresses.md)中，令 $B_j$ 是第 $j$ 列所有成立的位 $(h,i)$ 构成的集合，$i<j$，$h$ 在第 $i$ 列可用。程序用有限列表记录它们。列表先后顺序及同一位出现的次数都没有语义。`Records` 指定列数和每个成员关系都与抽象表一致，见 [ScaleAlgoBits.lean](lean/ScaleAlgoBits.lean)。

对于非空前缀，附加数值 1 所得的新列为空。每加 1，按当前列找下一根及下一可用地址，接上此前的祖先关系。[ScaleAlgoSuccessor.lean](lean/ScaleAlgoSuccessor.lean) 的 `up_column` 证明这与原生新列的前驱关系互逆。对末项和列数各作一次归纳，[ScaleAlgoEncode.lean](lean/ScaleAlgoEncode.lean) 的 `input_ok` 就给出原序列整张表的成员关系。空式和单列式各有单独的基例。

## 二、程序为何一定返回

[ScaleAlgoCore.lean](lean/ScaleAlgoCore.lean) 的 `core_ok` 把返回值分成两种。返回空选项意味着表满足[全部返回判据](returns.md)。返回新表意味着此次扫描找到了最早失配及其最短控制周期，并真的执行了一次带保护的 `CoreStep`。具体分支由 [ScaleAlgoChange.lean](lean/ScaleAlgoChange.lean) 的 `change_ok` 对照[抽象改写](lean/ScaleRewrite.lean)逐一核实。包括投影、分列和补末孩子，程序不必提前知道秩。

用包含一张表和合法性证明的状态进行循环。由成员关系的双向等价，一张程序表至多表示一张抽象表。把 `CoreStep` 的良基性沿这个对应搬到程序状态上，即得 [ScaleAlgoState.lean](lean/ScaleAlgoState.lean) 的 `states_wf`。这使得 Lean 可以接受递归调用。每次改写后，程序把新表去重并存入数组。`Records.cache` 证明这些操作不改变其意义。

`run_ok` 对状态作良基归纳。归纳不变量为当前表由输入表经有限次保秩改写到达。停止分支由返回判据和同秩标准代表的唯一性确定结果。递归分支把刚刚证实的一步接到有限路径末尾。这里不需要最大运行步数，也不需要事先计算宽度上界。

## 三、如何读回数值

从左到右，对位 $(h,i)$ 计算权重
\[
 w(h,i)=1+\sum_{(g,t)\in B_i,\;g>h}w(g,t).
\]
求和中 $t<i$，所以这只是有限递推。第 $j$ 列读数为
\[
 v_j=1+\sum_{(g,t)\in B_j}w(g,t).
\]
两个和都按集合求和。实现见 [ScaleAlgoMass.lean](lean/ScaleAlgoMass.lean)。

设 $(H,y)$ 是末列 $B_x$ 的峰位，降一次后的末列为 $D$。在 $y$ 左边，降后恢复第 $y$ 列的全部位，原来则恰含其中不高于 $H$ 的部分。在 $y$ 处只移除了峰位，在 $y$ 右边没有变化。得到两个不交并之间的恒等式
\[
 D\sqcup\{(H,y)\}
   =B_x\sqcup\{(g,t)\in B_y:g>H\}.
\]
代入权重，峰位贡献的和与右端新增部分相消，只余 1。这就证明了一次降低恰好令读数减 1。细节见 [ScaleAlgoBalance.lean](lean/ScaleAlgoBalance.lean) 的 `balance` 和 `mass_step`。再对末项和长度归纳，[ScaleAlgoDecode.lean](lean/ScaleAlgoDecode.lean) 的 `decode_ok` 给出读数与原式逐项相等。

## 四、把三个证明合起来

[ScaleAlgoRun.lean](lean/ScaleAlgoRun.lean) 的 `digits_ok` 用输入正确性、循环正确性和读数正确性证明返回列表等于唯一标准代表的数值列表。`result_eq` 再给出两个合法式相等。数学规格 `normal` 的定义使用经典选择，程序中的数字则全部由列表操作、有限运算和良基递归算出。原生生成判定、秩及其存在唯一性证明不参与结果的计算。

[ScaleExamples.lean](lean/ScaleExamples.lean) 同时运行标准化和独立的原生生成判定。[交叉核对脚本](check-lean.cjs) 可按给定范围，把 Lean 输出与网页默认路径、关闭快捷改写的路径以及原生山脉上的生成检查逐条对照。它覆盖了具体实现中的输入输出约定。脚本通过仍不能代替 JavaScript 和 Lean 对所有输入的程序等价证明。

## 五、直接把数值读成一列

上面的程序要给末项逐次加一。快速程序改用第三节的权重反求整列。先证明它不会在两个相邻来源之间多读或少读一个地址。

列号从 0 开始。固定要恢复的列 $C=B_x$。把它按来源分组，记
\[
 F_i=\{(h,i)\in C\},\qquad
 d_i=1+\sum_{(h,j)\in C,\ j<i} w(h,j).
\]
于是 $d_x=v_x$，且 $d_{i+1}=d_i+\sum_{p\in F_i}w(p)$。当已经处理完来源 $i$ 右方的各组时，知道的正是 $d_{i+1}$。我们需要恢复 $F_i$。以下两个估计是关键。

1. 对任意 $(k,i)\in F_i$，有 $d_i+w(k,i)>v_i$。因为 $B_i$ 中地址不高于 $k$ 的位都由列 $C$ 继承，对应权重已经算入 $d_i$。其余位的权重全算入 $w(k,i)$，还多出 1。
2. 对每个 $i<x$，有 $d_i\le v_i$。对 $i$ 作强归纳。若两列在来源 $i$ 以前相同，则取等号。否则取最右的不同来源 $j<i$。由表的有序性，$C$ 在 $j$ 处的位是 $B_i$ 在该处的真子集。对 $B_i$ 多出的一个位使用第一条，得到 $B_i$ 截至 $j$ 的部分读数严格超过 $v_j$ 加上共有位的权重和。归纳假设给出 $d_j\le v_j$。再把 $j$ 右方直到 $i$ 之前的相同贡献补上即得。

两个估计的形式化见 [ScaleAlgoPartial.lean](lean/ScaleAlgoPartial.lean) 和 [ScaleAlgoCross.lean](lean/ScaleAlgoCross.lean)。令
\[
                 r=\max(0,d_{i+1}-v_i).
\]
由第二条，$F_i$ 的总权重至少为 $r$。若 $F_i$ 非空，对其最后一个地址用第一条，得到删掉这个地址后的总权重严格小于 $r$。

根据 [ScaleAlgoInitial.lean](lean/ScaleAlgoInitial.lean) 的 `fiber_initial`，$F_i$ 必是来源 $i$ 可用地址的一个初段。因此按地址递增累加，第一次达到或超过 $r$ 时取到的正是整个 $F_i$。$r=0$ 时取空段。有限部分去重排序后，还有一列形如 $(i,q)$ 的单字地址，其权重全为 1。若扫完有限部分还差 $u$，直接接上最初的 $u$ 个单字地址。见 [ScaleAlgoMenu.lean](lean/ScaleAlgoMenu.lean)、[ScaleAlgoWalk.lean](lean/ScaleAlgoWalk.lean) 与 [ScaleAlgoGreedy.lean](lean/ScaleAlgoGreedy.lean) 的 `pick_eq`。

要减去的是选中各位的**实际权重和**，它可以严格超过 $r$。减后恰得 $d_i$，可以继续向左。这就由右向左恢复了一列，再由左向右依次恢复整张表。[ScaleAlgoCutoff.lean](lean/ScaleAlgoCutoff.lean) 的 `byWeight_ok` 和 [ScaleAlgoFeed.lean](lean/ScaleAlgoFeed.lean) 的 `quickInput_ok` 分别证明这两次归纳。[ScaleAlgoTotals.lean](lean/ScaleAlgoTotals.lean) 的 `quickRound` 还表明读入后立即输出恰好还原任意合法输入。

## 六、一个控制式怎样找到全局最早的失配

对至少有两列的表，先取第二列为控制列 $m=1$，将这个前缀的末项升一得到 $G$。设它的根列为 $a$、周期为 $m-a$。从 $t=m+1$ 开始，把第 $t-(m-a)$ 列搬移到 $t$ 得到预测列。比较的是祖先表中的整列。每步只会遇到三种情况。

* 相等时保持控制式，检查下一列。
* 实际列较小时，把控制列改成 $t$，将截至 $t$ 的前缀的末项升一，重新计算根和周期。
* 实际列较大时，报告 $t$。若一直没有报告，输入已经标准。

为什么可以不同时跟踪其余控制式？保持如下不变量。$G$ 标准，存在从 $G$ 展开得到的足够长的表 $Z$，其前 $t$ 列与实际输入相同，其后仍满足当前的周期搬移。相等时不变量延长一列。实际列较小时，从 $Z$ 截至 $t$ 的前缀可以通过降低末项得到新的升一式。因此新的控制式仍然标准，可以从它重新构造足够长的 $Z$。实际列较大时，当前控制式给出一个确实失败的返回对。而在 $t$ 以前，实际前缀是标准式的可达前缀，任一更早的失败都会与[返回判据](returns.md)矛盾。

这证明了扫描报告的列就是最早失配列。若走到末尾，同一不变量说明整表可达。长度小于 2 的情形直接判为标准。[ScaleAlgoCursor.lean](lean/ScaleAlgoCursor.lean) 和 [ScaleAlgoSeek.lean](lean/ScaleAlgoSeek.lean) 区分了两件事。`cursor_eq` 确定列，`detect_eq` 再在该列选择最短周期，所得控制数据与逐列枚举的程序相同。单次扫描指确定失败列这一过程。选择周期、复制一列及后续改写仍有各自的开销。

## 七、允许快捷改写，为什么仍能停机

快捷步骤可在两种情况下避开原来的控制位置。

* **收回完整的虚拟副本。** 用末列的峰位给出候选 $m$，重建截至 $m$ 的升一式。核对根列 $a$、末列下标 $m+(m-a)$ 和搬移后的峰地址，并逐列比较整个副本，含最后一列。由前缀归纳，每次比较所依据的搬移都使用正确的较早列。故全部相符时原表就是升一式的虚拟副本。按虚拟复制的秩等式可收回到该升一式。见 [ScaleAlgoFold.lean](lean/ScaleAlgoFold.lean)。
* **改用较后的控制列。** 从右向左尝试较后的控制列 $m$，要求它的第一次差异是实际列较大。还要验证相应的投影前缀升一后能到达控制前缀的升一式。第六节的扫描从任意指定列开始时，若成功就给出这条可达关系。若没有找到符合条件的候选，就使用起初报告的控制列。见 [ScaleAlgoTravel.lean](lean/ScaleAlgoTravel.lean)、[ScaleAlgoLocal.lean](lean/ScaleAlgoLocal.lean) 和 [ScaleAlgoLater.lean](lean/ScaleAlgoLater.lean)。

这两种步骤都属于保秩改写 `Edit`。终止性证明对策略的限制更强，要求最早失配、最短周期和保护规则。程序给快捷改写一个任意自然数 $b$。每次使用就把它减一，减到零时转入有良基证明的循环，直到标准为止。这里的 $b$ 只控制何时切换策略。

对 $b$ 归纳。零时，[ScaleAlgoPolicy.lean](lean/ScaleAlgoPolicy.lean) 的 `protectedLoop_eq` 把剩余循环化归第二节的程序。非零时，若已经标准，就由保秩和唯一性确定结果。否则 `fastPass_ok` 给出一次合法改写，应用归纳假设即可。于是对任意 $b,c$ 和任意合法 $s$，
\[
            N_b(s)=N_c(s)=N_\omega(s).
\]
[ScaleFast.lean](lean/ScaleFast.lean) 的 `budget_independent` 形式化了这个等式。`normalizeFast` 取 $b=2048+64|s|$，`normalizeFast_spec`、`normalizeFast_iso` 和 `normalizeFast_round` 依次给出唯一同秩标准式、真后裔序型及可译输入的往返结果。

在[标准化器](../../ω-Y标准化器.html)中点选最后一个示例。对 `1,4,5,8,18,26,21,31,40,69`，最短周期路径在第一步分列并补末孩子，得到 `1,4,5,8,18,27,9,7,12,27,40,32,47,61,104`。这条路径共 7 步。快捷路径第一步得到 `1,4,5,8,18,26,21,32`，共 3 步。二者都得到 `1,4,5,9`。这个例子也说明，不能靠列数逐步减少来证明终止。

## 八、怎样独立复核网页输出

在两个网页上均可导出记录。[ScaleReview.lean](lean/ScaleReview.lean) 中的 `Claim` 有四种构造方式。对于标准化，要求结果标准且和输入同秩。对于任一方向的互译，要求两端各自标准、各自的秩均等于原输入在来源系统中的秩。以上三种还要核对输入标准性的真值。对于越界，要求不存在同秩的 1-Y 式。

`accept_iff` 证明接受恰好等价于这些条件。正向互译的复核可以用给定的 ω-Y 候选，核对它的标准性再把它反向读回。这省去了重做整个正向搜索的代价。`outside_iff` 进一步把越界精确化为 $\rho(s)\ge\rho(1,4)$。

[文件读取程序](lean/OmegaReview.lean)把导出记录解释为上述断言。检查器不调用网页，它也不会靠网页自己写入的“复核通过”来作结论。定理针对解析出的数学断言。文件格式、浏览器代码、历史记录中的每条说明和运行时环境均不在这个等价定理的断言内。运行命令见[复核指南](README.md)。
