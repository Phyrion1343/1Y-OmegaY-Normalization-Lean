# 1-Y 标准化证明索引

[中文概述](../../1-Y标准化.md) · [离线阅读版](../../1-Y标准化证明.html) · [离线计算器](../../1-Y标准化器.html)

最短的核查路线是先看 [Y1Normalization.lean](Y1Normalization.lean) 的 `normalization` 与 `normalization_order_type`，再查下面列出的定义。主定理中的 $s$ 只具有合法性条件。它没有预设标准性、可达性或有限高度上界，也没有把输出的保秩性当作假设。

## 对照数学定义

| 对象 | 位置 | 要检查的内容 |
| --- | --- | --- |
| 合法式 | [ZeroY/Syntax.lean](../../formalization/ZeroY/Syntax.lean) | `Legal`、`Expr`、`Expr.seed` 只规定语法和种子 |
| 原生 1-Y 展开 | [OneY/Expansion.lean](../../formalization/OneY/Expansion.lean) | `OneY.Numeric.expand` 采用带提升的山脉定义 |
| 一步与可达 | [OneY/Dynamics.lean](../../formalization/OneY/Dynamics.lean) | `Step t s` 表示从 $s$ 一步到 $t$，`ExpansionPath s t` 表示从 $s$ 走有限步到 $t$ |
| 标准式 | [OneY/Dynamics.lean](../../formalization/OneY/Dynamics.lean) | `Generated` 及 `generated_iff_nontrivial_seed`。种子参数 $h$ 代表 $(1,h+1)$，限制 $h>0$ 得到同一集合 |
| 展开良基性 | [ActualWellOrdering.lean](../../formalization/Concrete/OneYTruth/ActualWellOrdering.lean) | `OneYTruth.WellOrdering.expansion_wellFounded` |
| 序数与代表 | [Rank.lean](Rank.lean) | `rank` 是原生一步关系的良基秩，`IsNormalForm s t` 是标准性与秩相等的合取 |
| 可执行入口 | [AlgoLarge.lean](AlgoLarge.lean) | `Machine.normalizeLarge` 输出合法数值式 |
| 总结论 | [Y1Normalization.lean](Y1Normalization.lean) | 标准、同秩、唯一、字典序初段序型、不动点、幂等、一步严格下降和可达区间 |

## 阅读顺序

1. [祖先表与秩](foundations.md)。读 [Code.lean](Code.lean)、[Slide.lean](Slide.lean)、[Tiles.lean](Tiles.lean)、[NativeBridge.lean](NativeBridge.lean) 的 `table_iff`。表的阈值关系保留了提取层和行根列。[OrderedCode.lean](OrderedCode.lean) 给出数值可实现性与唯一性。
2. **上界与存在性。** [Diagonal.lean](Diagonal.lean)、[Cover.lean](Cover.lean)、[TableRank.lean](TableRank.lean) 证明覆盖、弱表的良基性和 `code_rank`。[Existence.lean](Existence.lean) 用 `seed_bound`、`exists_unique_normal` 和 `generated_order_rank` 确定目标对象。这里的 `normalForm` 用选择定义，只作规范。
3. [返回对判据](return-pairs.md)。[ScanPath.lean](ScanPath.lean)、[Scan.lean](Scan.lean) 用可达性证明扫描正确，[Returns.lean](Returns.lean) 的 `return_iff` 证明返回判据等价于标准性。
4. [第一次越界与反向投影](projection.md)。对照 [Gate.lean](Gate.lean)、[Projection.lean](Projection.lean)、[Project.lean](Project.lean) 和 [Projected.lean](Projected.lean)。
5. [局部秩演算](rank-calculus.md) 和 [后段引用与弱化](suffix.md)。[VirtualRank.lean](VirtualRank.lean)、[Sibling.lean](Sibling.lean)、[Weakening.lean](Weakening.lean) 分别处理虚拟副本、独立兄弟段和弱化。
6. [反投影的双向比较](cycle.md)、[分列与保留分支](split.md)。[Rewrite.lean](Rewrite.lean) 的 `Rewrite.correct` 汇合各分支。[FiniteRun.lean](FiniteRun.lean) 的 `Edits.preserve` 给出每一步及任意有限串改写的保秩性。
7. [最短周期](shortest.md)、[保留末孩子](spacer.md)、[来源与标记](marks.md)。见 [Shortest.lean](Shortest.lean)、[Spacer.lean](Spacer.lean)、[Levels.lean](Levels.lean)、[Origins.lean](Origins.lean)、[Assembly.lean](Assembly.lean)。
8. [统一宽度与终止](width.md)。[Depth.lean](Depth.lean)、[Gauge.lean](Gauge.lean)、[Allotment.lean](Allotment.lean)、[AcrossRun.lean](AcrossRun.lean) 控制每一等级的分支。最后看 [Termination.lean](Termination.lean) 的 `core_terminates` 和 `core_normalizes`。
9. **可执行程序。** [AlgoCore.lean](AlgoCore.lean)、[AlgoState.lean](AlgoState.lean)、[AlgoRun.lean](AlgoRun.lean)、[AlgoNormalize.lean](AlgoNormalize.lean) 从核心步骤得到无步数截断的算法。`shortcut_independent` 允许任意有限加速预算。默认预算为 $2048+64|s|$，用完后继续运行核心步骤。
10. **大整数。** [AlgoCodec.lean](AlgoCodec.lean) 建立数值与表的往返关系。[AlgoDegree.lean](AlgoDegree.lean)、[AlgoWindow.lean](AlgoWindow.lean)、[AlgoJoin.lean](AlgoJoin.lean)、[AlgoBisection.lean](AlgoBisection.lean) 证明分段求和与二分搜索的正确性。[AlgoLarge.lean](AlgoLarge.lean) 的 `normalizeLarge_eq` 归约到上一项。`normalizeLarge_equal` 和 `normalizeLarge_lt` 直接比较任意输入的秩。

## 标准式最大性与分段计算

[最大性和序数加法](order-addition.md) 补充了四组推论。证明入口如下。

1. [Greatest.lean](Greatest.lean) 的 `standard_iff_maximal` 证明同秩最大性。[FromAbove.lean](FromAbove.lean) 的 `reaches_standard_iff` 只要求目标是标准式。`standard_iff_greatest` 和 `standard_iff_reachable_from_above` 分别用秩的下闭集和全体较大合法式的可达性刻画标准性。
2. [DescendantType.lean](DescendantType.lean) 的 `proper_order_type` 证明任意合法起点的真后裔集按字典序的序型等于起点的展开秩。`normalization_iff_proper_iso` 和 `normalizeProperIso` 刻画同秩并给出逐项标准化的序同构。
3. [Independence.lean](Independence.lean)、[ConcatCode.lean](ConcatCode.lean) 证明拼接的右段不引用左段。[PrefixTiles.lean](PrefixTiles.lean) 处理完整复制和提升。[ConcatExpansion.lean](ConcatExpansion.lean) 的 `expand_concat` 与 [ConcatRank.lean](ConcatRank.lean) 的 `rank_concat` 证明展开交换律和序数加法公式。
4. [RankEnd.lean](RankEnd.lean) 的 `rank_zero_iff`、`rank_succ_iff`、`rank_limit_iff` 分别刻画零、后继和非零极限情形。[TailForm.lean](TailForm.lean) 的 `normalization_withOnes` 与 `has_ones_iff` 证明标准化与追加任意多个末尾 1 交换，并且末尾 1 的数目精确保留。

## 生成路径和网页记录

[Preview.lean](cli/Preview.lean) 的 `expandPrefix_eq` 对任意有限份数和前缀长度成立。它只构造所需的列。[CheckPath.lean](cli/CheckPath.lean) 的 `verify_sound` 把压缩路径还原为原生展开可达性。[TakeRound.lean](cli/TakeRound.lean) 证明一轮的最少份数，[Draw.lean](cli/Draw.lean) 证明下一控制位置严格向右。[Complete.lean](cli/Complete.lean) 中的 `short_path_iff` 进一步给出充要条件和线性轮数界。

[Tail.lean](Tail.lean) 的 `tail_iff` 将全部自然数份数的偏移等式化为两组有限等式。[AppendOne.lean](AppendOne.lean) 处理共同的末尾 1。[Pair.lean](cli/Pair.lean) 的 `certified_by_pair` 仅以生成路径和两组展开为证据即可证明标准化结论。两组等式是充分条件。通用程序不依赖它们总是成立。

[Replay.lean](cli/Replay.lean)、[History.lean](cli/History.lean)、[StepRank.lean](cli/StepRank.lean) 证明重算的结果、历史前缀、总步数、最大宽度和每个中间式的秩。[Claim.lean](cli/Claim.lean) 定义单条复核的完整保证。[Record.lean](cli/Record.lean) 的 `record_sound` 适用于复核器返回成功的整个文件。它使用 `readBundle` 和 `readClaim` 对输入数据的解释。

复核器核对所有保存的中间式及其前后列数。多条输入时网页不保存中间式，仍重算每条的结果、总步数、最大列数和生成路径。显示“两项判据通过”时还会核对两组展开。它不检验网页排版、计时、按钮状态、分支名称、分支分类统计等展示信息。

[Certificate.lean](cli/Certificate.lean) 的 `check_iff` 证明，给定步数的核验为真，当且仅当步数正确且输出是同秩标准式。`complete` 保证每个合法输入都有这样的证书。网页“Lean 文件”导出一组直接引用 `sound` 的定理，在内核中通过 `decide +kernel` 核算。该检查无需信任浏览器给出的结果或步数。它不复核网页记录中的中间步骤，需要检查这些步骤时用 `--record`。

[Lift.lean](cli/Lift.lean) 验证 `1,3,3`、`1,3,4,3`、`1,3,4,2,5,6,5` 和 `1,3,4,2,5,7,12,16,12` 的原生展开。[Order.lean](examples/Order.lean) 给出 `1,3,7` 的标准性与严格秩比较、拼接次序和末尾 1 的例子。

## 在独立源码包中复核

在解压后的工程根目录执行以下命令。需要 Lean 4.33.1 与 Lake，依赖版本已锁定。首次构建需准备 Mathlib。项目源码内附所需的 1-Y 良序模块。Lean 命令中的 `-s 65536` 为递归计算提供更大的线程栈。

```text
lake build
lake env lean -s 65536 y1/normalization/cli/Audit.lean
lake env leanchecker --fresh cli.Audit
```

第一条从工程源码构建。第二条显示主要定理的精确类型与公理依赖。第三条从空环境重放 [Audit.lean](cli/Audit.lean) 及其传递依赖。可在编辑器中打开 [Y1Normalization.lean](Y1Normalization.lean)，将光标放在主定理证明的最后一行末尾查看目标是否已全部解决。

```text
lake env lean -s 65536 --run y1/normalization/cli/Main.lean "1,2,5" "1,3,5,8" "1,2,5,7"
lake env lean -s 65536 --run y1/normalization/cli/Main.lean --core "1,2,5,7"
lake env lean -s 65536 --run y1/normalization/cli/Main.lean --prefix 2 9 "1,3,4,3"
lake env lean -s 65536 --run y1/normalization/cli/Main.lean --route "1,2,5,7"
lake env lean -s 65536 --run y1/normalization/cli/Main.lean --record "1-Y标准化记录.json"
```

首行依次输出 `1,3`、`1,3,6` 和 `1,3,4,2,5,7`。`--core` 关闭加速。`--prefix 2 9` 请求展开两份后取前九项，得到 `1,3,4,2,5,9,4,9,18`。`--route` 输出带生成路径的 JSON。`--record` 读取“记录”按钮保存的 JSON，错误时返回非零退出码和对应条目号。也可用 `--batch 文件名` 批量计算 UTF-8 文本，每行一式。

检查随包算例和自行导出的定理时，可在工程根目录运行以下命令。最后一行假设自己导出的文件保留了默认文件名。

```text
lake env lean -s 65536 y1/normalization/examples/Order.lean
lake env lean -s 65536 examples/Y1Cases.lean
lake env lean -s 65536 Y1Cases.lean
```

若已安装 PowerShell 7，可在构建后用 [run.ps1](run.ps1) 缩短命令。

```powershell
./y1/normalization/run.ps1 '1,3,5,8'
./y1/normalization/run.ps1 -Prefix '1,3,4,3' -Copies 2 -Take 9
./y1/normalization/run.ps1 -Route '1,2,5,7'
./y1/normalization/run.ps1 -Record '1-Y标准化记录.json'
```
