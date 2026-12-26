# 复核指南

[中文证明](overview.md)　[标准化器](../../ω-Y标准化器.html)　[互译器](../../1-Y与ω-Y互译器.html)

## 数学证明与 Lean 的边界

原生 ω-Y 的标准化已经在 Lean 中从数列输入证明到数列输出，适用于任意合法式与任意行高。[程序入口](lean/ScaleNormalization.lean) 的 `normalization` 证明结果是唯一同秩标准式。[快速入口](lean/ScaleFast.lean) 的 `normalizeFast_spec` 对快速程序给出同一结论。`normalize_iso` 给出真后裔序型的刻画。`normalize_convert` 把 1-Y 与 ω-Y 互译的往返结果与全段程序联系起来。互译程序及可译范围也有完整的 Lean 证明。网页实现 [normal.js](normal.js) 和 [bridge.js](bridge.js) 使用额外的计算加速。可用 Lean 独立复核任一导出记录所含的数学断言。两种语言的程序等价性另用实例对照检查，尚无跨语言的全称形式化证明。

## 直接核对原生定义

* [OmegaRank.lean](lean/OmegaRank.lean) 的 `exists_unique` 从原生良基关系的秩出发，为每个合法输入给出唯一标准代表。证明先给秩构造严格的种子上界，再使用标准序的初段。
* [OmegaNormal.lean](lean/OmegaNormal.lean) 的 `normal` 使用经典选择。`proper_type` 表明同一输入全部真后裔的字典序型等于秩。`normalizeIso` 给出标准化前后真后裔的保序双射。
* [OmegaReach.lean](lean/OmegaReach.lean) 给出实际可运行的原生可达性判定 `reachable_iff` 和标准式判定 `standard_iff`。它们可以独立判断输入是否标准以及某条生成路径是否成立。
* [OmegaBridge.lean](lean/OmegaBridge.lean) 中 `small_standard` 给出标准式的维数边界，`order_type` 确认初段序型，`iso` 构造同构。`exact_interval` 对全部合法输入按秩陈述可译范围。这些定理不要求追加任何展开相容性假设。

## 任意行高的 ω-Y

* [ScaleActual.lean](lean/ScaleActual.lean) 的 `actual` 从原生展开推出逐块复制公式，覆盖任意份数。[ScaleRepresentation.lean](lean/ScaleRepresentation.lean) 证明每张有序表都由唯一合法输入表示。
* [ScaleRank.lean](lean/ScaleRank.lean) 的 `code_rank` 证明祖先表的秩等于原生式的展开秩，`Into.le` 给出嵌入不等式。[ScaleVirtual.lean](lean/ScaleVirtual.lean) 给出虚拟复制。
* [ScaleGreatest.lean](lean/ScaleGreatest.lean) 的 `standard_iff_greatest` 将字典序最大性推广到所有秩不超过给定序数的合法输入，`standard_iff_reachable_from_above` 还给出从所有更大输入均可到达的刻画。
* [ScaleSibling.lean](lean/ScaleSibling.lean) 的 `sibling` 处理无外部引用的兄弟段。[ScaleGate.lean](lean/ScaleGate.lean) 对非标准输入给出最短失败周期和局部数据，`Gate.independent` 处理无连接的情况，`Gate.prepare` 在接缝有连接时使用[逆投影](lean/ScaleSlice.lean)给出两侧界。

* [ScaleClassify.lean](lean/ScaleClassify.lean) 和 [ScaleImmediate.lean](lean/ScaleImmediate.lean) 分类讨论投影区间。长式的末列降低一次恰好落到下端时，[ScaleRepeat.lean](lean/ScaleRepeat.lean) 的 `Plan.terminal` 给出字典序严格增大且秩保持的替换。[ScaleLower.lean](lean/ScaleLower.lean) 对整个区间给出投影秩的下界比较。
* [ScaleWalk.lean](lean/ScaleWalk.lean) 将含共同后段的秩比较归结为各个可达前缀的比较。[ScaleGuard.lean](lean/ScaleGuard.lean) 证明复制保持切口，[ScaleRoof.lean](lean/ScaleRoof.lean) 处理正次数自根和零次根的边界。[ScaleProjection.lean](lean/ScaleProjection.lean) 的 `Plan.exact_suffix` 给出带后段的精确投影定理。该定理在使用处需要验证上界和切口。
* [ScalePlainDone.lean](lean/ScalePlainDone.lean) 处理无需分列的接回。[ScalePick.lean](lean/ScalePick.lean) 与 [ScalePickBounds.lean](lean/ScalePickBounds.lean) 证明分列选择总能实现且保秩。[ScaleSpace.lean](lean/ScaleSpace.lean) 证明多补一个末孩子的分支保秩。
* [ScaleRewrite.lean](lean/ScaleRewrite.lean) 将所有分支合并。对每一个失败位置及其控制数据，`Rewrite.exists_for` 证明存在一步改写，`Rewrite.correct` 证明任一允许的改写保秩、有序、保留首差前缀且使该列严格增大。
* [ScaleSplitStrength.lean](lean/ScaleSplitStrength.lean) 证明已经标记的列再次分列时，分列强度严格高于更新后的旧标记强度。[ScaleCloneRows.lean](lean/ScaleCloneRows.lean) 对新克隆给出五个局部不变量。`Division.mark` 对所有满足静性和自根指数限制的分列适用。
* [ScaleLineage.lean](lean/ScaleLineage.lean) 证明每次改写都有来源映射。`Provenance.transport` 证明优先最短周期时，按来源编号标记的五条性质都保持。分列后原地保留的列见 [ScaleFixedLast.lean](lean/ScaleFixedLast.lean)，[ScaleNeighbor.lean](lean/ScaleNeighbor.lean) 给出了处理额外孩子所需的地址相邻性引理。
* [ScaleScore.lean](lean/ScaleScore.lean) 证明入选的非叶孩子严格升等。[ScaleSplitRound.lean](lean/ScaleSplitRound.lean) 和 [ScaleProjected.lean](lean/ScaleProjected.lean) 给出分列和投影的折叠值比较。[ScaleForest.lean](lean/ScaleForest.lean) 证明区间大小和全表宽度的上界，依赖的保持性条件由 [ScaleTermination.lean](lean/ScaleTermination.lean) 中的 `passes` 解除。
* [ScaleTermination.lean](lean/ScaleTermination.lean) 的 `core_terminates` 对每一次选择最早失配、最短周期并启用保护的改写证明良基性。`core_normalizes` 将任意输入与按秩定义的唯一标准代表直接联系起来。`core_reaches` 还允许在此前先执行任意有限段 [Edit](lean/ScaleFiniteRun.lean) 改写，包括完整虚副本的收缩。

## 可执行标准化

* [实现证明](executable.md)给出从合法原式到结果原式的逐段论证。[ScaleAlgoEncode.lean](lean/ScaleAlgoEncode.lean) 证明输入与祖先表精确对应。[ScaleAlgoCore.lean](lean/ScaleAlgoCore.lean) 证明程序每步都是规定的改写。[ScaleAlgoState.lean](lean/ScaleAlgoState.lean) 把良基性落实到实际循环。
* [ScaleAlgoBalance.lean](lean/ScaleAlgoBalance.lean) 给出单次下降的精确求和等式。[ScaleAlgoDecode.lean](lean/ScaleAlgoDecode.lean) 证明从表还原数列的正确性。[ScaleAlgoRun.lean](lean/ScaleAlgoRun.lean) 的 `digits_ok` 和 `result_eq` 给出程序的结果等于数学规格。
* [ScaleNormalization.lean](lean/ScaleNormalization.lean) 汇总接口。核对证明时，可把 Lean 光标放在 `normalization` 的最后一句 `exact spec s` 之后，或在 `normalize_iso` 的最后一条策略之后。完整执行例子在 [ScaleExamples.lean](lean/ScaleExamples.lean)。
* [ScaleAlgoCross.lean](lean/ScaleAlgoCross.lean) 和 [ScaleAlgoGreedy.lean](lean/ScaleAlgoGreedy.lean) 证明权重法精确恢复每一组位。[ScaleAlgoFeed.lean](lean/ScaleAlgoFeed.lean) 的 `quickInput_ok` 识别整张表。[ScaleAlgoTotals.lean](lean/ScaleAlgoTotals.lean) 证明带缓存的读数不改变数列。
* [ScaleAlgoSeek.lean](lean/ScaleAlgoSeek.lean) 的 `detect_eq` 证明单次扫描加一次周期选择等价于逐处枚举。[ScaleAlgoLocal.lean](lean/ScaleAlgoLocal.lean)、[ScaleAlgoLater.lean](lean/ScaleAlgoLater.lean) 和 [ScaleAlgoFold.lean](lean/ScaleAlgoFold.lean) 证明快捷改写的条件足够。见 [ScaleAlgoPolicy.lean](lean/ScaleAlgoPolicy.lean) 的 `accelerated_ok`。
* [ScaleFast.lean](lean/ScaleFast.lean) 的 `budget_independent` 对任意自然数步的快捷策略证明结果一致。`normalizeFast_spec` 最后一句为 `rw [normalizeFast_eq];exact normalization s`，把光标放在这里可直接复核最终结论。`isStandardFast_eq` 还把快速判定和原生生成判定联系起来。[ScaleFastExamples.lean](lean/ScaleFastExamples.lean) 提供具体计算。

## 互译的计算部分

* [OmegaAgreement.lean](lean/OmegaAgreement.lean) 定义 `SameStep` 与 `Shared`。前者是同一数列在原生两套展开中对每个份数结果逐项相同，后者要求原式与所有后裔都满足前者。`shared_rank` 由它归纳得到两种秩相同。
* [OmegaCut.lean](lean/OmegaCut.lean) 的 `prefixes` 证明在正确的初段比较判据下，下一项可取的正数字组成无缺口的有限初段。[OmegaLookup.lean](lean/OmegaLookup.lean) 形式化了指数探测与二分定位。
* [LowCode.lean](lean/LowCode.lean) 从低行原生图读出数列的 1-Y 祖先表。[LowHole.lean](lean/LowHole.lean) 与 [LowReflect.lean](lean/LowReflect.lean) 识别复制中的提升与填隙。[LowStep.lean](lean/LowStep.lean) 的 `same_step` 证明在维数至多 1 时，任意输入按任意份数展开都逐项相同，`low_shared` 证明此性质遗传给全部后裔。
* [OmegaTranslate.lean](lean/OmegaTranslate.lean) 的 `common` 证明了底层搜索引理 `inverse_spec` 和 `convert_sound` 需要的前提。`encode` 和 `decode` 是无须再提供相容性证明的可执行互译，`translator` 是保序双射。`bounded` 给有预算的版本，`normalizeLow_spec` 对任意低行输入给出实际可算的同秩唯一标准式。
* [TallEvent.lean](lean/TallEvent.lean) 对非标准输入也证明低行条件是必要的。[OmegaDomain.lean](lean/OmegaDomain.lean) 的 `omegaToY_some` 与 `omegaToY_none` 证明正反两种返回值。`omega_round` 与 `y_round` 给出任意可译输入的往返结果。网页中的对角前缀和按祖先分量二分等加速另有数学论证。
* [WProbe.lean](lean/WProbe.lean) 与 [BridgeProbe.lean](lean/BridgeProbe.lean) 运行具体例子。有限算例只核对指定输入。[OmegaAudit.lean](lean/OmegaAudit.lean) 集中列出主要定理和公理依赖。

## 直接运行 Lean 标准化与互译

完整证明包里，先执行 `lake build`。在解压目录运行下列命令。第一条标准化任意合法 ω-Y 输入，接着分别是 1-Y 转 ω-Y、反向、通过共同初段标准化低行输入、原生标准性判定和祖先表判定。[命令行入口](lean/OmegaCLI.lean) 接受空式、逗号分隔的数字，或多个单独数字。

```
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean normalize 1,4,5,10,4
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean y 1,4
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean omega 1,3,10
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean low 1,2,5
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean standard 1,4,5,10,4
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean scan 1,4,5,10,4
```

第一条应输出 `[1, 5, 4]`。可将 `normalize` 换成 `core` 或 `unit`，输入保持不变。它们使用三条已证明等价的求值路径。

| 模式 | 作用 |
|---|---|
| `normalize` | 按权重读入，先用快捷改写，必要时切换到最短周期 |
| `core` | 按权重读入，全程选最早失配和最短周期 |
| `unit` | 参考程序，按单位增量读入并枚举所有控制位置 |
| `scan` 和 `standard` | 分别用祖先表与原生山脉判断标准性 |
| `y` 和 `omega` | 1-Y 转 ω-Y 和反向。反向越界输出 `Outside the 1-Y interval.` |
| `low` | 通过互译往返标准化低行的 ω-Y 输入 |
| `batch` | 逐行使用快速程序，返回含输入、是否标准和标准结果的 JSON 数组 |
| `compare` | 同时核对三条标准化路径和两种祖先表判定。逐行输出格式与 `batch` 相同 |
| `review` | 读取一个或多个由离线网页导出的 JSON 文件 |

`batch` 和 `compare` 从标准输入逐行读取逗号分隔的式子，空式写 ∅。空行略过。输入不合法会报告行号并退出。全段 Lean 标准化程序没有人为步数截断，实际运行仍受时间和内存约束。模板里的堆栈参数用于较大的证明环境。

## 用 Lean 复核网页记录

先在网页点击“导出记录”，再在解压后的项目根目录用 `review` 指定文件路径。下列三份文件直接来自两个网页，合计 12 行，可以先用它们复现结果。

```
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean review omega-y/normalization/checks/export-norm-batch.json omega-y/normalization/checks/export-forward-batch.json omega-y/normalization/checks/export-boundary.json
```

每一行应出现 `OK`，最后应出现 `All 12 mathematical claims accepted.`。命令退出码为 0 方表示整批通过。也可以把文件名换成自己导出的 `omega-Y-normalization.json` 或 `1Y-omegaY-conversion.json`。只把文件名交给 Lean 即可，无需执行网页或启动浏览器。

[ScaleReview.lean](lean/ScaleReview.lean) 的 `accept_iff` 给出了充要条件。输入标准性的标记与结果一起核对。正向互译用 1-Y 读回候选式，无须信任网页作出的二分定位。反向互译核对两端标准式，越界记录由 `outside_iff` 确认没有同秩 1-Y 式。[OmegaReview.lean](lean/OmegaReview.lean) 解析文件并核对重复字段。双路均完成时，它还检查第二路记录的输出与第一路相同。遇到输入错误、计算超限且没有结果，或者文件不符合格式时，检查器不会把该批判为通过。

这个定理的对象是从文件中读出的数学断言。复核成功不为 JSON 文件的来源、过程日志、用时、浏览器或整个 JavaScript 实现背书。把历史说明改掉也不会改变这个判据。


## 离线使用

两个网页均可单独打开，支持中文或英文逗号、空格和多行输入。空式写 ∅。输入按任意精度整数读入。网页使用计算预算并可中止。到达预算不会被解释为标准、不同秩或越界。

[程序](normal.js) 负责 ω-Y 运算，[互译核心](bridge.js) 处理共同初段，[独立复核器](verify.js) 用原生山脉展开复查标准性和生成路径。路径中一次标明的末项降低可以分解为多次展开并截短。路径验证本身保证输出标准，不单独推出与任意输入同秩。

## 可重复检查

在工程根目录中运行以下命令。生成网页的脚本可加 `--check` 比对原文件。重建证明手册还需要 KaTeX 的本地发行文件。

```
node omega-y/normalization/build.cjs --check
node omega-y/normalization/build-bridge.cjs --check
node omega-y/normalization/build-proof.cjs --check
node omega-y/normalization/check-lean.cjs 4 5
node omega-y/normalization/check-lean.cjs 6 9 fast
node omega-y/normalization/check-review.cjs
node omega-y/normalization/check.cjs sample deep
node omega-y/normalization/check.cjs all all 6 9
node omega-y/normalization/check-bridge.cjs all 6 8 0 3 strict
node omega-y/normalization/check-sparse.cjs 138478 5200
node omega-y/normalization/proofcheck.cjs 2000 427751 9 full
```

[Lean 对照](check-lean.cjs) 在完成 `lake build` 后运行，逐项检查指定范围的所有合法式，另加分列、补末孩子和提升等例子。默认使用 `compare`，加 `fast` 只运行快速 Lean 路线。两种模式都检查网页双路和原生山脉。[导出记录测试](check-review.cjs) 先核对三个网页导出文件，再用故意填错的结果、标准性、越界声明和破损的格式检查拒绝分支。[原生对照](check.cjs) 验证展开、虚副本、标准路径和下降等。[互译对照](check-bridge.cjs) 分别调用两个原生展开器。[符号检查](symbolic.cjs) 与[逐步不变量检查](proofcheck.cjs) 着重覆盖高行特例和分列。统计时只有完成所有检查的案例才算通过，因计算预算跳过的列在单独的栏中。
