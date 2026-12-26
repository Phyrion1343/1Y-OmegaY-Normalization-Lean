# 1-Y 标准化的 Lean 证明与离线计算器

[返回仓库首页](README.md)

对任意合法 1-Y 序列，算法停机并返回唯一的同秩标准式。合法式包括空式与所有首项为 1 的有限正整数列。这里使用带轮廓提升、提取后继承祖先关系的原版展开。秩是严格一步展开关系的良基秩。标准式由两项种子及其有限展开后裔定义。

## 先看结论

* [离线计算器](1-Y标准化器.html) 可直接打开。计算后可导出 JSON 记录和用于核验结果的 Lean 文件。
* [中文证明手册](1-Y标准化证明.html) 可以离线查找引理、查看对应源码、切换两个经典例子的展开份数或打印全文。两份 HTML 放在同一目录时可由手册直接打开计算器。需要纯文本时可看[中文概述](1-Y标准化.md)及[证明索引](y1/normalization/README.md)。
* [Y1Normalization.lean](y1/normalization/Y1Normalization.lean) 的 `normalization` 和 `normalization_order_type` 是主定理。前者断言标准性、秩相等及唯一性，后者说明标准代表严格初段的字典序型等于输入的展开秩。两个合法输入标准化结果相同，当且仅当它们同秩。
* [Greatest.lean](y1/normalization/Greatest.lean) 和 [FromAbove.lean](y1/normalization/FromAbove.lean) 给出等价刻画。标准式恰是同秩合法式中字典序最大的那个，也恰是从每个字典序更大的合法式都能到达的式子。比较中只要求目标为标准式。
* [DescendantType.lean](y1/normalization/DescendantType.lean) 将同秩与真后裔集的字典序同构直接联系起来。任意合法式的展开秩等于其真后裔集的序型，逐项标准化给出这个集合到标准代表真后裔集的序同构。
* [ConcatRank.lean](y1/normalization/ConcatRank.lean) 与 [TailForm.lean](y1/normalization/TailForm.lean) 证明拼接对应序数加法，并且标准化完整保留末尾的连续 1。详见[数学推论](y1/normalization/order-addition.md)。

## 独立重建与重放

先安装与 [lean-toolchain](lean-toolchain) 匹配的 Lean 4.33.1 和 Lake。在解压后的工程根目录运行下列命令，建议使用短路径。

```text
lake build
lake env lean -s 65536 y1/normalization/cli/Audit.lean
lake env leanchecker --fresh cli.Audit
```

第一条编译两套标准化工程。第二条显示主要结果的类型和 68 项公理依赖。第三条从空环境重放检查入口和传递依赖，包含 1-Y 复核入口依赖的 959 个项目模块。只关注主定理时可以改用 `lake env leanchecker --fresh Y1Normalization`。首次构建和内核重放均可能需要较长时间。若内存受限，可在启动 Lake 前把 `LEAN_NUM_THREADS` 设为 1。

## 核对自己的输入

```text
lake env lean -s 65536 --run y1/normalization/cli/Main.lean "1,2,5,7"
lake env lean -s 65536 --run y1/normalization/cli/Main.lean --prefix 2 9 "1,3,4,3"
lake env lean -s 65536 --run y1/normalization/cli/Main.lean --record examples/record.json
lake env lean -s 65536 --run y1/normalization/cli/Main.lean --record examples/batch.json
lake env lean -s 65536 examples/Y1Cases.lean
lake env lean -s 65536 y1/normalization/examples/Order.lean
```

前两条分别给出标准式 `1,3,4,2,5,7` 和展开前缀 `1,3,4,2,5,9,4,9,18`。随包的 [JSON 单条记录](examples/record.json) 和 [批量记录](examples/batch.json) 可以换成自己的网页导出文件。`--record` 会按 Lean 中的定义重算，并核对解析后的数字结果、生成路径、已保存的各步改写、总步数、最大列数以及适用的两组展开等式。成功意味着 [Claim.Correct](y1/normalization/cli/Claim.lean) 成立，见 [record_sound](y1/normalization/cli/Record.lean)。

网页“Lean 文件”导出的一组定理用 `decide +kernel` 直接核算给定步数，再引用 [Certificate.sound](y1/normalization/cli/Certificate.lean)。随包示例包括 [11 个批量算例](examples/Y1Cases.lean)、[关闭加速](examples/Y1Core.lean)、[大整数](examples/Y1Large.lean) 和[分列](examples/Y1Split.lean)。不同文件可单独运行。该核验方式针对输入、输出和改写步数。核对完整路径请用 JSON。对较大的具体算例，内核归约可能超过本机的资源限制。

Lean 的总定理没有预设输入长度、项值、提取层数或改写次数上限。浏览器端的 JavaScript 是单独实现，受界面上限和本机资源限制。界面状态、外部读写和 JavaScript 源码整体未作形式化验证。

## 重建离线网页

网页本身无需安装 Node.js。若要从源码重建或复查，下面的命令可在 Node.js 26 上运行。公式排版库已随包提供。

```text
node y1/normalization/build.cjs --check
node y1/normalization/build-proof.cjs --check
node y1/normalization/verify.cjs basic
node y1/normalization/width-check.cjs basic
```

去掉前两条命令的 `--check` 会重新生成 HTML。扩展检查包括 `verify.cjs exhaustive 6 12` 和 `verify.cjs single 8 22`。这些计算用来发现浏览器实现的偏差。通用数学结论由 Lean 证明。

## 工程范围与来源

本包使用 Lean 4.33.1。Mathlib 的提交固定为 [eba3d887](https://github.com/leanprover-community/mathlib4/tree/eba3d887fc52c98627f4b81507c0efc3096e91b9)。[lake-manifest.json](lake-manifest.json) 给出了全部外部包的版本。首次构建需取得这些依赖，已有相同版本的缓存可以复用。源码包不含编译结果和 Mathlib 缓存。

本包附带 [BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/tree/bae7e3d741f24a56d80da9b99c1345562cd10c2d) 的部分依赖。已有项目中沿用的源码保留[原许可文本](support/earlier-project/LICENSE)。各第三方文件保留各自的来源和许可。

1-Y 部分按 [Audit.lean](y1/normalization/cli/Audit.lean) 的实际导入保留 301 个标准化数学与算法模块、18 个核验及命令行模块、640 个前置模块。另有可独立运行的算例。前置模块包括 [1-Y 良序性工程](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) 与 [lean-constructible-universe](https://github.com/05-02-07/lean-constructible-universe/tree/7f5a7d03d63d9769172f17350bbe8303996e5b53) 的相关部分，后者的许可见 [support/cu/LICENSE](support/cu/LICENSE)。独立单层回归对照的 [BM4 脚本](y1/normalization/finite-reference.cjs) 源自 hzyhhzy 的 [bms-levels](https://github.com/hzyhhzy/googology-misc/tree/e1ee3d97f72438956ca32e4978f58d4b9cdfd15d/bms-levels)，只供开发测试。离线证明使用 [KaTeX 0.16.22](support/katex/LICENSE)。

[SHA256SUMS.txt](SHA256SUMS.txt) 列出除自身外每个文件的 SHA-256 摘要。可在支持 `sha256sum` 的环境中用 `sha256sum -c SHA256SUMS.txt` 核对。
