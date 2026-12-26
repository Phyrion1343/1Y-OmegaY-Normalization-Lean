# ω-Y 标准化与 1-Y 初段互译

[返回仓库首页](README.md)

* [ω-Y 标准化器](ω-Y标准化器.html) 对任意合法输入计算标准式。[双向互译器](1-Y与ω-Y互译器.html) 使用严格小于 ω-Y 的 $(1,4)$ 的初段。输入可以是非标准式，判断范围使用展开秩。两个网页均可独立离线打开。
* [中文证明手册](ω-Y标准化证明.html) 包含数学推导、可交互的例子和 Lean 源码索引。纯文本可从[概述](omega-y/normalization/overview.md)开始。关于哪些结论已有机器证明，请先看[复核指南](omega-y/normalization/README.md)。
* [ω-Y 复核入口](omega-y/normalization/lean/OmegaAudit.lean) 汇集了 2202 个项目模块和 384 个公理依赖检查。[依赖表](checks/OmegaY/axioms.txt) 只出现 Lean 标准公理。[内核重放记录](checks/OmegaY/replay.txt) 对应此入口及其依赖。另附[运行检查结果](checks/OmegaY/cases.txt)与[构建依赖比对](checks/OmegaY/versions.txt)。[文件清单](SHA256SUMS.txt) 含 SHA-256 摘要。

## 证明范围

[可执行标准化定理](omega-y/normalization/lean/ScaleNormalization.lean) 的 `normalization` 对所有合法 ω-Y 输入证明，程序返回唯一同秩标准式。它包括任意行高、任意有限列数，且程序没有步数上限。[全段停机定理](omega-y/normalization/lean/ScaleTermination.lean) 给出采用最早失配、最短周期和保护规则时的强终止性。[实现证明](omega-y/normalization/executable.md)说明怎样把抽象改写实际执行并读回数值。[快速程序](omega-y/normalization/lean/ScaleFast.lean) 的 `normalizeFast_spec` 和 `budget_independent` 证明快速读入、移动控制列以及任意有限步快捷改写给出同一结果。默认命令 `normalize` 使用快速程序。公理检查另覆盖真后裔序型、同秩最大性、原生可达与标准性判定、互译及其精确适用范围。网页包含另外的计算加速。JavaScript 和 Lean 在所有输入上的程序等价性尚未单独形式化。

## 重建

建议在较短路径解压。使用 [lean-toolchain](lean-toolchain) 指定的 Lean 4，首次构建需下载 [Lake 锁定的依赖](lake-manifest.json)。构建及内核重放均可能需要较长时间。内存不足时可将环境变量 `LEAN_NUM_THREADS` 设为 1。

```
lake build
lake env lean -s 65536 omega-y/normalization/lean/OmegaAudit.lean
lake env leanchecker --fresh OmegaAudit
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean normalize 1,4,5,10,4
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean y 1,4
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean omega 1,3,10
```

最后三条分别输出 `[1, 5, 4]`、`[1, 3, 10]` 和 `[1, 4]`。也可使用 `node omega-y/normalization/check-lean.cjs 4 5` 逐条核对 Lean、两种网页策略及原生路径。检查单条定理时可在编辑器中打开相应文件，把光标移到最后一个策略的末尾。Lean 的目标窗口应显示 `No goals`。网页重建和交叉核对命令见[复核指南](omega-y/normalization/README.md)。

## 独立复核导出记录

在标准化器或互译器里点击“导出记录”。[判据](omega-y/normalization/lean/ScaleReview.lean)的 `accept_iff` 对标准化、两种方向的互译和越界声明给出充要条件。[读取工具](omega-y/normalization/lean/OmegaReview.lean) 直接用 Lean 复核记录里的数学断言，独立于网页的改写与搜索过程。可以把下面的文件替换成自己的记录。

```
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean review omega-y/normalization/checks/export-boundary.json
node omega-y/normalization/check-review.cjs
```

第一条命令核对五个边界例子，包括 `1,1,4`、`1,3,10,38` 和 `1,4` 三条越界结论。第二条需要 Node.js，检查三份原始导出记录及故意改错的版本。复核范围是输入是否合法、是否标准、两端标准式及越界声明。过程说明和 JSON 文件来源不在证明范围内。

1-Y 的原生定义和证明依赖已按导入关系包含在内。保留了原工程和文献代码的许可文件，见 [早期工程](support/earlier-project/LICENSE)、[CU](support/cu/LICENSE) 和 [KaTeX](support/katex/LICENSE)。
