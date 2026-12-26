# 1-Y 与 ω-Y 标准化及初段互译

本仓库给出 1-Y、ω-Y 的可执行标准化算法和 Lean 4 证明，并证明了**全体 1-Y 标准式与严格小于 $(1,4)$ 的 ω-Y 标准式保序同构**。两边都允许输入非标准式。互译保持展开秩，往返后得到原系统的标准代表。

**[下载完整工程和离线网页（ZIP）](https://github.com/Phyrion1343/1Y-OmegaY-Normalization-Lean/archive/refs/heads/main.zip)**

解压后用浏览器打开根目录的 HTML 即可计算，无需安装 Lean。保留五个文件的相对位置，方便从证明手册直接打开工具。GitHub 的文件页显示源码，也可以在文件页用 **Download raw file** 下载单个文件。

| 用途 | 离线工具 | 证明与说明 |
| --- | --- | --- |
| 1-Y 标准化 | [1-Y 标准化器](1-Y标准化器.html) | [中文证明手册](1-Y标准化证明.html) · [复核指南](GUIDE-1Y.md) |
| ω-Y 标准化 | [ω-Y 标准化器](ω-Y标准化器.html) | [中文证明手册](ω-Y标准化证明.html) · [复核指南](GUIDE-OmegaY.md) |
| 两个方向互译 | [1-Y 与 ω-Y 互译器](1-Y与ω-Y互译器.html) | [共同初段与双向算法](omega-y/normalization/conversion.md) |

## 版本与结论

1-Y 采用提取时继承祖先关系、复制时提升轮廓的规则。ω-Y 采用无提取的 weak magma 规则。合法输入为空式，或以 1 开头的有限正整数列。标准式是从某个两项种子 $(1,n)$（$n\ge 2$）经有限次原生展开可达的式，包括种子本身。

* **标准化**　对两种系统的任意合法输入，程序都停机，返回唯一同秩标准式。该式也是同秩合法式中字典序最大的一个。
* **初段互译**　所有 1-Y 式均可译到 ω-Y。反向转换的条件是输入的 ω-Y 标准代表严格小于 $(1,4)$。对非标准输入也证明了这个判据。它等价于原山脉的所有实际行均低于 $\omega^2$。
* **复核范围**　数学定理针对 Lean 定义与可执行程序。网页用 JavaScript 独立实现，带有运算上限。可以把网页导出的记录交给 Lean 核对。两种语言的整个实现尚未逐项形式化对应。

| 操作 | 输入 | 结果 |
| --- | --- | --- |
| 1-Y 标准化 | `1,2,5,7` | `1,3,4,2,5,7` |
| ω-Y 标准化 | `1,4,5,10,4` | `1,5,4` |
| 1-Y → ω-Y | `1,4` | `1,3,10` |
| ω-Y → 1-Y | `1,3,10,37` | `1,5` |
| ω-Y → 1-Y | `1,1,4` 或 `1,3,10,38` | 均标准化为 `1,4`，超出共同初段 |

## 直接查看 Lean 定理

| 内容 | 入口 |
| --- | --- |
| 1-Y 全段标准化 | [`OneY.Normalization.normalization`](y1/normalization/Y1Normalization.lean#L17) |
| ω-Y 全段标准化 | [`Scale.normalization`](omega-y/normalization/lean/ScaleNormalization.lean) · [`Scale.normalizeFast_spec`](omega-y/normalization/lean/ScaleFast.lean#L34) |
| 同秩最大性 | [1-Y](y1/normalization/Greatest.lean) · [ω-Y](omega-y/normalization/lean/ScaleGreatest.lean) |
| 同一低行数列的原生展开 | [`Low.same_step`](omega-y/normalization/lean/LowStep.lean) |
| 初段保序同构 | [`Bridge.translator`](omega-y/normalization/lean/OmegaTranslate.lean#L66) |
| 反向转换成功与越界的充要条件 | [`omegaToY_none` 和 `omegaToY_some`](omega-y/normalization/lean/OmegaDomain.lean#L49) |
| 导出记录复核 | [1-Y 的 `record_sound`](y1/normalization/cli/Record.lean) · [ω-Y 和互译的 `accept_iff`](omega-y/normalization/lean/ScaleReview.lean#L85) |

## 构建与复核

使用 [Lean 4.33.1](lean-toolchain) 和 [Lake 锁定的依赖](lake-manifest.json)。在仓库根目录执行以下命令。首次构建需要下载依赖，完整构建和内核重放耗时较长。在内存有限的机器上，可将环境变量 `LEAN_NUM_THREADS` 设为 `1` 并依次运行。

```sh
lake build
lake env lean -s 65536 y1/normalization/cli/Audit.lean
lake env lean -s 65536 omega-y/normalization/lean/OmegaAudit.lean
lake env leanchecker --fresh cli.Audit
lake env leanchecker --fresh OmegaAudit
```

两个复核入口分别导入 959 和 2,202 个工程模块，共享 934 个，合并后共有 2,227 个工程模块。另附独立算例。`--fresh` 用 Lean 内核从空环境重放入口及其依赖。

| 复核入口 | 公理依赖 | 内核重放记录 |
| --- | --- | --- |
| [`cli.Audit`](y1/normalization/cli/Audit.lean) | [68 项](checks/1Y/axioms.txt) | [1-Y 记录](checks/1Y/replay.txt) |
| [`OmegaAudit`](omega-y/normalization/lean/OmegaAudit.lean) | [384 项](checks/OmegaY/axioms.txt) | [ω-Y 与互译记录](checks/OmegaY/replay.txt) |

## 命令行算例

```sh
lake env lean -s 65536 --run y1/normalization/cli/Main.lean "1,2,5,7"
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean normalize "1,4,5,10,4"
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean y "1,4"
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean omega "1,3,10,37"
```

复核网页记录时，可把以下示例文件替换为自己的导出文件。

```sh
lake env lean -s 65536 --run y1/normalization/cli/Main.lean --record examples/record.json
lake env lean -s 65536 --run omega-y/normalization/lean/OmegaCLI.lean review omega-y/normalization/checks/export-boundary.json
```

更多细节见 [1-Y 证明索引](y1/normalization/README.md)、[ω-Y 证明索引](omega-y/normalization/README.md)和[运行检查结果](checks/OmegaY/cases.txt)。[SHA256SUMS.txt](SHA256SUMS.txt) 列出除清单自身以外的仓库文件摘要。

## 依赖来源

工程沿用 [1-Y 良序性证明](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) 及相关前置结果。原工程和第三方文件保留各自的许可文本，见[前置工程](support/earlier-project/LICENSE)、[可构造宇宙库](support/cu/LICENSE)和 [KaTeX](support/katex/LICENSE)。更详细的来源列在 [1-Y 指南](GUIDE-1Y.md) 中。
