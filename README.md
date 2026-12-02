# LPS 1988《Ramanujan graphs》的 Lean 形式化

论文是 A. Lubotzky、R. Phillips 和 P. Sarnak 的 *Ramanujan graphs*, *Combinatorica* 8 (1988), 261–277。工程使用 Lean 4.35.0-rc2。下表按论文页码列出核验入口。环境锁定文件为 `lean-toolchain` 和 `lake-manifest.json`。各公开定理的完整名称、源文件校验值和传递公理列在 [scope-and-axioms.json](verification/lps1988/scope-and-axioms.json)。逐模块导入检查见 [checks/](verification/lps1988/checks/)，全部 156 个声明的原始输出见 [ConsumerAudit.log](verification/lps1988/ConsumerAudit.log)。

在 Lean 中用 `import LPS1988` 导入论文结果。入口是 [LPS1988.lean](LPS1988.lean)，证明位于 [LPS1988/](LPS1988/)。旧代码仍可用 `import LPS` 和原来的 156 个公开定理名。逐个导入内部模块时，把路径前缀 `IntervalsTuran.` 改为 `LPS1988.`。旧定理名如 `IntervalsTuran.LPS1988.alon_boppana`，现在可直接写为 `LPS1988.alon_boppana`。

## 数学范围

全文取互异素数 p、q 且 p ≡ q ≡ 1 (mod 4)。整数四元数给出 p+1 个标签。模 q 后，部分标签可能重合，平方剩余分支还可能有自环。**带标签的邻接算子**对每个标签求和，保留重数。**底简单图**删去自环并合并重边。两种约定的距离相同，但度数、邻接谱、独立数和色数取决于所用约定。2p < q² 是工程证明标签互异且没有自环的一个充分条件。

| 原文 | 已证明的内容 | Lean 源模块或声明 |
|---|---|---|
| 引言式 (1.2)，§2 | 四平方表示数和除数和的等式，恰有 p+1 个规范生成元。工程矩阵与原文 (2.1) 由同一矩阵同时共轭 | `LPSConstructionCounts`，`GeneralGirthMatrixComparison` |
| 引言式 (1.5) | 对实际四元正定型的表示数给出主项和误差。固定 p、q 后，误差的绝对值至多为 C(k+1)p^{k/2}，推出原文每个 ε>0 的估计 | `GeneralSpectrum`，`GeneralSpectrumPaper` |
| 引理 3.1，推论 3.2 | 含全部八个单位的四元数唯一分解，以及奇、偶、偶、偶的分支 | `GeneralGirthQuaternionFactorization` |
| §3 和命题 3.3 | Λ(2) 的带符号 p 幂商、自由群和约化。Cayley 图是 p+1 正则无限树。模 q 的像分别是 PSL 或 PGL。Λ(2q) 是约化同态的核，有限商及其 Cayley 图与相应射影群和图同构 | `QuaternionLambdaFree`，`QuaternionLambdaReduction`，`GeneralSpectrumPaperGroups` |
| 定理 3.4 | 平方剩余分支有 q(q²−1)/2 个顶点、围长至少 2 logₚ q。非剩余分支有 q(q²−1) 个顶点、围长至少 4 logₚ q − logₚ 4。分支的带标签围长定理均无额外大小限制 | `GeneralGirthPSLLabelled`，`GeneralGirthPGLLabelled`，`GeneralGirthPSLGraph`，`GeneralGirthPGL` |
| 定理 4.1 | 两支带标签 Cayley 图均连通，非平凡本征值满足绝对值 ≤2√p。PSL 的平凡本征值为 p+1，PGL 的为 ±(p+1)，各重数为 1 | `GeneralSpectrumPaper` 的 `weighted_spectrum` 和 `weighted_generates` |
| 命题 4.2 | Alon–Boppana 下界。在固定度数、顶点数足够大时，去掉任意固定数目的谱指标，仍有本征值的绝对值超过任何预先指定的 r<2√(度数−1)，其中 r≥0 | `LPS1988.alon_boppana` |
| 命题 4.3 | 任意围长趋于无穷的固定度正则简单图序列，其经验谱对每个连续测试函数收敛到原文的显式 Kesten–McKay 密度，并确定其测度支撑。包括度数为 2。另有两个具体 LPS 图族 q→∞ 的推论 | `KestenMcKayLimit`，`LPSFamilyDensity` |
| 引理 4.4（第 272 页） | 周期与 p 互素时的结论，以及印刷版缺少条件时的反例。应用中的实际周期 4q² 满足所需条件 | `PeriodicDivisorLemma`，`LPSConstructionCounts` |
| 定理 4.4（第 274 页） | 两支作用在实际有限域射影直线上的 Schreier 图有 q+1 个顶点、p+1 个标签、连通、非二部，所有非常数本征函数满足同一谱界 | `ProjectiveLinePaper` |
| 定理 5.1 | PSL 的底图满足原上界 2 logₚ(2n)+1。PGL 的底图满足 2 logₚ n+2。两条都适用于全部允许参数。两支均满足原文第 275 页另述的直径下界 logₚ n ≤ D。PGL 的原印刷上界有反例。若存在 m 使 n² ≤ pᵐ ≤ 4n²，则可恢复原上界。式 (5.1) 的树距离公式见 `LPSQuotientGraphPaper` | `GeneralCombinatoricsPaper`，`GeneralCombinatoricsCounterexampleExact` |
| 命题 5.2，式 (5.9) | 普通非二部正则 Ramanujan 图的独立数和色数界，以及实际 PSL 简单底图在没有生成元自环时的实例。按标签定义独立集和合法着色时，两条相应的界适用于任意模数 | `GeneralCombinatorics`，`GeneralCombinatoricsPaper` |
| 引言第 263–264 页的 p 进解释 | Λ(2) 的树与 PGL₂(ℚₚ)/PGL₂(ℤₚ) 的 Bruhat–Tits 树图同构，标准点的 p+1 个邻点正好对应那 p+1 个四元数。将左侧再按 Λ(2q) 的算术像取商，得到的实际双陪集图在两个分支分别与论文的底简单图同构。树上对相邻顶点求和恰好给出有限图按全部标签求和的邻接算子，保留重边和环 | `PadicBruhatTits`，`LPSPadicTreeOrbit`，`LPSPadicDoubleCoset`，`LPSPadicWeightedAdjacency` |
| 引言的极值图族 | 非剩余分支的 4/3 围长系数的有限形式。每个允许的 p 有任意大的非剩余型 q。可令实际 PSL 简单图的围长和色数同时任意大，同时令独立数占比任意小 | `LPSInfiniteFamilies`，`LPSFamilyPaper` |

## 为什么有些原句需要更正

- **引理 4.4。** 取 p=5，令 G 在 5 的倍数上为 0，其余处为 1。对每个 k，5ᵏ 的除数和中只有 d=1 贡献，所以总和为 1。除以 5ᵏ 后趋于 0，原文声称的恒等于 0 不成立。这个反例和原文实际使用的互素版本都已核验。
- **定理 5.1。** 取 p=65537、q=5，则勒让德符号为 −1，PGL₂(𝔽₅) 有 120 个顶点。底图连通且直径恰为 2。原上界是 1+2 log₆₅₅₃₇(240)，由于 240²=57600<65537，它严格小于 2。具体证明包含 60 个四元数证人及其模 5 后互异的证明。Donald Knuth 在 Stanford GraphBase 的 `girth.w`（“Bounds”部分）也指出原文这一步须区分二部图中两点所在部的奇偶性，并写出了相应的修正界。[Knuth 的说明](https://sources.debian.org/src/sgb/1:20210202-1/girth.w/)
- **简单图的约定。** p=61、q=5 时 PSL 分支仅 60 个顶点，普通简单图无法达到 62 度。另取 p=65521、q=5，若把引言平方剩余分支的染色和独立数公式直接套到底简单图，色数下界超过 60，独立数上界小于 1。命题 5.2 对满足其正则谱假设的简单图成立。

引言第 263 页的结论允许事先指定围长下限。`prescribed_independence_exponent` 证明，对每个正整数 g，存在普通 PSL 底图，其围长至少为 g，独立数至多为 n^{1−1/(3g)}。当 g≥2 时，`regular_prescribed_independence_exponent` 还保证底图确有 p+1 个不同的邻点。当 g≥5 时，`prescribed_independence_exponent_large` 允许把 p 和 q 同时取得任意大。证明利用模 4 的等差数列素数定理和有限二次特征和估计，在两个给定区间内选出合适的素数。g=1 的单独证人取 p=89、q=5，底图合并了重边。包内的 Python 整数穷举（`verification/lps1988/small-simple-graph/`）还核验了一个例子。(p,q)=(509,17) 给出 2448 个顶点的 510 正则简单图，独立数至多 180，且 180³ ≤ 2448²。此加强例单独由脚本核验。此外，`prescribed_girth` 固定 p=5，对一切充分大的 g 给出同一指数。

本工程按数学命题组织证明。模形式、Picard 群、Hecke 算子以及四平方表示数使用已有的形式化结果。对于平方剩余分支，`GeneralSpectrumDiameter` 从两个具体的四元数代表元还推出 q⁴ ≤ 16pᴰ，其中 D 为底图直径。局部解释中，Hamilton 四元数在 ℚₚ 上的分裂使用 Hensel 引理。Λ(2) 的忠实射影像是离散子群，其子群无挠。Λ(2) 和两支的 Λ(2q) 在局部群中的商空间均紧。PGL₂(ℤₚ) 在 PGL₂(ℚₚ) 中的像既紧又开。格的位似类上的树使用 Ludwig 和 Merten 的形式化，归属、锁定版本与许可证见 `LPS1988/OriginalProof/Vendor/BruhatTits/UPSTREAM.md`。完整双陪集图识别见上表。关于其他算术群的一般自守形式理论、历史优先权和引述的备选证明路线，均未作逐句形式化。

## Palomar 登记范围

本次选取定理 4.1 的两个声明。`LPS1988.Palomar.psl_ramanujan` 处理平方剩余分支，排除单重特征值 (p+1) 后给出 Ramanujan 界。`LPS1988.Palomar.pgl_ramanujan` 处理非剩余分支，两个单重的平凡特征值为 ±(p+1)。两条声明也给出 p+1 个四元数标签、每个标签对应的射影矩阵，以及这些标签生成整个顶点群的结论。上表列出的围长、直径和其他结果另有各自的核验入口。

[Challenge](Challenge.lean) 只从 Mathlib 导入。它取模 q 满足 x²+y²+1=0 的解中编码 qx+y 最小的一组，用它写出每个四元数的矩阵，再按标签求和定义邻接算子。[Solution](Solution.lean) 证明这个最小编码等于原实现算出的编码，将两个邻接算子逐点等同，并调用两支已经证明的谱定理。待比较的声明与允许的公理见 [Comparator 配置](comparator.json)。数学来源、贡献和审阅记录见 [formalization.yaml](formalization.yaml)。

在下节的依赖缓存命令运行后，可单独复核本条目。最后一条命令使用 Linux 的 `bubblewrap` 执行隔离比较，并启用 NanoDa。公开 GitHub 仓库也可从 Actions 手动运行 [Palomar 完整预检](.github/workflows/palomar-preflight.yml)，核验所选提交。

```sh
lake build +Challenge:olean +Solution:olean
lake env lean verification/lps1988/PalomarAudit.lean
lake comparator --config comparator.json
```

## 复核

解压后从项目根目录运行，首次构建需要下载锁定的依赖及数学库缓存。

```sh
lake exe cache get
lake build +LPS1988:olean
lake env lean verification/lps1988/ConsumerAudit.lean
lake env lean verification/lps1988/checks/GeneralSpectrumPaperAudit.lean
lake env lean verification/lps1988/checks/KestenMcKayLimitAudit.lean
lake env lean verification/lps1988/checks/GeneralCombinatoricsCounterexampleExactAudit.lean
sha256sum -c SHA256SUMS
```

整包的公开导入检查在 `verification/lps1988/ConsumerAudit.lean` 和同名日志，`dependency-closure.json` 记录从 `LPS1988` 可达的项目模块数量，`source-scan.json` 记录证明源码的扫描结果及 Challenge 的两处题面占位符，`aggregate.json` 记录公开入口的编译结果。可运行 `python3 verification/lps1988/scan_lps_sources.py .` 重做源码扫描。表中的源模块位于 [OriginalProof/Section2](LPS1988/OriginalProof/Section2/)。带 `_of_representation` 的中间定理把表示数估计作为参数。上表列出的最终谱定理已证明这个估计。核验文件中的 `#print axioms` 会递归报告依赖，最终声明使用的公理限于 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。

`BUILD-INPUTS.json` 和 `SOURCE-MODULES.tsv` 列出本次发布的构建输入和源码校验值。许可证和上游归属见 `LICENSE`、`NOTICE`、`third-party/` 和 [Bruhat–Tits 来源说明](LPS1988/OriginalProof/Vendor/BruhatTits/UPSTREAM.md)。根目录的 `NOTICE` 记录了早期版本的来源与当时的工作进度。
