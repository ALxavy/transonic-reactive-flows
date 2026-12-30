# 论文公式的 Lean 4 形式化核验

目标论文：[三维锥形扩张管道中的跨声速燃烧反应流](../三维锥形扩张管道中的跨声速燃烧反应流.pdf)  
工具链：`leanprover/lean4:v4.37.0`，Mathlib `v4.37.0`。

## 范围说明

目标范围为 A、B、C：激波后 ODE 解层与引理 2.1、变分/单调性/深度一分类、极值计数与定理 1.1。工程包括一般有限线性反应网络和所需的解析 ODE 依赖。定理 3.4 的完整上界和最优性（D/E）、稳定性及第 4、5 章数值比较不在本次范围内；已有 `C_*` 常数与标量积分公式予以保留。

在本工程的有限线性网络及热预算条件下，选定的 A+B+C 真实网络结论已闭合：固定网络对所有背压共有有限解数上界；入口可达深度一有按初始阈值比较的完整分类、两解上界与锐性；入口可达深度二可实现任意有限解数。下述结果不外推到未建模的反应网络。

## 当前状态

### 已完成并编译

- `Basic`、`ScalarBounds`、`WidthIntegral`、`Variation`、`Entropy`、`Construct`、`Kinetics`：原有精确公式核、标量常数、解析恒等式和显式两步链公式。
- `Model/Upstream`、`UpstreamDeriv`、`UpstreamContinuous`、`UpstreamDerivBounds`：上游等熵支 `U(r)`、`j(r)` 的存在唯一、端点值、单调性、导数闭式和统一导数界。
- `Model/UpstreamAnalytic`：上游状态在物理区间内部解析，并在闭区间每一点具有与原状态局部一致的解析延拓。
- `Model/StateBounds`、`Model/Heat`、`Model/GlobalExistence`、`Model/Lemma21Bounds`：热释放预算、全局 ODE 解存在唯一、首次出口时间、引理 2.1 的全部状态界。
- `Model/Outlet`、`Model/ExitCurve`、`Model/ExitJDeriv`：出口压力 `P(s)`、出口时刻 `t(s)` 的连续性与严格反单调性、反函数 `shockFromTime`、压力随停留时间的无条件导数 `P'(t)=m b/(R²d)(Γ-g)`。
- `Analysis/ODESensitivity`、`Model/ParametricFlow`、`Model/Sensitivity`、`Model/VariationBounds`：一阶参数变分、`β` 的 Riccati 方程及 `-4/5<β≤5/7`、`η>0`、`ηΛ>27/20`、出口时间导数。
- `Model/ShortTimeBounds`：短时出口处 `237/1000<a<316/1000`、`10<Γ<153/10`。
- `Model/SecondVariation`、`Model/SecondVariationInstance`、`Model/SecondDerivative`：二阶变分条件接口、真实流在出口前的二阶参数可微性、积分因子解 `secondVariationE`、`|E|<3` 的系数界归约。
- `Model/ShortTimeSecondVariation`：无条件短时 `|secondVariationE g s0 (exitTime g s0)| < 3`，并给出 `jUpSecondDeriv` 的闭式与上界、`|A|≤3`、`|C|≤35`。
- `Model/SecondVariationIdentification`：将真实二阶变分 Z 的 `(Z_B η-B Z_η)/η³` 识别为 `secondVariationE`，并给出线性化 ODE 的唯一性。
- `Model/LocalExtendedFlow`：跨越出口的四维局部流族 `exists_localExtendedFlow_state`，包含 Picard–Lindelöf 构造、四维 ODE、统一盒界、出口前与真实流一致、出口边界等于 `(exitState, exitEta, exitB)`。
- `Model/ExitBetaDeriv`：真实出口 `β_e` 的参数导数 `exitBetaDerivative_of_realFlow`，以及无条件真实 `ExitGammaData`：`actual_exitGammaData`。
- `Analysis/Counting`、`Analysis/DepthOne`：抽象单调分支计数公式（含边界情形）；深度一压力曲线的至多两解分类（给定阈值导数条件）。
- `Analysis/FiniteZeros`：实解析函数在紧区间上的零点有限性、临界点有限性。
- `Analysis/UniformFiberBound`：由有限临界点证明各水平集的统一基数上界；逐点局部解析延拓可推出每个水平集有限及所有背压共用一个上界，真实有限网络的延拓由 `Theorems/NetworkAnalyticFlow` 证明。
- `Analysis/AnalyticImplicit`、`Analysis/AnalyticGluing`：解析隐函数及其局部唯一性；将闭区间逐点局部解析延拓拼接为整个区间的连通开邻域上的解析延拓。
- `Analysis/AnalyticODE`：任意实 Banach 状态空间上，非自治向量场只需在给定时间—状态点附近解析，即存在对初值和时间联合解析的局部流；流在附近满足初值和双侧 ODE，且附近任意相同初值的局部经典解唯一。证明通过解析路径提升和归一化 Picard 方程构造，不预设解或流的解析性。
- `Analysis/AnalyticODEContinuation`：局部流可同时解析依赖变化的起始时间、起始状态和终止时间；沿参考轨道拼接局部解析流，在出口构造与真实解局部一致的解析流，不要求预设统一 Lipschitz 常数。
- `Analysis/AnalyticODEExamples`：验证局部解析的非自治非线性向量场、任意初始时刻和变化初值；将 `y' = t` 的流在初始时刻两侧与显式解比较，并检验连续路径 Banach 状态空间。
- `Construction/PeakEstimates`、`Construction/Extrema`：一般 `n` 条两步链的峰估计；在显式 `ExtremumData`/`PressureCurve` 下的命题 3.1、引理 3.2。
- `Model/Network`、`Theorems/MainTheorem`：`chainNetwork n`、放热率 `gChain n`、定理 3.3 的计数公式、所有 `0..2n+1` 解数的开区间实现。
- `Model/NetworkBudget`：一般有限网络的化学能下降、总放热极限及总热预算与 `HeatBudget` 的等价。
- `Model/NetworkAnalytic`、`Theorems/NetworkAnalyticFlow`：一般有限网络的化学能、累计放热、焓和非退化区域内的 ODE 向量场解析；将解析流沿真实轨道延拓至出口，得到与真实出口压力局部一致的解析延拓。满足 `networkTotalHeat net ≤ 2 / 5` 时，每个固定网络对所有背压共有有限解数上界。
- `Model/DepthOneNetwork`、`Model/SingleStep`、`Theorems/DepthOneActual`：按正入口组分的可达路径定义深度至多一，证明不可达反应物不影响放热、放热率为有限指数混合；满足热预算时，任意背压下真实激波位置有限且至多两个，单步网络在正背压下达到两解。旧的全图深度条件是更强的特例。
- `Theorems/DepthOneEndpoint`：证明变分比值相对初值的变化绝对值不超过停留时间的五倍，进而证明真实阈值在零停留时间处的内部单侧极限为 `Gamma0 = 1323 * sqrt 5 / 250`。
- `Theorems/DepthOneClassification`：证明相等情形下阈值从初值严格上升，并对一般入口可达深度一有限网络给出真实激波位置的精确计数。若 `g(0) ≤ Gamma0`，仅 `P_f < p < P_in` 时有一解；若 `g(0) > Gamma0`，存在唯一内部极小值 `P_min`，依次在 `p < P_min`、`p = P_min`、`P_min < p < P_f`、`P_f ≤ p < P_in`、`p ≥ P_in` 时有 0、1、2、1、0 解，其中 `P_in = outletPressure g 1`。两端激波位置均不计入。
- `Model/NetworkDepth`：在有限线性网络模型内定义全图与入口可达深度至多二、深度恰为二。
- `Theorems/ActualInstantiation`：`gChain_heatBudget`、`outletPressure_one_gt`、实际压力曲线 `actualPressure`、给定 `ExitGammaFamily n` 时的 `actualExtremumInstantiation_of_exitGammaFamily : ActualExtremumInstantiation n`。
- `Theorems/GammaEstimates`：内点出口阈值的强全局下界 `Γ>15/2+1/1000` 与短时强界 `101/10<Γ<152/10`；旧的闭区间阈值界还依赖显式的 `ExitGammaFamily` 端点连续性条件。
- `Theorems/GammaContinuity`：`exitBeta`、`exitGamma` 在内点连续，`actualGammaFun` 在开区间 `(0, exitTime g 1)` 连续；并证明只需 `exitGamma` 在 `s=1` 与 `s=R` 的两个单侧端点连续性即可得到完整闭区间连续性，从而得到 `actualExtremumInstantiation_of_exitGamma_endpoints`。
- `Theorems/InteriorInstantiation`：用内部截断阈值 `gammaExt` 绕开端点连续性问题，构造用于定位临界点的辅助压力；该模块的辅助压力计数不能单独当作真实出口压力计数。
- `Theorems/ActualExtrema`、`Theorems/CountRealization`：在整个物理时间开区间证明真实出口压力恰有 `2n` 个临界点、极值二阶非退化、交替单调，以及引理 3.2 的四个定量高度界与峰谷严格嵌套；将定理 3.3 的计数公式转移到真实网络和激波位置，证明每个 `0..2n+1` 解数均在正背压开区间实现。`inletDepthTwo_realizes_any_shockCount` 对每个自然数构造满足热预算、入口可达深度恰为二的网络，并显式证明对应激波水平集有限。
- `Theorems/FiniteBoundReduction`、`Theorems/FiniteBoundExtension`：在总热预算下证明出口压力非常值；证明全局压力的区间外默认定义在右端点不连续，并将固定网络的有限解数归约到真实压力在物理闭区间逐点具有局部解析延拓。
- `Theorems/AnalyticFlowExit`：对一般有限线性网络，若局部时间—状态流解析、与真实出口曲线局部一致且在出口满足 ODE，则构造真实出口压力的局部解析延拓，并推出每个背压下固定网络的解数有限；横截条件由已证的出口速度正下界推出，不再另作假设。该条件接口仍显式要求解析流及其与真实解的一致性。

### 范围边界

1. **阈值端点与旧 `ExitGammaFamily` 接口**：该结构仍要求 `gamma_cont`，而真实多解构造已通过内部截断路线绕开。`Theorems/GammaContinuity` 将旧接口的连续性归约为
   `ContinuousWithinAt (exitGamma (gChain n)) (Icc 1 R) R` 和
   `ContinuousWithinAt (exitGamma (gChain n)) (Icc 1 R) 1` 两个端点单侧连续性。
   短时 `|E|<3`、内点短时值界与全局下界已无条件证明。`exitEta/exitB` 在 `s=1` 用边界双侧 `deriv`，在 `s=R` 用 `limUnder (𝓝[<] 0)`；上游量在物理区间外有截断，故不能直接把现有端点定义等同于内部单侧极限。深度一分类直接使用已证的内部单侧极限，不依赖这个旧接口。
2. 定理 3.4 的完整上界、最优性；第 4、5 章及稳定性（不在本次范围内）。

一般网络的解析延拓是与真实出口压力在物理区间局部一致的延拓，并非声称截断后的 `exitState` 或全局压力定义在区间外解析。旧接口 `finite_network_outletPressure_levelSet_of_analyticOnNhd` 的全局解析前提在热预算下不成立，不是上述无条件统一界的依据。

### 特别说明

- `actualExtremumInstantiation_noFamily` 中的辅助曲线与 `ActualExtrema` 中的真实压力曲线不可混同；真实计数由后者另行证明。
- `SecondVariationData`、`DepthOneData` 中的结构字段仍是**显式条件**；深度一真实网络分类使用 `inletDepthOne_network_shockCount_of_initial_le` 和 `inletDepthOne_network_shockCount_of_initial_gt`，不依赖把这些字段当作无条件假设。
- `actual_exitGammaData` 是无条件真实出口数据；旧的 `actualExtremumInstantiation_of_exitGammaFamily` 仍以 `ExitGammaFamily n` 为前提。
- 这些网络结论适用于 `LinearNetwork` 明确给出的有限状态、非负反应速率、非负初始组分及逐边非负放热条件；不能直接外推到未建模的反应网络。

## 构建与公理审计

安装 `elan` 后，在本目录首次构建时执行：

```text
lake update
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`lean-toolchain` 固定 Lean 4.37.0，`lakefile.toml` 指定 Mathlib v4.37.0。仓库不跟踪原工作区依赖本机路径的 manifest；`lake update` 会生成适用于当前环境的 manifest。Windows 用户也可在安装依赖后运行 `build.ps1` 和 `audit.ps1`。

`AxiomAudit.lean` 覆盖通用解析流及唯一性、一般网络预算、真实深度一精确分类与两解界、真实多解构造及解析性归约等关键定理。审计只检查所列定理的内核公理依赖；对条件定理仍需同时阅读其显式前提。

## 模块目录

- 根模块：`TransonicVerification.lean`
- 基础与公式核：`Basic`、`ScalarBounds`、`WidthIntegral`、`Variation`、`Entropy`、`Construct`、`Kinetics`
- 上游/ODE/出口：`Model/Upstream*`、`Model/StateBounds`、`Model/Heat`、`Model/GlobalExistence`、`Model/Lemma21Bounds`、`Model/Outlet`、`Model/ExitCurve`、`Model/ExitJDeriv`
- 变分/短时/二阶：`Analysis/ODESensitivity`、`Model/ParametricFlow`、`Model/Sensitivity`、`Model/VariationBounds`、`Model/ShortTimeBounds`、`Model/ShortTimeSecondVariation`、`Model/SecondVariation`、`Model/SecondVariationInstance`、`Model/SecondDerivative`、`Model/SecondVariationIdentification`、`Model/LocalExtendedFlow`、`Model/ExitBetaDeriv`
- 计数/解析性：`Analysis/Counting`、`Analysis/DepthOne`、`Analysis/DepthOneHeat`、`Analysis/FiniteZeros`、`Analysis/UniformFiberBound`、`Analysis/AnalyticImplicit`、`Analysis/AnalyticGluing`、`Analysis/AnalyticODE`、`Analysis/AnalyticODEContinuation`、`Analysis/AnalyticODEExamples`
- 构造与网络：`Construction/PeakEstimates`、`Construction/Extrema`、`Model/Network`、`Model/NetworkBudget`、`Model/NetworkAnalytic`、`Model/SingleStep`、`Model/DepthOneNetwork`、`Model/NetworkDepth`
- 主定理与实例化：`Theorems/MainTheorem`、`Theorems/ActualInstantiation`、`Theorems/GammaEstimates`、`Theorems/GammaContinuity`、`Theorems/InteriorInstantiation`、`Theorems/FiniteBoundReduction`、`Theorems/FiniteBoundExtension`、`Theorems/AnalyticFlowExit`、`Theorems/NetworkAnalyticFlow`、`Theorems/DepthOneActual`、`Theorems/DepthOneEndpoint`、`Theorems/DepthOneClassification`、`Theorems/CountRealization`、`Theorems/ActualExtrema`
- 审计：`AxiomAudit.lean`、`build.ps1`、`audit.ps1`

## 状态小结

在上述有限线性网络及热预算条件下，固定网络的真实激波解数有与背压无关的有限上界；入口可达深度一的完整分类包括初始阈值相等及端点背压情形，上界为二且可达到；入口可达深度二时，对任意自然数均存在相应解数的真实网络。
