import TransonicVerification.Model.SecondVariation
import TransonicVerification.Model.ExitJDeriv

/-!
# 二阶变分数据的真实流实例化接口

本模块尝试把 `SecondVariation.lean` 中抽象的二阶变分接口接回真实的参数流
`ParametricFlow`、`Sensitivity` 与 `ExitJDeriv`。

目前完成的部分：

* 把一阶变分 `paramEta`、`paramB` 在出口时刻用真实左极限 `exitEta`、`exitB`
  延拓，证明延拓后仍为连续函数；
* 在出口时刻 `T = exitTime g s0` 实例化 `SensitivityData`；
* 在给定的二阶变分函数 `E` 与出口 `β_e` 可微性前提下，从
  `SecondVariationData` 构造 `ExitGammaData`，其中 `outletJ` 的导数等
  已由 `ExitJDeriv` 无条件实例化；
* 把二阶变分方程写成线性方程 `E'=a(t)E+c(t)`，用积分因子显式构造
  `secondVariationE`，并证明它满足 `SecondVariationData`（初值 `j''(s0)`、
  连续性与式 (2.4.12)）。因此 `exists_secondVariationData_at_exit` 无条件成立；
* 给出先验界 `secondVariationE_abs_le` 与 `|E(T)|<3` 的显式归约
  `secondVariationE_abs_lt_three`：只需系数界、初值界与一个纯数值不等式；
* 给出扩展系统 `(r,J,η,B)` 上“一阶变分对 `s` 可微”的通用接口
  `exists_secondVariation_derivative`（对 `ODESensitivity` 的一阶变分定理
  作四维特化）。

尚未从真实参数流证明的是：`E = ∂ₛβ/η` 的构造（等价于一阶变分对 `s`
的二阶可微性）、`exitBeta` 对 `s` 的可微性，以及把上述扩展系统接口的
ODE、盒估计与 `jUp` 二阶可微性假设真正验证掉。它们在本文件中保持为显式
前提（`ExitBetaDerivative` 与接口假设），没有被隐藏或冒充为已证结论。
-/

set_option maxHeartbeats 1600000

noncomputable section

namespace TransonicReaction

open Real Set Filter Function MeasureTheory
open scoped Topology NNReal

/-! ### 出口时刻的一阶变分延拓 -/

/-- 把 `paramEta` 在出口时刻的值改为真实左极限 `exitEta`。 -/
noncomputable def exitParamEta (g : ℝ → ℝ) (s0 : ℝ) : ℝ → ℝ :=
  Function.update (paramEta g s0) (exitTime g s0) (exitEta g s0)

/-- 把 `paramB` 在出口时刻的值改为真实左极限 `exitB`。 -/
noncomputable def exitParamB (g : ℝ → ℝ) (s0 : ℝ) : ℝ → ℝ :=
  Function.update (paramB g s0) (exitTime g s0) (exitB g s0)

lemma exitParamEta_eq_of_ne {g : ℝ → ℝ} {s0 t : ℝ}
    (ht : t ≠ exitTime g s0) : exitParamEta g s0 t = paramEta g s0 t := by
  simp [exitParamEta, Function.update, ht]

lemma exitParamB_eq_of_ne {g : ℝ → ℝ} {s0 t : ℝ}
    (ht : t ≠ exitTime g s0) : exitParamB g s0 t = paramB g s0 t := by
  simp [exitParamB, Function.update, ht]

lemma exitParamEta_at_exit {g : ℝ → ℝ} (s0 : ℝ) :
    exitParamEta g s0 (exitTime g s0) = exitEta g s0 := by
  simp [exitParamEta]

lemma exitParamB_at_exit {g : ℝ → ℝ} (s0 : ℝ) :
    exitParamB g s0 (exitTime g s0) = exitB g s0 := by
  simp [exitParamB]

/-- `paramEta` 在 `0` 处关于时间右连续。 -/
lemma paramEta_continuousWithinAt_zero {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ContinuousWithinAt (paramEta g s0) (Icc 0 (exitTime g s0)) 0 := by
  let T : ℝ := exitTime g s0 / 2
  have hTpos : 0 < T := by
    dsimp [T]
    linarith [exitTime_pos_of_mem_Ioo hs0 hg]
  have hTlt : T < exitTime g s0 := by
    dsimp [T]
    linarith [exitTime_pos_of_mem_Ioo hs0 hg]
  obtain ⟨y, hy0, hycont, hys, _hyode, _hyunif⟩ :=
    globalState_param_deriv hs0 hg (T := T) ⟨hTpos, hTlt⟩
  have hycont0 : ContinuousWithinAt y (Icc 0 T) 0 :=
    hycont.continuousWithinAt ⟨le_rfl, le_of_lt hTpos⟩
  have heta0 : paramEta g s0 0 = (y 0).1 := by
    have hder := hys 0 ⟨le_rfl, le_of_lt hTpos⟩
    have hfst : HasDerivAt (fun s => (globalState g s 0).1) (y 0).1 s0 := by
      simpa using hder.hasFDerivAt.fst.hasDerivAt
    dsimp [paramEta]
    exact hfst.deriv
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rw [Metric.continuousWithinAt_iff] at hycont0
  obtain ⟨δ, hδpos, hδ⟩ := hycont0 ε hε
  refine ⟨min δ T, lt_min hδpos hTpos, ?_⟩
  intro x hx hxdist
  have hxT : x ∈ Icc 0 T := by
    refine ⟨hx.1, ?_⟩
    have hxabs : |x| < T := by
      have hdist : dist x 0 < T := lt_of_lt_of_le hxdist (min_le_right _ _)
      simpa [Real.dist_eq] using hdist
    rw [abs_of_nonneg hx.1] at hxabs
    exact le_of_lt hxabs
  have hderx := hys x hxT
  have hfstx : HasDerivAt (fun s => (globalState g s x).1) (y x).1 s0 := by
    simpa using hderx.hasFDerivAt.fst.hasDerivAt
  have hetax : paramEta g s0 x = (y x).1 := by
    dsimp [paramEta]
    exact hfstx.deriv
  have hd := hδ hxT (lt_of_lt_of_le hxdist (min_le_left _ _))
  have hle : dist ((y x).1) ((y 0).1) ≤ dist (y x) (y 0) := by
    rw [Real.dist_eq, dist_eq_norm]
    exact abs_fst_sub_le_norm (y x) (y 0)
  calc
    dist (paramEta g s0 x) (paramEta g s0 0)
        = dist ((y x).1) ((y 0).1) := by rw [hetax, heta0]
    _ ≤ dist (y x) (y 0) := hle
    _ < ε := hd

/-- `paramB` 在 `0` 处关于时间右连续。 -/
lemma paramB_continuousWithinAt_zero {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ContinuousWithinAt (paramB g s0) (Icc 0 (exitTime g s0)) 0 := by
  let T : ℝ := exitTime g s0 / 2
  have hTpos : 0 < T := by
    dsimp [T]
    linarith [exitTime_pos_of_mem_Ioo hs0 hg]
  have hTlt : T < exitTime g s0 := by
    dsimp [T]
    linarith [exitTime_pos_of_mem_Ioo hs0 hg]
  obtain ⟨y, hy0, hycont, hys, _hyode, _hyunif⟩ :=
    globalState_param_deriv hs0 hg (T := T) ⟨hTpos, hTlt⟩
  have hycont0 : ContinuousWithinAt y (Icc 0 T) 0 :=
    hycont.continuousWithinAt ⟨le_rfl, le_of_lt hTpos⟩
  have hB0 : paramB g s0 0 = (y 0).2 := by
    have hder := hys 0 ⟨le_rfl, le_of_lt hTpos⟩
    have hsnd : HasDerivAt (fun s => (globalState g s 0).2) (y 0).2 s0 := by
      simpa using hder.hasFDerivAt.snd.hasDerivAt
    dsimp [paramB]
    exact hsnd.deriv
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rw [Metric.continuousWithinAt_iff] at hycont0
  obtain ⟨δ, hδpos, hδ⟩ := hycont0 ε hε
  refine ⟨min δ T, lt_min hδpos hTpos, ?_⟩
  intro x hx hxdist
  have hxT : x ∈ Icc 0 T := by
    refine ⟨hx.1, ?_⟩
    have hxabs : |x| < T := by
      have hdist : dist x 0 < T := lt_of_lt_of_le hxdist (min_le_right _ _)
      simpa [Real.dist_eq] using hdist
    rw [abs_of_nonneg hx.1] at hxabs
    exact le_of_lt hxabs
  have hderx := hys x hxT
  have hsndx : HasDerivAt (fun s => (globalState g s x).2) (y x).2 s0 := by
    simpa using hderx.hasFDerivAt.snd.hasDerivAt
  have hBx : paramB g s0 x = (y x).2 := by
    dsimp [paramB]
    exact hsndx.deriv
  have hd := hδ hxT (lt_of_lt_of_le hxdist (min_le_left _ _))
  have hle : dist ((y x).2) ((y 0).2) ≤ dist (y x) (y 0) := by
    rw [Real.dist_eq, dist_eq_norm]
    exact abs_snd_sub_le_norm (y x) (y 0)
  calc
    dist (paramB g s0 x) (paramB g s0 0)
        = dist ((y x).2) ((y 0).2) := by rw [hBx, hB0]
    _ ≤ dist (y x) (y 0) := hle
    _ < ε := hd

/-- 在首次出口之前，`paramEta` 关于时间连续到端点。 -/
lemma paramEta_continuousWithinAt_of_lt_exit {g : ℝ → ℝ} {s0 t : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 ≤ t) (ht : t < exitTime g s0) :
    ContinuousWithinAt (paramEta g s0) (Icc 0 (exitTime g s0)) t := by
  rcases eq_or_lt_of_le ht0 with h | h
  · subst h
    exact paramEta_continuousWithinAt_zero hs0 hg
  · exact (paramEta_hasDerivAt hs0 hg h ht).continuousAt.continuousWithinAt

/-- 在首次出口之前，`paramB` 关于时间连续到端点。 -/
lemma paramB_continuousWithinAt_of_lt_exit {g : ℝ → ℝ} {s0 t : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 ≤ t) (ht : t < exitTime g s0) :
    ContinuousWithinAt (paramB g s0) (Icc 0 (exitTime g s0)) t := by
  rcases eq_or_lt_of_le ht0 with h | h
  · subst h
    exact paramB_continuousWithinAt_zero hs0 hg
  · exact (paramB_hasDerivAt hs0 hg h ht).continuousAt.continuousWithinAt

/-- 出口延拓后的 `exitParamEta` 在 `[0,exitTime]` 上连续。 -/
lemma exitParamEta_continuousOn {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ContinuousOn (exitParamEta g s0) (Icc 0 (exitTime g s0)) := by
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  intro t ht
  by_cases hteq : t = exitTime g s0
  · subst hteq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hlim := paramEta_tendsto_exitEta hs0 hg
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ, hδpos, hδ⟩ := hlim ε hε
    refine ⟨min δ (exitTime g s0), lt_min hδpos hT0pos, ?_⟩
    intro x hx hxdist
    by_cases hxT : x = exitTime g s0
    · subst hxT
      simp only [exitParamEta_at_exit]
      simpa using hε
    · have hxlt : x < exitTime g s0 := lt_of_le_of_ne hx.2 hxT
      have hmem : x ∈ Iio (exitTime g s0) := hxlt
      have hdx : dist x (exitTime g s0) < δ :=
        lt_of_lt_of_le hxdist (min_le_left _ _)
      have hd := hδ hmem hdx
      simpa [exitParamEta_eq_of_ne (ne_of_lt hxlt), exitParamEta_at_exit] using hd
  · have hcont := paramEta_continuousWithinAt_of_lt_exit hs0 hg ht.1
      (lt_of_le_of_ne ht.2 hteq)
    refine hcont.congr_of_eventuallyEq ?_ ?_
    · have hmem : {exitTime g s0}ᶜ ∈ 𝓝 t := compl_singleton_mem_nhds hteq
      filter_upwards [nhdsWithin_le_nhds hmem] with x hx
      have hxne : x ≠ exitTime g s0 := by simpa using hx
      exact exitParamEta_eq_of_ne hxne
    · exact exitParamEta_eq_of_ne hteq

/-- 出口延拓后的 `exitParamB` 在 `[0,exitTime]` 上连续。 -/
lemma exitParamB_continuousOn {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ContinuousOn (exitParamB g s0) (Icc 0 (exitTime g s0)) := by
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  intro t ht
  by_cases hteq : t = exitTime g s0
  · subst hteq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hlim := paramB_tendsto_exitB hs0 hg
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ, hδpos, hδ⟩ := hlim ε hε
    refine ⟨min δ (exitTime g s0), lt_min hδpos hT0pos, ?_⟩
    intro x hx hxdist
    by_cases hxT : x = exitTime g s0
    · subst hxT
      simp only [exitParamB_at_exit]
      simpa using hε
    · have hxlt : x < exitTime g s0 := lt_of_le_of_ne hx.2 hxT
      have hmem : x ∈ Iio (exitTime g s0) := hxlt
      have hdx : dist x (exitTime g s0) < δ :=
        lt_of_lt_of_le hxdist (min_le_left _ _)
      have hd := hδ hmem hdx
      simpa [exitParamB_eq_of_ne (ne_of_lt hxlt), exitParamB_at_exit] using hd
  · have hcont := paramB_continuousWithinAt_of_lt_exit hs0 hg ht.1
      (lt_of_le_of_ne ht.2 hteq)
    refine hcont.congr_of_eventuallyEq ?_ ?_
    · have hmem : {exitTime g s0}ᶜ ∈ 𝓝 t := compl_singleton_mem_nhds hteq
      filter_upwards [nhdsWithin_le_nhds hmem] with x hx
      have hxne : x ≠ exitTime g s0 := by simpa using hx
      exact exitParamB_eq_of_ne hxne
    · exact exitParamB_eq_of_ne hteq

lemma exitParamEta_zero {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    exitParamEta g s0 0 = 1 := by
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  rw [exitParamEta_eq_of_ne (ne_of_lt hT0pos)]
  exact paramEta_zero hs0 hg

lemma exitParamB_zero {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    exitParamB g s0 0 = deriv jUp s0 := by
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  rw [exitParamB_eq_of_ne (ne_of_lt hT0pos)]
  exact paramB_zero hs0 hg

/-! ### 出口时刻的 `SensitivityData` 实例化 -/

/-- 在出口时刻 `T = exitTime g s0`，由首次出口解、`exitParamEta`、`exitParamB`
得到真实的 `SensitivityData`。这是把 `VariationBounds`/`ShortTimeBounds` 的
条件化接口接到真实参数流上的关键一步。 -/
theorem sensitivityData_at_exit {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    SensitivityData s0 (exitTime g s0) g
      (fun τ => (exitState g s0 τ).1) (fun τ => (exitState g s0 τ).2)
      (exitParamEta g s0) (exitParamB g s0) := by
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  refine
    { hs := hs0
      hT := le_of_lt hT0pos
      hg := hg
      hpost := exitSolution_postshock hs0Icc hg
      heta0 := exitParamEta_zero hs0 hg
      hB0 := exitParamB_zero hs0 hg
      heta_cont := exitParamEta_continuousOn hs0 hg
      hB_cont := exitParamB_continuousOn hs0 hg
      heta_ode := ?_
      hB_ode := ?_ }
  · intro τ hτ
    have hτne : τ ≠ exitTime g s0 := ne_of_lt hτ.2
    have hder := paramEta_hasDerivAt hs0 hg hτ.1 hτ.2
    have hev : exitParamEta g s0 =ᶠ[𝓝 τ] paramEta g s0 := by
      have hmem : {exitTime g s0}ᶜ ∈ 𝓝 τ := compl_singleton_mem_nhds hτne
      filter_upwards [hmem] with x hx
      exact exitParamEta_eq_of_ne (by simpa using hx)
    have hder' : HasDerivAt (exitParamEta g s0)
        (-(flowU g s0 τ / flowD g s0 τ) * paramB g s0 τ) τ :=
      hder.congr_of_eventuallyEq hev
    have hglob : globalState g s0 τ = exitState g s0 τ :=
      globalState_eq_exitState hs0Icc hg τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
    have hU : flowU g s0 τ = uSmall (exitState g s0 τ).2 (Hfun g τ) := by
      unfold flowU
      rw [hglob]
    have hD : flowD g s0 τ = dDisc (exitState g s0 τ).2 (Hfun g τ) := by
      unfold flowD
      rw [hglob]
    refine hder'.hasDerivWithinAt.congr_deriv ?_
    unfold varEtaDot
    rw [hU, hD, exitParamB_eq_of_ne hτne]
  · intro τ hτ
    have hτne : τ ≠ exitTime g s0 := ne_of_lt hτ.2
    have hder := paramB_hasDerivAt hs0 hg hτ.1 hτ.2
    have hev : exitParamB g s0 =ᶠ[𝓝 τ] paramB g s0 := by
      have hmem : {exitTime g s0}ᶜ ∈ 𝓝 τ := compl_singleton_mem_nhds hτne
      filter_upwards [hmem] with x hx
      exact exitParamB_eq_of_ne (by simpa using hx)
    have hder' : HasDerivAt (exitParamB g s0)
        (flowU g s0 τ * flowA1 g s0 τ * paramB g s0 τ
          - flowU g s0 τ * flowF g s0 τ * paramEta g s0 τ /
              (globalState g s0 τ).1) τ :=
      hder.congr_of_eventuallyEq hev
    have hglob : globalState g s0 τ = exitState g s0 τ :=
      globalState_eq_exitState hs0Icc hg τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
    have hU : flowU g s0 τ = uSmall (exitState g s0 τ).2 (Hfun g τ) := by
      unfold flowU
      rw [hglob]
    have hD : flowD g s0 τ = dDisc (exitState g s0 τ).2 (Hfun g τ) := by
      unfold flowD
      rw [hglob]
    have hA1 : flowA1 g s0 τ =
        varA1 (exitState g s0 τ).1 (exitState g s0 τ).2 (Hfun g τ) := by
      unfold flowA1 varA1
      rw [hglob, hU, hD]
    have hF : flowF g s0 τ =
        varF (exitState g s0 τ).1 (exitState g s0 τ).2 (Hfun g τ) := by
      unfold flowF flowW flowU varF
      rw [hglob]
    have hr : (globalState g s0 τ).1 = (exitState g s0 τ).1 := by rw [hglob]
    refine hder'.hasDerivWithinAt.congr_deriv ?_
    unfold varBDot
    rw [hU, hA1, hF, hr, exitParamEta_eq_of_ne hτne, exitParamB_eq_of_ne hτne]
    ring

/-! ### 出口处 `varF` 的识别 -/

lemma varF_exitState_exitTime {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    varF ((exitState g s0 (exitTime g s0)).1)
      ((exitState g s0 (exitTime g s0)).2) (Hfun g (exitTime g s0)) =
      exitF g s0 := by
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  unfold varF exitF outletW outletU outletJ outletH outletTime
  simp only [outletState]
  rw [exitState_r_exit hs0Icc hg]

/-! ### 出口 `β_e` 可微性的显式接口 -/

/-- 出口 `β_e = B_e/η_e` 对 `s` 可微且导数等于论文公式
`η_e(E_e-𝓛_e)`。这是本文件唯一没有从真实参数流证明的分析前提。 -/
def ExitBetaDerivative (g : ℝ → ℝ) (s0 : ℝ) (E : ℝ → ℝ) : Prop :=
  HasDerivAt (fun s => exitBeta g s)
    (exitEta g s0 * (E (exitTime g s0) -
      varL R (outletJ g s0) (outletH g s0)
        (exitB g s0 / exitEta g s0))) s0

/-- 把真实出口时刻的二阶变分数据与出口 `β_e` 可微性组装成 `ExitGammaData`。
其中 `hT, hrT, hJeq, hEtaEq, hBEq, hJderiv` 均已由已有定理实例化。 -/
theorem exitGammaData_of_realSecondVariation {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) {E : ℝ → ℝ}
    (hsecond : SecondVariationData s0 (exitTime g s0) g
      (fun τ => (exitState g s0 τ).1) (fun τ => (exitState g s0 τ).2)
      (exitParamEta g s0) (exitParamB g s0) E)
    (hbeta : ExitBetaDerivative g s0 E) :
    ExitGammaData g s0 (exitTime g s0)
      (fun τ => (exitState g s0 τ).1) (fun τ => (exitState g s0 τ).2)
      (exitParamEta g s0) (exitParamB g s0) E := by
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hF := varF_exitState_exitTime (g := g) (s0 := s0) hs0 hg
  have hJ : HasDerivAt (fun s => outletJ g s)
      (exitB g s0 - varF ((exitState g s0 (exitTime g s0)).1)
        ((exitState g s0 (exitTime g s0)).2) (Hfun g (exitTime g s0)) *
        exitParamEta g s0 (exitTime g s0)) s0 := by
    have h := outletJ_hasDerivAt (g := g) hg hs0
    refine h.congr_deriv ?_
    rw [hF, exitParamEta_at_exit]
  have hBetaEq : exitParamEta g s0 (exitTime g s0) *
        (E (exitTime g s0) - varL ((exitState g s0 (exitTime g s0)).1)
          ((exitState g s0 (exitTime g s0)).2) (Hfun g (exitTime g s0))
          (exitParamB g s0 (exitTime g s0) /
            exitParamEta g s0 (exitTime g s0))) =
      exitEta g s0 * (E (exitTime g s0) -
        varL R (outletJ g s0) (outletH g s0) (exitB g s0 / exitEta g s0)) := by
    rw [exitParamEta_at_exit, exitParamB_at_exit, exitState_r_exit hs0Icc hg]
    rfl
  have hBeta : HasDerivAt (fun s => exitBeta g s)
      (exitParamEta g s0 (exitTime g s0) *
        (E (exitTime g s0) - varL ((exitState g s0 (exitTime g s0)).1)
          ((exitState g s0 (exitTime g s0)).2) (Hfun g (exitTime g s0))
      (exitParamB g s0 (exitTime g s0) /
            exitParamEta g s0 (exitTime g s0)))) s0 := by
    have h := hbeta
    unfold ExitBetaDerivative at h
    rwa [← hBetaEq] at h
  refine
    { hsecond := hsecond
      hT := rfl
      hrT := exitState_r_exit hs0Icc hg
      hJeq := rfl
      hEtaEq := (exitParamEta_at_exit s0).symm
      hBEq := (exitParamB_at_exit s0).symm
      hJderiv := by simpa [exitParamB_at_exit] using hJ
      hBetaderiv := hBeta }

/-- 只要存在满足 `SecondVariationData` 的 `E` 且出口 `β_e` 满足论文导数公式，
就存在 `ExitGammaData`。 -/
theorem exists_exitGammaData_of_realSecondVariation {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hE : ∃ E : ℝ → ℝ,
      SecondVariationData s0 (exitTime g s0) g
        (fun τ => (exitState g s0 τ).1) (fun τ => (exitState g s0 τ).2)
        (exitParamEta g s0) (exitParamB g s0) E ∧
      ExitBetaDerivative g s0 E) :
    ∃ E : ℝ → ℝ, ExitGammaData g s0 (exitTime g s0)
      (fun τ => (exitState g s0 τ).1) (fun τ => (exitState g s0 τ).2)
      (exitParamEta g s0) (exitParamB g s0) E := by
  obtain ⟨E, hsecond, hbeta⟩ := hE
  exact ⟨E, exitGammaData_of_realSecondVariation hs0 hg hsecond hbeta⟩

/-! ### 二阶变分方程右端的线性系数 -/

/-- 固定初值参数 `s0` 后，实际出口轨道上的 `r` 分量。 -/
abbrev exitR (g : ℝ → ℝ) (s0 : ℝ) : ℝ → ℝ :=
  fun τ => (exitState g s0 τ).1

/-- 固定初值参数 `s0` 后，实际出口轨道上的 `J` 分量。 -/
abbrev exitJ (g : ℝ → ℝ) (s0 : ℝ) : ℝ → ℝ :=
  fun τ => (exitState g s0 τ).2

/-- `secondVariationDot` 中乘以 `E` 的系数 `a(t)`。 -/
noncomputable def secondVariationCoeffA (g : ℝ → ℝ) (s0 τ : ℝ) : ℝ :=
  uSmall (exitJ g s0 τ) (Hfun g τ) *
    (varA1 (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) +
      3 * (exitParamB g s0 τ / exitParamEta g s0 τ) /
        dDisc (exitJ g s0 τ) (Hfun g τ))

/-- `secondVariationDot` 中不依赖 `E` 的项 `c(t)`。 -/
noncomputable def secondVariationCoeffC (g : ℝ → ℝ) (s0 τ : ℝ) : ℝ :=
  uSmall (exitJ g s0 τ) (Hfun g τ) *
    (varLr (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ)
        (exitParamB g s0 τ / exitParamEta g s0 τ) +
      (exitParamB g s0 τ / exitParamEta g s0 τ) *
        varLJ (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ)
          (exitParamB g s0 τ / exitParamEta g s0 τ) -
      (exitParamB g s0 τ / exitParamEta g s0 τ) *
        varL (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ)
          (exitParamB g s0 τ / exitParamEta g s0 τ) /
        dDisc (exitJ g s0 τ) (Hfun g τ))

lemma secondVariationDot_eq_coeff (g : ℝ → ℝ) (s0 τ E : ℝ) :
    secondVariationDot (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ)
        (exitParamB g s0 τ / exitParamEta g s0 τ) E =
      secondVariationCoeffA g s0 τ * E + secondVariationCoeffC g s0 τ := by
  unfold secondVariationDot secondVariationCoeffA secondVariationCoeffC
  ring

/-- 线性系数在实际出口轨道上连续。 -/
lemma continuousOn_secondVariationCoeff {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ContinuousOn (secondVariationCoeffA g s0) (Icc 0 (exitTime g s0)) ∧
      ContinuousOn (secondVariationCoeffC g s0) (Icc 0 (exitTime g s0)) := by
  let I : Set ℝ := Icc 0 (exitTime g s0)
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  have hS : SensitivityData s0 (exitTime g s0) g (exitR g s0) (exitJ g s0)
      (exitParamEta g s0) (exitParamB g s0) := sensitivityData_at_exit hs0 hg
  have hR : ContinuousOn (exitR g s0) I := hS.hpost.hr_cont
  have hJ : ContinuousOn (exitJ g s0) I := hS.hpost.hJ_cont
  have hH : ContinuousOn (fun τ => Hfun g τ) I :=
    Hfun_continuousOn hg (le_of_lt hT0pos)
  have hη : ContinuousOn (exitParamEta g s0) I := hS.heta_cont
  have hB : ContinuousOn (exitParamB g s0) I := hS.hB_cont
  have hRpos : ∀ τ ∈ I, 0 < exitR g s0 τ := fun τ hτ => hS.r_pos hτ
  have hDpos : ∀ τ ∈ I, 0 < dDisc (exitJ g s0 τ) (Hfun g τ) :=
    fun τ hτ => hS.d_pos hτ
  have hJbox : ∀ τ ∈ I, exitJ g s0 τ ∈ Jbox := by
    intro τ hτ
    have hb := postshock_bounds hS.hpost τ hτ
    have hupper : (343 / 100 : ℝ) < jHi := by norm_num [jHi]
    exact ⟨hb.1, le_of_lt (lt_trans hb.2.1 hupper)⟩
  have hHbox : ∀ τ ∈ I, Hfun g τ ∈ Hbox := fun τ hτ => Hfun_bounds hg hτ.1
  have hu : ContinuousOn (fun τ => uSmall (exitJ g s0 τ) (Hfun g τ)) I := by
    have hpair : ContinuousOn (fun τ => (exitJ g s0 τ, Hfun g τ)) I :=
      hJ.prodMk hH
    have hcomp := (contDiffOn_uSmallPair.continuousOn).comp hpair
      (fun τ hτ => ⟨hJbox τ hτ, hHbox τ hτ⟩)
    simpa [Function.comp_def, uSmallPair] using hcomp
  have hradcont : ContinuousOn
      (fun τ => (exitJ g s0 τ) ^ 2 - 4 * A * b * (Hfun g τ)) I :=
    (hJ.pow 2).sub (continuousOn_const.mul hH)
  have hradpos : ∀ τ ∈ I, 0 < (exitJ g s0 τ) ^ 2 - 4 * A * b * (Hfun g τ) := by
    intro τ hτ
    exact radicand_pos_of_mem_Jbox (hJbox τ hτ) (hHbox τ hτ)
  have hD : ContinuousOn (fun τ => dDisc (exitJ g s0 τ) (Hfun g τ)) I := by
    have hsqrt : ContinuousOn
        (fun τ => Real.sqrt ((exitJ g s0 τ) ^ 2 - 4 * A * b * (Hfun g τ))) I :=
      hradcont.sqrt
    simpa [dDisc] using hsqrt
  let β : ℝ → ℝ := fun τ => exitParamB g s0 τ / exitParamEta g s0 τ
  have hβ : ContinuousOn β I :=
    hB.div hη (fun τ hτ => (hS.eta_pos hτ).ne')
  have hVarA1 : ContinuousOn
      (fun τ => varA1 (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ)) I := by
    have hnum : ContinuousOn
        (fun τ => 2 * b * uSmall (exitJ g s0 τ) (Hfun g τ)) I :=
      continuousOn_const.mul hu
    have hden : ContinuousOn
        (fun τ => exitR g s0 τ * dDisc (exitJ g s0 τ) (Hfun g τ)) I :=
      hR.mul hD
    have h := hnum.div hden (fun τ hτ =>
      mul_ne_zero (hRpos τ hτ).ne' (hDpos τ hτ).ne')
    exact h.congr (fun τ _ => by simp [varA1, b])
  have hVarW : ContinuousOn
      (fun τ => varW (exitJ g s0 τ) (Hfun g τ)) I := by
    exact (hJ.sub hu).congr (fun τ _ => by simp [varW])
  have hVarF : ContinuousOn
      (fun τ => varF (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ)) I := by
    have hnum : ContinuousOn
        (fun τ => 2 * varW (exitJ g s0 τ) (Hfun g τ)) I :=
      continuousOn_const.mul hVarW
    have h := hnum.div hR
      (fun τ hτ => (hRpos τ hτ).ne')
    exact h.congr (fun τ _ => by simp [varF, varW])
  have hVarL : ContinuousOn
      (fun τ => varL (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) (β τ)) I := by
    have h1 : ContinuousOn
        (fun τ => varA1 (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) * β τ) I :=
      hVarA1.mul hβ
    have h2 : ContinuousOn
        (fun τ => 2 * varW (exitJ g s0 τ) (Hfun g τ) /
          (exitR g s0 τ) ^ 2) I := by
      have hnum : ContinuousOn
          (fun τ => 2 * varW (exitJ g s0 τ) (Hfun g τ)) I :=
        continuousOn_const.mul hVarW
      have h := hnum.div (hR.pow 2)
        (fun τ hτ => pow_ne_zero 2 (hRpos τ hτ).ne')
      exact h.congr (fun τ _ => by simp)
    have h3 : ContinuousOn
        (fun τ => (β τ) ^ 2 / dDisc (exitJ g s0 τ) (Hfun g τ)) I :=
      (hβ.pow 2).div hD (fun τ hτ => (hDpos τ hτ).ne')
    have h := (h1.sub h2).add h3
    exact h.congr (fun τ _ => by simp [varL])
  have hVarLr : ContinuousOn
      (fun τ => varLr (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) (β τ)) I := by
    have h1 : ContinuousOn
        (fun τ => -varA1 (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) * β τ /
          exitR g s0 τ) I := by
      have := (hVarA1.neg.mul hβ).div hR (fun τ hτ => (hRpos τ hτ).ne')
      exact this.congr (fun τ _ => by simp)
    have h2 : ContinuousOn
        (fun τ => 4 * varW (exitJ g s0 τ) (Hfun g τ) /
          (exitR g s0 τ) ^ 3) I := by
      have hnum : ContinuousOn
          (fun τ => 4 * varW (exitJ g s0 τ) (Hfun g τ)) I :=
        continuousOn_const.mul hVarW
      have h := hnum.div (hR.pow 3)
        (fun τ hτ => pow_ne_zero 3 (hRpos τ hτ).ne')
      exact h.congr (fun τ _ => by simp)
    have h := h1.add h2
    exact h.congr (fun τ _ => by simp [varLr])
  have hVarLJ : ContinuousOn
      (fun τ => varLJ (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) (β τ)) I := by
    have hterm1 : ContinuousOn
        (fun τ => -varA1 (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) *
          (1 / dDisc (exitJ g s0 τ) (Hfun g τ) +
            exitJ g s0 τ / (dDisc (exitJ g s0 τ) (Hfun g τ)) ^ 2) * β τ) I := by
      have hinner : ContinuousOn
          (fun τ => 1 / dDisc (exitJ g s0 τ) (Hfun g τ) +
            exitJ g s0 τ / (dDisc (exitJ g s0 τ) (Hfun g τ)) ^ 2) I :=
        (continuousOn_const.div hD (fun τ hτ => (hDpos τ hτ).ne')).add
          (hJ.div (hD.pow 2) (fun τ hτ => pow_ne_zero 2 (hDpos τ hτ).ne'))
      have h := (hVarA1.neg.mul hinner).mul hβ
      exact h.congr (fun τ _ => by simp)
    have hterm2 : ContinuousOn
        (fun τ => 2 * (1 + uSmall (exitJ g s0 τ) (Hfun g τ) /
          dDisc (exitJ g s0 τ) (Hfun g τ)) / (exitR g s0 τ) ^ 2) I := by
      have hinner : ContinuousOn
          (fun τ => 1 + uSmall (exitJ g s0 τ) (Hfun g τ) /
            dDisc (exitJ g s0 τ) (Hfun g τ)) I :=
        continuousOn_const.add (hu.div hD (fun τ hτ => (hDpos τ hτ).ne'))
      have hnum : ContinuousOn
          (fun τ => 2 * (1 + uSmall (exitJ g s0 τ) (Hfun g τ) /
            dDisc (exitJ g s0 τ) (Hfun g τ))) I :=
        continuousOn_const.mul hinner
      have h := hnum.div (hR.pow 2)
        (fun τ hτ => pow_ne_zero 2 (hRpos τ hτ).ne')
      exact h.congr (fun τ _ => by simp)
    have hterm3 : ContinuousOn
        (fun τ => (β τ) ^ 2 * exitJ g s0 τ /
          (dDisc (exitJ g s0 τ) (Hfun g τ)) ^ 3) I := by
      have h := ((hβ.pow 2).mul hJ).div (hD.pow 3)
        (fun τ hτ => pow_ne_zero 3 (hDpos τ hτ).ne')
      exact h.congr (fun τ _ => by simp)
    have h := (hterm1.sub hterm2).sub hterm3
    exact h.congr (fun τ _ => by simp [varLJ])
  have hCoeffA : ContinuousOn (secondVariationCoeffA g s0) I := by
    have hinner : ContinuousOn
        (fun τ => varA1 (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) +
          3 * β τ / dDisc (exitJ g s0 τ) (Hfun g τ)) I :=
      hVarA1.add ((continuousOn_const.mul hβ).div hD
        (fun τ hτ => (hDpos τ hτ).ne'))
    have h := hu.mul hinner
    exact h.congr (fun τ _ => by simp [secondVariationCoeffA, β])
  have hCoeffC : ContinuousOn (secondVariationCoeffC g s0) I := by
    have hinner : ContinuousOn
        (fun τ => varLr (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) (β τ) +
          β τ * varLJ (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) (β τ) -
          β τ * varL (exitR g s0 τ) (exitJ g s0 τ) (Hfun g τ) (β τ) /
            dDisc (exitJ g s0 τ) (Hfun g τ)) I :=
      (hVarLr.add (hβ.mul hVarLJ)).sub
        ((hβ.mul hVarL).div hD (fun τ hτ => (hDpos τ hτ).ne'))
    have h := hu.mul hinner
    exact h.congr (fun τ _ => by simp [secondVariationCoeffC, β])
  exact ⟨hCoeffA, hCoeffC⟩

/-! ### 二阶变分线性方程的解 -/

/-- `a(t)` 的原函数 `φ(t)=∫_0^t a`。 -/
noncomputable def secondVariationPhi (g : ℝ → ℝ) (s0 : ℝ) : ℝ → ℝ :=
  fun t => ∫ s in (0 : ℝ)..t, secondVariationCoeffA g s0 s

/-- 线性二阶变分方程 `E'=a(t)E+c(t)`、初值 `E(0)=j''(s0)` 的解
（积分因子形式）。它满足 `SecondVariationData` 的方程与初值，但本文件
尚未证明它等于 `∂ₛβ/η`。 -/
noncomputable def secondVariationE (g : ℝ → ℝ) (s0 : ℝ) : ℝ → ℝ :=
  fun t => Real.exp (secondVariationPhi g s0 t) *
    (jUpSecondDeriv s0 +
      ∫ s in (0 : ℝ)..t,
        Real.exp (-(secondVariationPhi g s0 s)) * secondVariationCoeffC g s0 s)

lemma continuousOn_secondVariationPhi {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ContinuousOn (secondVariationPhi g s0) (Icc 0 (exitTime g s0)) := by
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  have hAcont : ContinuousOn (secondVariationCoeffA g s0)
      (Icc 0 (exitTime g s0)) := (continuousOn_secondVariationCoeff hs0 hg).1
  have hAint : IntegrableOn (secondVariationCoeffA g s0)
      (uIcc (0 : ℝ) (exitTime g s0)) volume := by
    rw [uIcc_of_le (le_of_lt hT0pos)]
    exact hAcont.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval
    (f := secondVariationCoeffA g s0) (a := (0 : ℝ)) (b := exitTime g s0) hAint
  have hprim' : ContinuousOn
      (fun x => ∫ s in (0 : ℝ)..x, secondVariationCoeffA g s0 s)
      (Icc 0 (exitTime g s0)) := by
    simpa [uIcc_of_le (le_of_lt hT0pos)] using hprim
  exact hprim'.congr (fun x _ => rfl)

lemma continuousOn_secondVariationE {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ContinuousOn (secondVariationE g s0) (Icc 0 (exitTime g s0)) := by
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  have hφcont : ContinuousOn (secondVariationPhi g s0)
      (Icc 0 (exitTime g s0)) := continuousOn_secondVariationPhi hs0 hg
  have hCcont : ContinuousOn (secondVariationCoeffC g s0)
      (Icc 0 (exitTime g s0)) := (continuousOn_secondVariationCoeff hs0 hg).2
  let ψ : ℝ → ℝ := fun s =>
    Real.exp (-(secondVariationPhi g s0 s)) * secondVariationCoeffC g s0 s
  have hψcont : ContinuousOn ψ (Icc 0 (exitTime g s0)) :=
    (Real.continuous_exp.comp_continuousOn hφcont.neg).mul hCcont
  have hψint : IntegrableOn ψ (uIcc (0 : ℝ) (exitTime g s0)) volume := by
    rw [uIcc_of_le (le_of_lt hT0pos)]
    exact hψcont.integrableOn_Icc
  have hGcont : ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, ψ s)
      (Icc 0 (exitTime g s0)) := by
    have h := intervalIntegral.continuousOn_primitive_interval (f := ψ) (a := (0 : ℝ))
      (b := exitTime g s0) hψint
    simpa [uIcc_of_le (le_of_lt hT0pos)] using h
  have hexp : ContinuousOn (fun x => Real.exp (secondVariationPhi g s0 x))
      (Icc 0 (exitTime g s0)) := Real.continuous_exp.comp_continuousOn hφcont
  have hsum : ContinuousOn
      (fun x => jUpSecondDeriv s0 + ∫ s in (0 : ℝ)..x, ψ s)
      (Icc 0 (exitTime g s0)) := continuousOn_const.add hGcont
  have h := hexp.mul hsum
  exact h.congr (fun x _ => by simp [secondVariationE, ψ])

lemma secondVariationE_zero {g : ℝ → ℝ} {s0 : ℝ} :
    secondVariationE g s0 0 = jUpSecondDeriv s0 := by
  simp [secondVariationE, secondVariationPhi]

/-- 积分因子构造的 `E` 在区间内部满足式 (2.4.12) 的线性方程。 -/
lemma secondVariationE_hasDerivAt {g : ℝ → ℝ} {s0 t : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 < t) (ht : t < exitTime g s0) :
    HasDerivAt (secondVariationE g s0)
      (secondVariationDot (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
        (exitParamB g s0 t / exitParamEta g s0 t) (secondVariationE g s0 t)) t := by
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  let a : ℝ → ℝ := secondVariationCoeffA g s0
  let c : ℝ → ℝ := secondVariationCoeffC g s0
  let φ : ℝ → ℝ := secondVariationPhi g s0
  let E0 : ℝ := jUpSecondDeriv s0
  have hI : uIcc (0 : ℝ) t ⊆ Icc 0 (exitTime g s0) := by
    rw [uIcc_of_le (le_of_lt ht0)]
    intro x hx
    exact ⟨hx.1, le_trans hx.2 (le_of_lt ht)⟩
  have hIoo : Ioo (0 : ℝ) (exitTime g s0) ⊆ Icc 0 (exitTime g s0) := by
    intro x hx
    exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hAcont : ContinuousOn a (Icc 0 (exitTime g s0)) :=
    (continuousOn_secondVariationCoeff hs0 hg).1
  have hCcont : ContinuousOn c (Icc 0 (exitTime g s0)) :=
    (continuousOn_secondVariationCoeff hs0 hg).2
  have hφcont : ContinuousOn φ (Icc 0 (exitTime g s0)) :=
    continuousOn_secondVariationPhi hs0 hg
  have hAmem : Icc 0 (exitTime g s0) ∈ 𝓝 t := Icc_mem_nhds ht0 ht
  have hAat : ContinuousAt a t := hAcont.continuousAt hAmem
  have hAint : IntervalIntegrable a volume (0 : ℝ) t :=
    (hAcont.mono hI).intervalIntegrable
  have hAmeas : StronglyMeasurableAtFilter a (𝓝 t) volume :=
    (hAcont.mono hIoo).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht0, ht⟩
  have hφder : HasDerivAt φ (a t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (f := a) (a := (0 : ℝ)) (b := t) hAint hAmeas hAat
    have h' : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x,
        secondVariationCoeffA g s0 s) (secondVariationCoeffA g s0 t) t := by
      simpa [a] using h
    refine h'.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall (fun x => rfl)
  let ψ : ℝ → ℝ := fun s =>
    Real.exp (-(secondVariationPhi g s0 s)) * secondVariationCoeffC g s0 s
  have hψcont : ContinuousOn ψ (Icc 0 (exitTime g s0)) :=
    (Real.continuous_exp.comp_continuousOn hφcont.neg).mul hCcont
  have hψint : IntervalIntegrable ψ volume (0 : ℝ) t :=
    (hψcont.mono hI).intervalIntegrable
  have hψat : ContinuousAt ψ t := hψcont.continuousAt hAmem
  have hψmeas : StronglyMeasurableAtFilter ψ (𝓝 t) volume :=
    (hψcont.mono hIoo).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht0, ht⟩
  have hGder : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, ψ s) (ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (f := ψ) (a := (0 : ℝ)) (b := t) hψint hψmeas hψat
  have hExp : HasDerivAt (fun x => Real.exp (φ x))
      (Real.exp (φ t) * a t) t := hφder.exp
  have hSum : HasDerivAt (fun x => E0 + ∫ s in (0 : ℝ)..x, ψ s) (ψ t) t := by
    have h0 : HasDerivAt (fun x => E0 + ∫ s in (0 : ℝ)..x, ψ s) (0 + ψ t) t := by
      refine ((hasDerivAt_const t E0).add hGder).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall (fun x => by simp)
    simpa using h0
  have hEder0 : HasDerivAt
      ((fun x => Real.exp (φ x)) * (fun x => E0 + ∫ s in (0 : ℝ)..x, ψ s))
      (Real.exp (φ t) * a t * (E0 + ∫ s in (0 : ℝ)..t, ψ s) +
        Real.exp (φ t) * ψ t) t := hExp.mul hSum
  have hEder : HasDerivAt (secondVariationE g s0)
      (a t * secondVariationE g s0 t + c t) t := by
    have h := hEder0
    change HasDerivAt
      (fun x => Real.exp (φ x) * (E0 + ∫ s in (0 : ℝ)..x, ψ s))
      (Real.exp (φ t) * a t * (E0 + ∫ s in (0 : ℝ)..t, ψ s) +
        Real.exp (φ t) * ψ t) t at h
    refine h.congr_deriv ?_
    have hexp : Real.exp (φ t) * Real.exp (-(φ t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hψt : ψ t = Real.exp (-(φ t)) * c t := rfl
    rw [hψt]
    change Real.exp (φ t) * a t * (E0 + ∫ s in (0 : ℝ)..t, ψ s) +
        Real.exp (φ t) * (Real.exp (-(φ t)) * c t) =
      a t * (Real.exp (φ t) * (E0 + ∫ s in (0 : ℝ)..t, ψ s)) + c t
    calc
      Real.exp (φ t) * a t * (E0 + ∫ s in (0 : ℝ)..t, ψ s) +
          Real.exp (φ t) * (Real.exp (-(φ t)) * c t)
          = a t * (Real.exp (φ t) * (E0 + ∫ s in (0 : ℝ)..t, ψ s)) +
              (Real.exp (φ t) * Real.exp (-(φ t))) * c t := by ring
      _ = a t * (Real.exp (φ t) * (E0 + ∫ s in (0 : ℝ)..t, ψ s)) + c t := by
        rw [hexp]; ring
  have hfinal : HasDerivAt (secondVariationE g s0)
      (secondVariationDot (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
        (exitParamB g s0 t / exitParamEta g s0 t) (secondVariationE g s0 t)) t := by
    rw [secondVariationDot_eq_coeff]
    simpa [a, c] using hEder
  exact hfinal

/-- 积分因子解 `secondVariationE` 在真实出口数据上满足 `SecondVariationData`。
注意此处 `E` 尚未被识别为 `∂ₛβ/η`。 -/
lemma secondVariationData_secondVariationE {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    SecondVariationData s0 (exitTime g s0) g
      (exitR g s0) (exitJ g s0) (exitParamEta g s0) (exitParamB g s0)
      (secondVariationE g s0) := by
  have hS : SensitivityData s0 (exitTime g s0) g (exitR g s0) (exitJ g s0)
      (exitParamEta g s0) (exitParamB g s0) := sensitivityData_at_exit hs0 hg
  refine
    { toSensitivityData := hS
      hE_cont := continuousOn_secondVariationE hs0 hg
      hE0 := secondVariationE_zero
      hE_ode := ?_ }
  intro τ hτ
  exact (secondVariationE_hasDerivAt hs0 hg hτ.1 hτ.2).hasDerivWithinAt

/-- 真实出口数据上，`SecondVariationData` 是可满足的：取二阶变分线性方程的
积分因子解。 -/
theorem exists_secondVariationData_at_exit {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ∃ E : ℝ → ℝ, SecondVariationData s0 (exitTime g s0) g
      (exitR g s0) (exitJ g s0) (exitParamEta g s0) (exitParamB g s0) E :=
  ⟨secondVariationE g s0, secondVariationData_secondVariationE hs0 hg⟩

/-- 在真实出口数据上，`ExitGammaData` 的构造只差显式的 `exitBeta` 可微性
`ExitBetaDerivative`；其余字段均由已有定理与上面的构造实例化。 -/
theorem exitGammaData_of_exitBetaDerivative {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hbeta : ExitBetaDerivative g s0 (secondVariationE g s0)) :
    ExitGammaData g s0 (exitTime g s0) (exitR g s0) (exitJ g s0)
      (exitParamEta g s0) (exitParamB g s0) (secondVariationE g s0) :=
  exitGammaData_of_realSecondVariation hs0 hg
    (secondVariationData_secondVariationE hs0 hg) hbeta

/-! ### 二阶变分解的先验界与 `|E(T)|<3` 的归约 -/

lemma secondVariationPhi_abs_le {g : ℝ → ℝ} {s0 T A : ℝ}
    (hA0 : 0 ≤ A)
    (hA : ∀ t ∈ Icc 0 T, |secondVariationCoeffA g s0 t| ≤ A) :
    ∀ s ∈ Icc 0 T, |secondVariationPhi g s0 s| ≤ A * T := by
  intro s hs
  have hbound : ‖∫ x in (0 : ℝ)..s, secondVariationCoeffA g s0 x‖ ≤
      A * |s - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hxIoc : x ∈ Ioc (0 : ℝ) s := by
      rwa [uIoc_of_le hs.1] at hx
    have hxIcc : x ∈ Icc 0 T := ⟨le_of_lt hxIoc.1, le_trans hxIoc.2 hs.2⟩
    simpa [Real.norm_eq_abs] using hA x hxIcc
  have hsub : A * |s - 0| ≤ A * T := by
    have hsabs : |s - 0| ≤ T := by
      rw [sub_zero, abs_of_nonneg hs.1]
      exact hs.2
    exact mul_le_mul_of_nonneg_left hsabs hA0
  have h := le_trans hbound hsub
  simpa [secondVariationPhi, Real.norm_eq_abs] using h

/-- 若 `|a|≤A`、`|c|≤C` 且 `|j''(s0)|≤E0`，则
`|E(T)| ≤ exp(A T)(E0 + exp(A T) C T)`。 -/
lemma secondVariationE_abs_le {g : ℝ → ℝ} {s0 T A C E0 : ℝ}
    (hT : T ∈ Icc 0 (exitTime g s0)) (hA0 : 0 ≤ A)
    (hA : ∀ t ∈ Icc 0 T, |secondVariationCoeffA g s0 t| ≤ A)
    (hC : ∀ t ∈ Icc 0 T, |secondVariationCoeffC g s0 t| ≤ C)
    (hE0 : |jUpSecondDeriv s0| ≤ E0) :
    |secondVariationE g s0 T| ≤
      Real.exp (A * T) * (E0 + Real.exp (A * T) * C * T) := by
  let φ : ℝ → ℝ := secondVariationPhi g s0
  let M : ℝ := Real.exp (A * T)
  have hMpos : 0 < M := Real.exp_pos _
  have hφabs : ∀ s ∈ Icc 0 T, |φ s| ≤ A * T :=
    secondVariationPhi_abs_le hA0 hA
  have hExpAbs : |Real.exp (φ T)| ≤ M := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self (φ T)) (hφabs T ⟨hT.1, le_rfl⟩))
  have hIntAbs : |∫ s in (0 : ℝ)..T,
      Real.exp (-(φ s)) * secondVariationCoeffC g s0 s| ≤ M * C * T := by
    have hbound : ‖∫ s in (0 : ℝ)..T,
        Real.exp (-(φ s)) * secondVariationCoeffC g s0 s‖ ≤
        (M * C) * |T - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      have hsIoc : s ∈ Ioc (0 : ℝ) T := by
        rwa [uIoc_of_le hT.1] at hs
      have hsIcc : s ∈ Icc 0 T := ⟨le_of_lt hsIoc.1, hsIoc.2⟩
      have hφs := hφabs s hsIcc
      have hneg : -(φ s) ≤ A * T := by
        have h := abs_le.mp hφs
        linarith
      have hexp_le : Real.exp (-(φ s)) ≤ M := Real.exp_le_exp.mpr hneg
      have hc := hC s hsIcc
      have hprod : |Real.exp (-(φ s)) * secondVariationCoeffC g s0 s| ≤ M * C := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hexp_le hc (abs_nonneg _) hMpos.le
      simpa [Real.norm_eq_abs] using hprod
    have hTabs : |T - 0| = T := by rw [sub_zero, abs_of_nonneg hT.1]
    rw [hTabs] at hbound
    simpa [Real.norm_eq_abs] using hbound
  have hSumAbs : |jUpSecondDeriv s0 +
      ∫ s in (0 : ℝ)..T,
        Real.exp (-(φ s)) * secondVariationCoeffC g s0 s| ≤ E0 + M * C * T := by
    calc
      |jUpSecondDeriv s0 +
          ∫ s in (0 : ℝ)..T,
            Real.exp (-(φ s)) * secondVariationCoeffC g s0 s|
          ≤ |jUpSecondDeriv s0| +
              |∫ s in (0 : ℝ)..T,
                Real.exp (-(φ s)) * secondVariationCoeffC g s0 s| := abs_add_le _ _
      _ ≤ E0 + M * C * T := add_le_add hE0 hIntAbs
  have hmain : |secondVariationE g s0 T| ≤
      |Real.exp (φ T)| * |jUpSecondDeriv s0 +
        ∫ s in (0 : ℝ)..T,
          Real.exp (-(φ s)) * secondVariationCoeffC g s0 s| := by
    have hEq : secondVariationE g s0 T =
        Real.exp (φ T) * (jUpSecondDeriv s0 +
          ∫ s in (0 : ℝ)..T,
            Real.exp (-(φ s)) * secondVariationCoeffC g s0 s) := rfl
    rw [hEq, abs_mul]
  calc
    |secondVariationE g s0 T|
        ≤ |Real.exp (φ T)| * |jUpSecondDeriv s0 +
            ∫ s in (0 : ℝ)..T,
              Real.exp (-(φ s)) * secondVariationCoeffC g s0 s| := hmain
    _ ≤ M * (E0 + M * C * T) :=
      mul_le_mul hExpAbs hSumAbs (abs_nonneg _) hMpos.le
    _ = Real.exp (A * T) * (E0 + Real.exp (A * T) * C * T) := by
      simp [M]

/-- 短时 `|E(T)|<3` 的显式归约：只需系数界 `A,C`、初值界 `E0` 与
纯数值不等式 `exp(A T)(E0+exp(A T)C T)<3`。 -/
theorem secondVariationE_abs_lt_three {g : ℝ → ℝ} {s0 T A C E0 : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ exitTime g s0)
    (hA0 : 0 ≤ A)
    (hA : ∀ t ∈ Icc 0 T, |secondVariationCoeffA g s0 t| ≤ A)
    (hC : ∀ t ∈ Icc 0 T, |secondVariationCoeffC g s0 t| ≤ C)
    (hE0 : |jUpSecondDeriv s0| ≤ E0)
    (hsmall : Real.exp (A * T) * (E0 + Real.exp (A * T) * C * T) < 3) :
    |secondVariationE g s0 T| < 3 := by
  have hle := secondVariationE_abs_le ⟨hT0, hT⟩ hA0 hA hC hE0
  exact lt_of_le_of_lt hle hsmall

/-! ### 扩展系统上的二阶变分通用接口 -/

/-- 扩展系统 `(r,J,η,B)` 的向量场：
`(r,J)` 按原空气动力学 ODE 演化，`(η,B)` 按其沿轨道的线性化演化。 -/
noncomputable def extendedVec (g : ℝ → ℝ) (t : ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let w := odeVec g t (z.1, z.2.1)
  let v := flowJac z.1 z.2.1 (Hfun g t) (z.2.2.1, z.2.2.2)
  (w.1, w.2, v.1, v.2)

/-- **通用接口**：若一簇四维状态
`X(s,t)=(r(s,t),J(s,t),η(s,t),B(s,t))` 满足扩展系统（其中 `(η,B)` 是
`(r,J)` 对参数 `s` 的一阶变分），且扩展向量场在凸集上满足一阶变分定理的
有界性/Lipschitz 条件，则 `X` 对 `s` 的导数存在，即二阶变分
`Z=(η,B,η_s,B_s)` 存在并满足其变分方程。

对真实流，取 `X(s,t)=(r_s(t),J_s(t),paramEta g s t,paramB g s t)`；需要
另外验证的只是扩展系统的初值、ODE 与盒估计（以及 `jUp` 二阶可微给出的
`hφ`）。本接口不把这些未验证的分析事实冒充为已证。 -/
theorem exists_secondVariation_derivative {g : ℝ → ℝ} {s0 T δ : ℝ}
    {X : ℝ → ℝ → ℝ × ℝ × ℝ × ℝ}
    {K : Set (ℝ × ℝ × ℝ × ℝ)} (M : ℝ≥0) (L : ℝ)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hT : 0 ≤ T) (hK : Convex ℝ K)
    (hx0 : ∀ s ∈ Ioo (s0 - δ) (s0 + δ),
      X s 0 = (s, jUp s, (1 : ℝ), deriv jUp s))
    (hxsol : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (X s) (extendedVec g t (X s t)) (Icc 0 T) t)
    (hxK : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ t ∈ Icc 0 T, X s t ∈ K)
    (hφ : HasDerivAt (fun s => (s, jUp s, (1 : ℝ), deriv jUp s))
      (1, deriv jUp s0, (0 : ℝ), jUpSecondDeriv s0) s0)
    (hdiff : ∀ t ∈ Icc 0 T, ∀ z ∈ K, DifferentiableAt ℝ (extendedVec g t) z)
    (hAbound : ∀ t ∈ Icc 0 T, ∀ z ∈ K,
      ‖fderiv ℝ (extendedVec g t) z‖ ≤ (M : ℝ))
    (hAlip : ∀ t ∈ Icc 0 T, ∀ z ∈ K, ∀ w ∈ K,
      ‖fderiv ℝ (extendedVec g t) z - fderiv ℝ (extendedVec g t) w‖ ≤
        L * ‖z - w‖) :
    ∃ Z : ℝ → ℝ × ℝ × ℝ × ℝ,
      Z 0 = (1, deriv jUp s0, (0 : ℝ), jUpSecondDeriv s0) ∧
      ContinuousOn Z (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt (fun s => X s t) (Z t) s0) ∧
      (∀ t ∈ Ioo 0 T,
        HasDerivAt Z (fderiv ℝ (extendedVec g t) (X s0 t) (Z t)) t) ∧
      (∀ ε > 0, ∃ r > 0, ∀ h : ℝ, h ≠ 0 → |h| < r →
        s0 + h ∈ Ioo (s0 - δ) (s0 + δ) ∧
        ∀ t ∈ Icc 0 T,
          ‖h⁻¹ • (X (s0 + h) t - X s0 t) - Z t‖ < ε) := by
  exact exists_uniform_variational_derivative
    (f := extendedVec g) (x := X)
    (φ := fun s => (s, jUp s, (1 : ℝ), deriv jUp s))
    (v0 := (1, deriv jUp s0, (0 : ℝ), jUpSecondDeriv s0))
    (s0 := s0) (T := T) (δ := δ) (K := K) M L hL hδ hT hK
    hx0 hxsol hxK hφ hdiff hAbound hAlip

end TransonicReaction
