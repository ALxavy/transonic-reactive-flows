import TransonicVerification.Theorems.MainTheorem
import TransonicVerification.Theorems.GammaEstimates
import TransonicVerification.Model.ExitBetaDeriv
import TransonicVerification.Model.ShortTimeSecondVariation

set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# 第 3 章真实实例化：`gChain` 的热预算与出口阈值/PressureCurve 组装

本文件把 `MainTheorem.lean` 中完全抽象的 `ActualExtremumInstantiation n`
向真实流推进，所有尚未由现有 ODE 层证明的输入都显式列在
`ExitGammaFamily n` 中。

已完成（不依赖任何额外假设）：
* `gChain_heatBudget`：`gChain n` 满足 `HeatBudget`，即连续、非负且
  `∫₀ᵗ gChain ≤ 2/5`；
* `exitTime_one_ge`：`exitTime g 1 ≥ 25/87`；
* `outletPressure_one_gt`：实际出口压力 `P(1) > 2.34`；
* 实际阈值函数 `actualGamma`、实际压力 `actualPressure`（积分的 `P'` 形式）
  及其 `ExtremumData` / `PressureCurve` 字段的组装；
* 给定 `ExitGammaFamily n` 得到 `ActualExtremumInstantiation n`。

显式剩余假设集中在 `ExitGammaFamily n`：
* 实际出口阈值 `t ↦ exitGamma (gChain n) (shockFromTime (gChain n) t)`
  在 `[0, exitTime (gChain n) 1]` 上连续（含端点）。

真实 `ExitGammaData` 已由 `actual_exitGammaData` 无条件给出；阈值的短时值界和
全局下界由 `Theorems/GammaEstimates` 与连续性字段推出；短时 `|E(T)|<3`
已由 `Model/ShortTimeSecondVariation` 无条件证明。
-/

noncomputable section

open Real Set Filter MeasureTheory
open scoped Interval Topology BigOperators Classical

namespace TransonicReaction

/-! ## `gChain` 的全局热预算 -/

/-- 单个累计放热项不超过其总放热量。 -/
lemma cumulativeTerm_le_total (n i : ℕ) (hn : 0 < n) (hi : i < n) {t : ℝ}
    (ht : 0 ≤ t) :
    cumulativeTerm n i t ≤ (delta n + 80) * twoStepTime n i := by
  unfold cumulativeTerm
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have hy0 : 0 ≤ t / twoStepTime n i := div_nonneg ht hti.le
  have hexp : Real.exp (-t / twoStepTime n i) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hneg : -t / twoStepTime n i = -(t / twoStepTime n i) := by ring
    rw [hneg]
    linarith
  have hS : Sfun (t / twoStepTime n i) ≤ 1 := Sfun_le_one hy0
  have h1 : (delta n * twoStepTime n i) *
      (1 - Real.exp (-t / twoStepTime n i)) ≤
      (delta n * twoStepTime n i) * 1 := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (delta_pos hn).le hti.le)
    have hpos : 0 < Real.exp (-t / twoStepTime n i) := Real.exp_pos _
    linarith
  have h2 : (80 * twoStepTime n i) * Sfun (t / twoStepTime n i) ≤
      (80 * twoStepTime n i) * 1 :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  nlinarith [h1, h2]

/-- `∑ᵢ cumulativeTerm n i t ≤ 2/5`。 -/
lemma cumulativeHeat_le_two_fifths (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    cumulativeHeat n t ≤ 2 / 5 := by
  have hsum : cumulativeHeat n t ≤
      ∑ i ∈ Finset.range n, (delta n + 80) * twoStepTime n i := by
    unfold cumulativeHeat
    apply Finset.sum_le_sum
    intro i hi
    exact cumulativeTerm_le_total n i hn (Finset.mem_range.mp hi) ht
  have hfac : ∑ i ∈ Finset.range n, (delta n + 80) * twoStepTime n i =
      (delta n + 80) * ∑ i ∈ Finset.range n, twoStepTime n i := by
    rw [Finset.mul_sum]
  rw [hfac, sum_twoStepTime hn] at hsum
  have h80 : 0 < 80 + delta n := by linarith [delta_pos hn]
  have heq : (delta n + 80) * ((2 / 5) / (80 + delta n)) = 2 / 5 := by
    field_simp [h80.ne']
    ring
  linarith

/-- **`gChain n` 满足 `HeatBudget`**：连续、非负且累计放热不超过 `2/5`。 -/
theorem gChain_heatBudget (n : ℕ) (hn : 0 < n) : HeatBudget (gChain n) := by
  refine ⟨(gChain_continuous n hn).continuousOn, ?_, ?_⟩
  · intro τ hτ
    exact gChain_nonneg n hn hτ
  · intro τ hτ
    rw [integral_gChain_eq_cumulativeHeat n hn hτ]
    exact cumulativeHeat_le_two_fifths n hn hτ

/-! ## 出口时刻的下界 -/

/-- 任意满足热预算的出口轨迹，其径向速度不超过 `87/100`。 -/
lemma exit_r_deriv_le_of_heatBudget {g : ℝ → ℝ} (hg : HeatBudget g)
    {x : ℝ} (hx : x ∈ Ioo 0 (exitTime g 1)) :
    deriv (fun τ => (exitState g 1 τ).1) x ≤ 87 / 100 := by
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
  have hpost := exitSolution_postshock h1 hg
  have hxIcc : x ∈ Icc 0 (exitTime g 1) := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hxb := postshock_bounds hpost x hxIcc
  have hd := hpost.hr_ode x ⟨le_of_lt hx.1, hx.2⟩
  have hdx : HasDerivAt (fun τ => (exitState g 1 τ).1)
      (uSmall (exitState g 1 x).2 (Hfun g x)) x :=
    hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  rw [hdx.deriv]
  exact le_of_lt hxb.2.2.2.2.1

lemma exit_r_deriv_le {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : x ∈ Ioo 0 (exitTime (gChain n) 1)) :
    deriv (fun τ => (exitState (gChain n) 1 τ).1) x ≤ 87 / 100 :=
  exit_r_deriv_le_of_heatBudget (gChain_heatBudget n hn) hx

/-- 任意满足热预算的流，入口 `s=1` 的出口时刻至少为 `25/87`。 -/
theorem exitTime_one_ge_of_heatBudget {g : ℝ → ℝ} (hg : HeatBudget g) :
    (25 / 87 : ℝ) ≤ exitTime g 1 := by
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
  have hpost := exitSolution_postshock (g := g) h1 hg
  have hT0 : 0 ≤ exitTime g 1 := hpost.hT
  have hrcont : ContinuousOn (fun τ => (exitState g 1 τ).1)
      (Icc 0 (exitTime g 1)) := hpost.hr_cont
  have hdiff : DifferentiableOn ℝ (fun τ => (exitState g 1 τ).1)
      (interior (Icc 0 (exitTime g 1))) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hpost.hr_ode x ⟨le_of_lt hx.1, hx.2⟩).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2) |>.differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Icc 0 (exitTime g 1)),
      deriv (fun τ => (exitState g 1 τ).1) x ≤ 87 / 100 := by
    intro x hx
    rw [interior_Icc] at hx
    exact exit_r_deriv_le_of_heatBudget hg hx
  have hmvt := (convex_Icc (0 : ℝ) (exitTime g 1)).image_sub_le_mul_sub_of_deriv_le
    hrcont hdiff hderiv 0 ⟨le_rfl, hT0⟩ (exitTime g 1) ⟨hT0, le_rfl⟩ hT0
  have hrt : (exitState g 1 (exitTime g 1)).1 = R :=
    exitState_r_exit h1 hg
  have hr0 : (exitState g 1 0).1 = 1 := by rw [hpost.hr0]
  rw [hrt, hr0] at hmvt
  have hR : R = 5 / 4 := rfl
  rw [hR] at hmvt
  norm_num at hmvt
  linarith

/-- 构造网络的入口出口时刻下界。 -/
theorem exitTime_one_ge (n : ℕ) (hn : 0 < n) :
    (25 / 87 : ℝ) ≤ exitTime (gChain n) 1 :=
  exitTime_one_ge_of_heatBudget (gChain_heatBudget n hn)

/-- `4 t_{n-1} < exitTime (gChain n) 1`。 -/
lemma four_mul_twoStepTime_lt_exitTime_one (n : ℕ) (hn : 0 < n) :
    4 * twoStepTime n (n - 1) < exitTime (gChain n) 1 := by
  have hlast : n - 1 < n := by omega
  have ht : twoStepTime n (n - 1) < 1 / 200 := twoStepTime_lt_one_twohundred hn hlast
  have hge := exitTime_one_ge n hn
  linarith

/-! ## 入口 `s=1` 处的实际出口压力下界 -/

/-- 任意满足热预算的流，入口激波对应的出口 `J` 至少增长到 `263/100`。 -/
lemma outletJ_one_ge_of_heatBudget {g : ℝ → ℝ} (hg : HeatBudget g) :
    (263 / 100 : ℝ) ≤ outletJ g 1 := by
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
  have hpost := exitSolution_postshock (g := g) h1 hg
  have hT0 : 0 ≤ exitTime g 1 := hpost.hT
  have hJcont : ContinuousOn (fun τ => (exitState g 1 τ).2)
      (Icc 0 (exitTime g 1)) := hpost.hJ_cont
  have hdiff : DifferentiableOn ℝ (fun τ => (exitState g 1 τ).2)
      (interior (Icc 0 (exitTime g 1))) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hpost.hJ_ode x ⟨le_of_lt hx.1, hx.2⟩).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2) |>.differentiableAt.differentiableWithinAt
  have hderivge : ∀ x ∈ interior (Icc 0 (exitTime g 1)),
      (97 / 100 : ℝ) ≤ deriv (fun τ => (exitState g 1 τ).2) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxIcc : x ∈ Icc 0 (exitTime g 1) :=
      ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hxb := postshock_bounds hpost x hxIcc
    have hd := hpost.hJ_ode x ⟨le_of_lt hx.1, hx.2⟩
    have hdx : HasDerivAt (fun τ => (exitState g 1 τ).2)
        (2 * uSmall (exitState g 1 x).2 (Hfun g x) *
          ((exitState g 1 x).2 - uSmall (exitState g 1 x).2 (Hfun g x)) /
          (exitState g 1 x).1) x :=
      hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    rw [hdx.deriv]
    set u : ℝ := uSmall (exitState g 1 x).2 (Hfun g x)
    set W : ℝ := (exitState g 1 x).2 - u
    set r : ℝ := (exitState g 1 x).1
    have hu : (41 / 100 : ℝ) ≤ u := le_of_lt hxb.2.2.2.1
    have hW : (1489 / 1000 : ℝ) ≤ W := le_of_lt hxb.2.2.2.2.2
    have hrn : 1 ≤ r := by
      have hinv := postshock_invariant hpost x hxIcc
      exact hinv.2
    have hrpos : 0 < r := by linarith
    have hrle : r ≤ 5 / 4 := by
      have := hpost.hr_upper x hxIcc
      simpa [R] using this
    have hnum : (41 / 100 : ℝ) * (1489 / 1000) ≤ u * W :=
      mul_le_mul hu hW (by norm_num) (by linarith)
    have hprod_nonneg : (0 : ℝ) ≤ u * W := by
      have : 0 ≤ u := by linarith
      have : 0 ≤ W := by linarith
      positivity
    have hratio : (41 / 100 : ℝ) * (1489 / 1000) / (5 / 4) ≤ u * W / r := by
      rw [div_le_div_iff₀ (by norm_num) hrpos]
      nlinarith [hnum, hrle, hprod_nonneg]
    have hcoef : (97 / 100 : ℝ) ≤
        2 * ((41 / 100) * (1489 / 1000) / (5 / 4)) := by norm_num
    have hfin : (97 / 100 : ℝ) ≤ 2 * (u * W / r) := by nlinarith
    calc (97 / 100 : ℝ) ≤ 2 * (u * W / r) := hfin
      _ = 2 * u * W / r := by ring
  have hmvt := (convex_Icc (0 : ℝ) (exitTime g 1)).mul_sub_le_image_sub_of_le_deriv
    hJcont hdiff hderivge 0 ⟨le_rfl, hT0⟩ (exitTime g 1)
    ⟨hT0, le_rfl⟩ hT0
  have hJ0 : (exitState g 1 0).2 = jOne := by
    rw [hpost.hJ0, jUp_one]
  rw [hJ0] at hmvt
  have hJT : (exitState g 1 (exitTime g 1)).2 = outletJ g 1 := rfl
  rw [hJT] at hmvt
  have hTge := exitTime_one_ge_of_heatBudget hg
  have hc : (97 / 100 : ℝ) * (25 / 87) ≤ (97 / 100) * exitTime g 1 :=
    mul_le_mul_of_nonneg_left hTge (by norm_num)
  have hjOne : (33 / 14 : ℝ) = jOne := rfl
  nlinarith [hmvt, hc, hjOne]

/-- 构造网络在入口激波处的出口 `J` 下界。 -/
lemma outletJ_one_ge (n : ℕ) (hn : 0 < n) :
    (263 / 100 : ℝ) ≤ outletJ (gChain n) 1 :=
  outletJ_one_ge_of_heatBudget (gChain_heatBudget n hn)

/-- `J - u = (5/12) J + (7/12) dDisc(J,H)`（由 `A=6/7`）。 -/
lemma outletW_eq (g : ℝ → ℝ) (s : ℝ) :
    outletW g s = (5 / 12 : ℝ) * outletJ g s +
      (7 / 12 : ℝ) * dDisc (outletJ g s) (outletH g s) := by
  unfold outletW outletU uSmall
  have hA : A = 6 / 7 := rfl
  rw [hA]
  field_simp
  ring

/-- 任意满足热预算的流，在入口激波对应出口处的判别式下界。 -/
lemma dDisc_outlet_one_ge_of_heatBudget {g : ℝ → ℝ} (hg : HeatBudget g) :
    (145 / 100 : ℝ) ≤ dDisc (outletJ g 1) (outletH g 1) := by
  have hJ := outletJ_one_ge_of_heatBudget hg
  have hH : outletH g 1 ≤ 49 / 10 := by
    have h := Hfun_bounds hg (exitTime_nonneg_of_mem (s := (1 : ℝ))
      (by constructor <;> norm_num [R]) hg)
    simpa [outletH, outletTime] using h.2
  have hrad : (145 / 100 : ℝ) ^ 2 ≤
      (outletJ g 1) ^ 2 - 4 * A * b * outletH g 1 := by
    have hAb : 4 * A * b = 48 / 49 := by norm_num [A, b]
    rw [hAb]
    have hJsq : (263 / 100 : ℝ) ^ 2 ≤ (outletJ g 1) ^ 2 := by
      nlinarith [hJ]
    have hHbound : (48 / 49 : ℝ) * outletH g 1 ≤ 48 / 10 := by
      have := mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 48 / 49)
      norm_num at this ⊢
      linarith
    norm_num
    nlinarith [hJsq, hHbound]
  unfold dDisc
  exact le_sqrt_of_sq_le hrad

/-- 构造网络的出口判别式下界。 -/
lemma dDisc_outlet_one_ge (n : ℕ) (hn : 0 < n) :
    (145 / 100 : ℝ) ≤ dDisc (outletJ (gChain n) 1) (outletH (gChain n) 1) :=
  dDisc_outlet_one_ge_of_heatBudget (gChain_heatBudget n hn)

/-- 任意满足热预算的流，入口激波对应的出口 `W` 大于 `1.94`。 -/
lemma outletW_one_gt_of_heatBudget {g : ℝ → ℝ} (hg : HeatBudget g) :
    (194 / 100 : ℝ) < outletW g 1 := by
  have hJ := outletJ_one_ge_of_heatBudget hg
  have hd := dDisc_outlet_one_ge_of_heatBudget hg
  rw [outletW_eq]
  nlinarith [hJ, hd]

/-- 构造网络在入口激波处的出口 `W` 下界。 -/
lemma outletW_one_gt (n : ℕ) (hn : 0 < n) :
    (194 / 100 : ℝ) < outletW (gChain n) 1 :=
  outletW_one_gt_of_heatBudget (gChain_heatBudget n hn)

/-- 任意满足热预算的流，入口 `s=1` 处实际出口压力大于 `2.34`。 -/
lemma outletPressure_one_gt_of_heatBudget {g : ℝ → ℝ} (hg : HeatBudget g) :
    (234 / 100 : ℝ) < outletPressure g 1 := by
  have hW := outletW_one_gt_of_heatBudget hg
  have hcoef : outletPressure g 1 = (32 / 25 : ℝ) * outletW g 1 := by
    unfold outletPressure
    norm_num [m, R]
  rw [hcoef]
  nlinarith [hW]

/-- 构造网络在入口激波处的出口压力下界。 -/
lemma outletPressure_one_gt (n : ℕ) (hn : 0 < n) :
    (234 / 100 : ℝ) < outletPressure (gChain n) 1 :=
  outletPressure_one_gt_of_heatBudget (gChain_heatBudget n hn)

/-! ## 实际阈值函数与压力函数 -/

/-- 沿出口时刻参数化的实际阈值 `t ↦ exitGamma (shockFromTime t)`。 -/
noncomputable def actualGammaFun (n : ℕ) (t : ℝ) : ℝ :=
  exitGamma (gChain n) (shockFromTime (gChain n) t)

/-- 把时间夹到 `[0, exitTime (gChain n) 1]`。 -/
noncomputable def exitClamp (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min t (exitTime (gChain n) 1))

lemma exitTime_one_nonneg (n : ℕ) (hn : 0 < n) :
    0 ≤ exitTime (gChain n) 1 := by
  have h := exitTime_one_ge n hn
  norm_num at h ⊢
  linarith

lemma exitClamp_mem (n : ℕ) (hn : 0 < n) (t : ℝ) :
    exitClamp n t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1) := by
  unfold exitClamp
  constructor
  · exact le_max_left _ _
  · exact max_le (exitTime_one_nonneg n hn) (min_le_right _ _)

lemma exitClamp_eq_of_mem {n : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1)) :
    exitClamp n t = t := by
  unfold exitClamp
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- 全局实际阈值（在 `[0, exitTime 1]` 上为真实出口阈值，区间外常值延拓）。 -/
noncomputable def actualGamma (n : ℕ) (t : ℝ) : ℝ :=
  actualGammaFun n (exitClamp n t)

/-- 实际压力系数 `a(t)=m b/(R² dDisc(J_e,H_e))`。 -/
noncomputable def actualA (n : ℕ) (t : ℝ) : ℝ :=
  m * b / (R ^ 2 * dDisc (outletJ (gChain n) (shockFromTime (gChain n) t))
    (outletH (gChain n) (shockFromTime (gChain n) t)))

lemma outletJ_at_R {g : ℝ → ℝ} (hg : HeatBudget g) :
    outletJ g R = jUp R := by
  have hsR : R ∈ Icc (1 : ℝ) R := ⟨by norm_num [R], le_rfl⟩
  have hT0 : exitTime g R = 0 := (exitTime_eq_zero_iff hsR hg).mpr rfl
  have hspec := exitTime_exitState_spec hsR hg
  simp only [outletJ, outletState, outletTime, hT0]
  rw [hspec.initial]

lemma outletH_at_R {g : ℝ → ℝ} (hg : HeatBudget g) :
    outletH g R = 9 / 2 := by
  unfold outletH outletTime
  rw [exitTime_at_R hg]
  exact Hfun_zero g

lemma dDisc_jUp_R : dDisc (jUp R) (9 / 2) = 3 * Real.sqrt 5 / 5 := by
  unfold dDisc
  have hrad : (jUp R) ^ 2 - 4 * A * b * (9 / 2) =
      (3 * Real.sqrt 5 / 5) ^ 2 := by
    rw [jUp_at_R]
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    unfold A b
    field_simp
    nlinarith
  rw [hrad]
  exact Real.sqrt_sq (by positivity)

lemma actualA_zero (n : ℕ) (hn : 0 < n) :
    actualA n 0 = m * b / (R ^ 2 * dDisc (jUp R) (9 / 2)) := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  unfold actualA
  rw [shockFromTime_zero hg, outletJ_at_R hg, outletH_at_R hg]

lemma actualA_zero_bounds (n : ℕ) (hn : 0 < n) :
    (237 / 1000 : ℝ) < actualA n 0 ∧ actualA n 0 < 316 / 1000 := by
  rw [actualA_zero n hn, dDisc_jUp_R]
  have h5 := sqrt5_bounds
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hval : m * b / (R ^ 2 * (3 * Real.sqrt 5 / 5)) =
      64 / (105 * Real.sqrt 5) := by
    unfold m b R
    field_simp
    ring
  rw [hval]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [h5.2, hpos]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [h5.1, hpos]

/-- 实际 `a(t)` 在 `[0, 1/50]` 上满足引理 3.2 的短时界。 -/
lemma actualA_short_bounds (n : ℕ) (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 50)) :
    (237 / 1000 : ℝ) < actualA n t ∧ actualA n t < 316 / 1000 := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0]
    exact actualA_zero_bounds n hn
  · have hTge := exitTime_one_ge n hn
    have htT : t < exitTime (gChain n) 1 := by norm_num at hTge ⊢; linarith [ht.2]
    have htIoo : t ∈ Ioo 0 (exitTime (gChain n) 1) := ⟨hpos, htT⟩
    set s0 : ℝ := shockFromTime (gChain n) t with hs0def
    have hs0 : s0 ∈ Ioo (1 : ℝ) R := shockFromTime_mem_Ioo hg htIoo
    have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
    have htime : exitTime (gChain n) s0 = t :=
      exitTime_shockFromTime hg ⟨le_of_lt hpos, le_of_lt htT⟩
    have hS : SensitivityData s0 (exitTime (gChain n) s0) (gChain n)
        (exitR (gChain n) s0) (exitJ (gChain n) s0)
        (exitParamEta (gChain n) s0) (exitParamB (gChain n) s0) :=
      sensitivityData_at_exit hs0 hg
    have hb := shortTime_a_bounds hS (T := exitTime (gChain n) s0)
      (by rw [htime]; exact ht.2) (exitState_r_exit hs0Icc hg)
    have hval : m * b / (R ^ 2 * dDisc (exitJ (gChain n) s0 (exitTime (gChain n) s0))
        (Hfun (gChain n) (exitTime (gChain n) s0))) = actualA n t := by
      unfold actualA
      rw [← htime, shockFromTime_exitTime hg hs0Icc]
      simp [exitJ, outletJ, outletH, outletState, outletTime]
    constructor
    · rw [← hval]; exact hb.1
    · rw [← hval]; exact hb.2

/-! ## 显式的真实出口阈值数据族 -/

/-- 尚未由现有 ODE 层提供的真实流输入，集中在此结构。

`ExitGammaData` 已由 `actual_exitGammaData` 无条件给出，短时 `|E(T)|<3`
已由 `shortTime_secondVariationE_abs_lt_three` 证明；因此本结构只剩
`gamma_cont` 一项（实际出口阈值曲线沿出口时刻连续，含两个端点）。 -/
structure ExitGammaFamily (n : ℕ) where
  gamma_cont : ContinuousOn (actualGammaFun n) (Icc 0 (exitTime (gChain n) 1))

lemma one_fifty_le_exitTime_one (n : ℕ) (hn : 0 < n) :
    (1 / 50 : ℝ) ≤ exitTime (gChain n) 1 := by
  have h := exitTime_one_ge n hn
  norm_num at h ⊢
  linarith

lemma one_fifty_lt_exitTime_one (n : ℕ) (hn : 0 < n) :
    (1 / 50 : ℝ) < exitTime (gChain n) 1 := by
  have h := exitTime_one_ge n hn
  norm_num at h ⊢
  linarith

lemma actualGammaFun_gt_interior {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht0 : 0 < t) (ht : t < exitTime (gChain n) 1) :
    (15 / 2 + 1 / 1000 : ℝ) < actualGammaFun n t := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  let s0 : ℝ := shockFromTime (gChain n) t
  have hmem : t ∈ Icc 0 (exitTime (gChain n) 1) :=
    ⟨le_of_lt ht0, le_of_lt ht⟩
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := shockFromTime_mem hg hmem
  have hexit : exitTime (gChain n) s0 = t := exitTime_shockFromTime hg hmem
  have hs1 : 1 < s0 := by
    rcases lt_or_eq_of_le hs0Icc.1 with h | h
    · exact h
    · exfalso
      have hT1 : exitTime (gChain n) 1 = t := by
        rw [h]
        exact hexit
      linarith [ht, hT1]
  have hsR : s0 < R := by
    rcases lt_or_eq_of_le hs0Icc.2 with h | h
    · exact h
    · exfalso
      have hT0 : exitTime (gChain n) s0 = 0 := by
        rw [h]
        exact exitTime_at_R hg
      linarith [hexit, hT0, ht0]
  have hs0I : s0 ∈ Ioo (1 : ℝ) R := ⟨hs1, hsR⟩
  unfold actualGammaFun
  exact exitGamma_gt_fifteen_halves_margin hg hs0I

lemma actualGammaFun_short_interior {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht0 : 0 < t) (htle : t ≤ 1 / 50) (ht : t < exitTime (gChain n) 1) :
    (101 / 10 : ℝ) < actualGammaFun n t ∧ actualGammaFun n t < (152 / 10 : ℝ) := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  let s0 : ℝ := shockFromTime (gChain n) t
  have hmem : t ∈ Icc 0 (exitTime (gChain n) 1) :=
    ⟨le_of_lt ht0, le_of_lt ht⟩
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := shockFromTime_mem hg hmem
  have hexit : exitTime (gChain n) s0 = t := exitTime_shockFromTime hg hmem
  have hs1 : 1 < s0 := by
    rcases lt_or_eq_of_le hs0Icc.1 with h | h
    · exact h
    · exfalso
      have hT1 : exitTime (gChain n) 1 = t := by
        rw [h]
        exact hexit
      linarith [ht, hT1]
  have hsR : s0 < R := by
    rcases lt_or_eq_of_le hs0Icc.2 with h | h
    · exact h
    · exfalso
      have hT0 : exitTime (gChain n) s0 = 0 := by
        rw [h]
        exact exitTime_at_R hg
      linarith [hexit, hT0, ht0]
  have hs0I : s0 ∈ Ioo (1 : ℝ) R := ⟨hs1, hsR⟩
  have hTle : exitTime (gChain n) s0 ≤ 1 / 50 := by simpa [hexit] using htle
  unfold actualGammaFun
  exact exitGamma_short_bounds_strong hg hs0I hTle

lemma actualGammaFun_gt_on_Icc (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n) :
    ∀ t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1),
      (15 : ℝ) / 2 < actualGammaFun n t := by
  intro t ht
  have hTpos : 0 < exitTime (gChain n) 1 := by
    have h := exitTime_one_ge n hn
    norm_num at h
    linarith
  by_cases ht0 : t = 0
  · subst t
    have hcont : ContinuousWithinAt (actualGammaFun n)
        (Icc 0 (exitTime (gChain n) 1)) 0 :=
      F.gamma_cont.continuousWithinAt ⟨le_rfl, hTpos.le⟩
    have hmem : Icc (0 : ℝ) (exitTime (gChain n) 1) ∈ 𝓝[>] (0 : ℝ) := by
      rw [Metric.mem_nhdsWithin_iff]
      refine ⟨exitTime (gChain n) 1 / 2, by linarith, ?_⟩
      intro s hs
      have hball : s ∈ Metric.ball 0 (exitTime (gChain n) 1 / 2) := hs.1
      rw [Metric.mem_ball, Real.dist_eq] at hball
      have hspos : 0 < s := hs.2
      have hleft := (abs_lt.mp hball).1
      have hright := (abs_lt.mp hball).2
      constructor <;> linarith
    have htend : Tendsto (actualGammaFun n) (𝓝[>] (0 : ℝ))
        (𝓝 (actualGammaFun n 0)) :=
      hcont.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (15 / 2 + 1 / 1000 : ℝ) < actualGammaFun n s := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hTpos)] with s hs hlt
      have hspos : 0 < s := hs
      exact actualGammaFun_gt_interior hn hspos hlt
    have hge : (15 / 2 + 1 / 1000 : ℝ) ≤ actualGammaFun n 0 :=
      ge_of_tendsto htend (hev.mono (fun s hs => le_of_lt hs))
    linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact lt_trans (by norm_num) (actualGammaFun_gt_interior hn htpos hlt)
    · subst t
      have hcont : ContinuousWithinAt (actualGammaFun n)
          (Icc 0 (exitTime (gChain n) 1)) (exitTime (gChain n) 1) :=
        F.gamma_cont.continuousWithinAt ⟨hTpos.le, le_rfl⟩
      have hmem : Icc (0 : ℝ) (exitTime (gChain n) 1) ∈
          𝓝[<] (exitTime (gChain n) 1) := by
        rw [Metric.mem_nhdsWithin_iff]
        refine ⟨exitTime (gChain n) 1 / 2, by linarith, ?_⟩
        intro s hs
        have hball : s ∈ Metric.ball (exitTime (gChain n) 1)
            (exitTime (gChain n) 1 / 2) := hs.1
        rw [Metric.mem_ball, Real.dist_eq] at hball
        have hslt : s < exitTime (gChain n) 1 := hs.2
        have hleft := (abs_lt.mp hball).1
        have hright := (abs_lt.mp hball).2
        constructor <;> linarith
      have htend : Tendsto (actualGammaFun n) (𝓝[<] (exitTime (gChain n) 1))
          (𝓝 (actualGammaFun n (exitTime (gChain n) 1))) :=
        hcont.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
      have hev : ∀ᶠ s in 𝓝[<] (exitTime (gChain n) 1),
          (15 / 2 + 1 / 1000 : ℝ) < actualGammaFun n s := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds hTpos)] with s hs hsval
        have hslt : s < exitTime (gChain n) 1 := hs
        have hspos : 0 < s := hsval
        exact actualGammaFun_gt_interior hn hspos hslt
      have hge := ge_of_tendsto htend (hev.mono (fun s hs => le_of_lt hs))
      linarith

lemma actualGammaFun_short_on_Icc (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 50),
      (10 : ℝ) < actualGammaFun n t ∧ actualGammaFun n t < 153 / 10 := by
  intro t ht
  have hTgt : (1 / 50 : ℝ) < exitTime (gChain n) 1 :=
    one_fifty_lt_exitTime_one n hn
  by_cases ht0 : t = 0
  · subst t
    have hcont : ContinuousWithinAt (actualGammaFun n)
        (Icc 0 (exitTime (gChain n) 1)) 0 :=
      F.gamma_cont.continuousWithinAt ⟨le_rfl, by linarith [hTgt]⟩
    have hmem : Icc (0 : ℝ) (exitTime (gChain n) 1) ∈ 𝓝[>] (0 : ℝ) := by
      rw [Metric.mem_nhdsWithin_iff]
      refine ⟨exitTime (gChain n) 1 / 2, by linarith, ?_⟩
      intro s hs
      have hball : s ∈ Metric.ball 0 (exitTime (gChain n) 1 / 2) := hs.1
      rw [Metric.mem_ball, Real.dist_eq] at hball
      have hspos : 0 < s := hs.2
      have hleft := (abs_lt.mp hball).1
      have hright := (abs_lt.mp hball).2
      constructor <;> linarith
    have htend : Tendsto (actualGammaFun n) (𝓝[>] (0 : ℝ))
        (𝓝 (actualGammaFun n 0)) :=
      hcont.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
    have hmemShort : Icc (0 : ℝ) (1 / 50) ∈ 𝓝[>] (0 : ℝ) := by
      rw [Metric.mem_nhdsWithin_iff]
      refine ⟨1 / 100, by norm_num, ?_⟩
      intro s hs
      have hball : s ∈ Metric.ball 0 (1 / 100) := hs.1
      rw [Metric.mem_ball, Real.dist_eq] at hball
      have hspos : 0 < s := hs.2
      have hup := (abs_lt.mp hball).2
      constructor <;> linarith
    have hevLo : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (101 / 10 : ℝ) < actualGammaFun n s := by
      filter_upwards [self_mem_nhdsWithin, hmemShort] with s hs hshort
      have hspos : 0 < s := hs
      have hlt : s < exitTime (gChain n) 1 := lt_of_le_of_lt hshort.2 hTgt
      exact (actualGammaFun_short_interior hn hspos hshort.2 hlt).1
    have hevHi : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        actualGammaFun n s < (152 / 10 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, hmemShort] with s hs hshort
      have hspos : 0 < s := hs
      have hlt : s < exitTime (gChain n) 1 := lt_of_le_of_lt hshort.2 hTgt
      exact (actualGammaFun_short_interior hn hspos hshort.2 hlt).2
    have hge := ge_of_tendsto htend (hevLo.mono (fun s hs => le_of_lt hs))
    have hle := le_of_tendsto htend (hevHi.mono (fun s hs => le_of_lt hs))
    constructor <;> linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hlt : t < exitTime (gChain n) 1 := lt_of_le_of_lt ht.2 hTgt
    have h := actualGammaFun_short_interior hn htpos ht.2 hlt
    constructor <;> linarith

lemma actualGamma_continuous (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n) :
    Continuous (actualGamma n) := by
  have hclamp : Continuous (exitClamp n) := by
    unfold exitClamp
    fun_prop
  have hmap : MapsTo (exitClamp n) univ (Icc (0 : ℝ) (exitTime (gChain n) 1)) :=
    fun t _ => exitClamp_mem n hn t
  have hcomp : ContinuousOn (fun t => actualGammaFun n (exitClamp n t)) univ :=
    F.gamma_cont.comp hclamp.continuousOn hmap
  change Continuous (fun t => actualGammaFun n (exitClamp n t))
  exact continuousOn_univ.mp hcomp

lemma actualGamma_gt (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n) (t : ℝ) :
    (15 : ℝ) / 2 < actualGamma n t := by
  unfold actualGamma
  exact actualGammaFun_gt_on_Icc n hn F _ (exitClamp_mem n hn t)

lemma actualGamma_short_gt (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 50)) :
    (10 : ℝ) < actualGamma n t := by
  have htT : t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1) :=
    ⟨ht.1, le_trans ht.2 (one_fifty_le_exitTime_one n hn)⟩
  have hval : actualGamma n t = actualGammaFun n t := by
    unfold actualGamma
    rw [exitClamp_eq_of_mem htT]
  rw [hval]
  exact (actualGammaFun_short_on_Icc n hn F t ht).1

lemma actualGamma_short_lt (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 50)) :
    actualGamma n t < (153 : ℝ) / 10 := by
  have htT : t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1) :=
    ⟨ht.1, le_trans ht.2 (one_fifty_le_exitTime_one n hn)⟩
  have hval : actualGamma n t = actualGammaFun n t := by
    unfold actualGamma
    rw [exitClamp_eq_of_mem htT]
  rw [hval]
  exact (actualGammaFun_short_on_Icc n hn F t ht).2

/-! ## 交点外的放热率界与 `a` 的连续/正性 -/

lemma gChain_zero (n : ℕ) (hn : 0 < n) : gChain n 0 = 1 / 10 := by
  unfold gChain chainTerm
  have hterm : ∀ i ∈ Finset.range n, (delta n + 80 * (0 / twoStepTime n i)) *
      Real.exp (-0 / twoStepTime n i) = delta n := by
    intro i _
    norm_num
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact n_mul_delta hn

/-- 非正时刻 `gChain n t ≤ 1/10`。 -/
lemma gChain_le_one_tenth_of_nonpos (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : t ≤ 0) :
    gChain n t ≤ 1 / 10 := by
  have hcont : ContinuousOn (fun s => gChain n s) (Icc t 0) :=
    (gChain_continuous n hn).continuousOn
  have hdiff : DifferentiableOn ℝ (fun s => gChain n s) (interior (Icc t 0)) := by
    intro x _
    exact (gChain_hasDerivAt n hn x).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Icc t 0),
      0 ≤ deriv (fun s => gChain n s) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxle : x ≤ 0 := le_of_lt hx.2
    rw [gChain_deriv_eq n hn x]
    apply Finset.sum_nonneg
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi'
    unfold gTermDeriv
    have hδ80 : delta n ≤ 80 := by
      unfold delta
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hnR]
    have hratio : x / twoStepTime n i ≤ 0 := div_nonpos_of_nonpos_of_nonneg hxle hti.le
    have hcoef : 0 ≤ 80 / twoStepTime n i * (1 - x / twoStepTime n i) -
        delta n / twoStepTime n i := by
      have hδ := delta_pos hn
      have h80p : 0 ≤ 80 / twoStepTime n i := by positivity
      have hδp : delta n / twoStepTime n i ≤ 80 / twoStepTime n i :=
        div_le_div_of_nonneg_right (by linarith) hti.le
      have hx' : 0 ≤ - x / twoStepTime n i := div_nonneg (by linarith) hti.le
      have hge : 80 / twoStepTime n i ≤
          80 / twoStepTime n i * (1 - x / twoStepTime n i) := by
        have hEq : 80 / twoStepTime n i * (1 - x / twoStepTime n i) =
            80 / twoStepTime n i +
              80 / twoStepTime n i * (- x / twoStepTime n i) := by ring
        rw [hEq]
        nlinarith [mul_nonneg h80p hx']
      linarith
    exact mul_nonneg hcoef (Real.exp_pos _).le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t 0) hcont hdiff hderiv
  have hle : gChain n t ≤ gChain n 0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  rw [gChain_zero n hn] at hle
  exact hle

/-- 实际 `a(t)` 在 `[0, exitTime 1]` 上严格为正。 -/
lemma actualA_pos (n : ℕ) (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1)) : 0 < actualA n t := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  have hs : shockFromTime (gChain n) t ∈ Icc (1 : ℝ) R := shockFromTime_mem hg ht
  have hdpos : 0 < dDisc (outletJ (gChain n) (shockFromTime (gChain n) t))
      (outletH (gChain n) (shockFromTime (gChain n) t)) := by
    unfold dDisc
    exact Real.sqrt_pos.mpr
      (radicand_pos_of_mem_Jbox (outletJ_mem_Jbox hs hg) (outletH_mem_Hbox hs hg))
  have hmb : 0 < m * b := by norm_num [m, b]
  have hR2 : 0 < R ^ 2 := by norm_num [R]
  exact div_pos hmb (mul_pos hR2 hdpos)

/-- 实际 `a(t)` 在 `[0, exitTime 1]` 上连续。 -/
lemma actualA_continuousOn (n : ℕ) (hn : 0 < n) :
    ContinuousOn (actualA n) (Icc (0 : ℝ) (exitTime (gChain n) 1)) := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  let T : ℝ := exitTime (gChain n) 1
  let sfun : ℝ → ℝ := fun t => shockFromTime (gChain n) t
  have hshock : ContinuousOn sfun (Icc 0 T) := shockFromTime_continuousOn hg
  have hmap : MapsTo sfun (Icc 0 T) (Icc (1 : ℝ) R) :=
    fun t ht => shockFromTime_mem hg ht
  have hJcont : ContinuousOn (fun t => outletJ (gChain n) (sfun t)) (Icc 0 T) :=
    (outletJ_continuousOn hg).comp hshock hmap
  have hHcont : ContinuousOn (fun t => outletH (gChain n) (sfun t)) (Icc 0 T) :=
    (outletH_continuousOn hg).comp hshock hmap
  have hDcont : ContinuousOn
      (fun t => dDisc (outletJ (gChain n) (sfun t)) (outletH (gChain n) (sfun t)))
      (Icc 0 T) := by
    have hrad : ContinuousOn
        (fun t => (outletJ (gChain n) (sfun t)) ^ 2 -
          (4 * A * b) * outletH (gChain n) (sfun t)) (Icc 0 T) :=
      (hJcont.pow 2).sub (continuousOn_const.mul hHcont)
    have hsqrt := hrad.sqrt
    simpa [dDisc] using hsqrt
  have hden : ContinuousOn
      (fun t => R ^ 2 * dDisc (outletJ (gChain n) (sfun t))
        (outletH (gChain n) (sfun t))) (Icc 0 T) :=
    continuousOn_const.mul hDcont
  have hquot := (continuousOn_const (c := m * b)).div hden ?_
  · exact hquot.congr (fun t _ => by simp [actualA, sfun])
  · intro t ht
    have hs : sfun t ∈ Icc (1 : ℝ) R := hmap ht
    have hdpos : 0 < dDisc (outletJ (gChain n) (sfun t))
        (outletH (gChain n) (sfun t)) := by
      unfold dDisc
      exact Real.sqrt_pos.mpr
        (radicand_pos_of_mem_Jbox (outletJ_mem_Jbox hs hg) (outletH_mem_Hbox hs hg))
    exact mul_ne_zero (by norm_num [R]) hdpos.ne'

/-- 全局延拓后的实际系数 `a(exitClamp t)`。 -/
noncomputable def actualAHorizon (n : ℕ) (t : ℝ) : ℝ :=
  actualA n (exitClamp n t)

lemma actualAHorizon_continuous (n : ℕ) (hn : 0 < n) :
    Continuous (actualAHorizon n) := by
  have hclamp : Continuous (exitClamp n) := by
    unfold exitClamp
    fun_prop
  have hmap : MapsTo (exitClamp n) univ (Icc (0 : ℝ) (exitTime (gChain n) 1)) :=
    fun t _ => exitClamp_mem n hn t
  have hcomp := (actualA_continuousOn n hn).comp hclamp.continuousOn hmap
  change Continuous (fun t => actualA n (exitClamp n t))
  exact continuousOn_univ.mp hcomp

/-! ## 交点处阈值导数 -/

lemma actualGamma_deriv_at_root (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n)
    {t : ℝ} (hroot : gChain n t = actualGamma n t) :
    HasDerivAt (actualGamma n) (deriv (actualGamma n) t) t ∧
      (0 : ℝ) < deriv (actualGamma n) t ∧ deriv (actualGamma n) t < 90 := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  have hGgt : (15 : ℝ) / 2 < actualGamma n t := actualGamma_gt n hn F t
  have ht_nonneg : 0 ≤ t := by
    by_contra hneg
    push_neg at hneg
    have hle := gChain_le_one_tenth_of_nonpos n hn (le_of_lt hneg)
    linarith
  have ht_pos : 0 < t := by
    rcases lt_or_eq_of_le ht_nonneg with hlt | heq
    · exact hlt
    · exfalso
      have hG0 : (15 : ℝ) / 2 < actualGamma n 0 := by
        rwa [← heq] at hGgt
      rw [← heq, gChain_zero n hn] at hroot
      linarith
  have hlast : n - 1 < n := by omega
  have ht_short : t < 1 / 50 := by
    by_contra hge
    push_neg at hge
    have htail : 4 * twoStepTime n (n - 1) ≤ t := by
      have h4 := four_mul_twoStepTime_lt_one_fifty hn hlast
      linarith
    have hg7 := gChain_lt_seven_point_five_after_last hn htail
    linarith
  have htT : t < exitTime (gChain n) 1 :=
    lt_of_lt_of_le ht_short (one_fifty_le_exitTime_one n hn)
  have htIoo : t ∈ Ioo 0 (exitTime (gChain n) 1) := ⟨ht_pos, htT⟩
  have htIcc : t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1) :=
    ⟨le_of_lt ht_pos, le_of_lt htT⟩
  have hEq : actualGamma n =ᶠ[𝓝 t] actualGammaFun n := by
    filter_upwards [Ioo_mem_nhds ht_pos htT] with x hx
    unfold actualGamma
    rw [exitClamp_eq_of_mem ⟨le_of_lt hx.1, le_of_lt hx.2⟩]
  have hval : actualGamma n t = actualGammaFun n t := by
    unfold actualGamma
    rw [exitClamp_eq_of_mem htIcc]
  set s0 : ℝ := shockFromTime (gChain n) t with hs0def
  have hs0 : s0 ∈ Ioo (1 : ℝ) R := shockFromTime_mem_Ioo hg htIoo
  have htime : exitTime (gChain n) s0 = t :=
    exitTime_shockFromTime hg ⟨le_of_lt ht_pos, le_of_lt htT⟩
  have hD : ExitGammaData (gChain n) s0 (exitTime (gChain n) s0)
      (exitR (gChain n) s0) (exitJ (gChain n) s0)
      (exitParamEta (gChain n) s0) (exitParamB (gChain n) s0)
      (secondVariationE (gChain n) s0) :=
    actual_exitGammaData (g := gChain n) (s0 := s0) hs0 hg
  have hroot' : gChain n (exitTime (gChain n) s0) = exitGamma (gChain n) s0 := by
    rw [htime]
    have hfun : exitGamma (gChain n) s0 = actualGamma n t := by
      rw [hval]
      rfl
    rw [hfun]
    exact hroot
  have hEs : |secondVariationE (gChain n) s0 (exitTime (gChain n) s0)| < 3 :=
    shortTime_secondVariationE_abs_lt_three (g := gChain n) hg hs0
      (by rw [htime]; exact le_of_lt ht_short)
  have hb := ExitGammaData.shortTime_exitGamma_bounds hD
    (T := exitTime (gChain n) s0)
    (by rw [htime]; exact le_of_lt ht_short) hEs hroot'
  have hb' := hb
  rw [htime] at hb'
  have hb1 : HasDerivAt (actualGammaFun n)
      (gammaRate (Hfun (gChain n) t)
        (uSmall (exitJ (gChain n) s0 t) (Hfun (gChain n) t))
        (exitF (gChain n) s0) (exitBeta (gChain n) s0)
        (varL (exitR (gChain n) s0 t) (exitJ (gChain n) s0 t)
          (Hfun (gChain n) t)
          (exitParamB (gChain n) s0 t / exitParamEta (gChain n) s0 t))
        (secondVariationE (gChain n) s0 t)) t := by
    exact hb'.1
  have hderiv : HasDerivAt (actualGamma n) _ t := hb1.congr_of_eventuallyEq hEq
  rw [hderiv.deriv]
  exact ⟨hderiv, hb'.2.1, hb'.2.2⟩

/-! ## `ExtremumData` 的构造 -/

noncomputable def extremumDataOfFamily (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n) :
    ExtremumData n where
  hn := hn
  Gamma := actualGamma n
  Gamma_continuous := actualGamma_continuous n hn F
  Gamma_short_gt := fun t ht => actualGamma_short_gt n hn F ht
  Gamma_short_lt := fun t ht => actualGamma_short_lt n hn F ht
  Gamma_gt := fun t => actualGamma_gt n hn F t
  Gamma_deriv_at_root := fun t hroot => actualGamma_deriv_at_root n hn F hroot

/-! ## 压力函数的积分形式与 `PressureCurve` -/

/-- 压力导数被积函数 `a(t)(Γ(t)-g(t))`（全局延拓）。 -/
noncomputable def actualIntegrand (n : ℕ) (u : ℝ) : ℝ :=
  actualAHorizon n u * (actualGamma n u - gChain n u)

/-- 实际压力 `P(t)=P_f+∫₀ᵗ a(Γ-g)`（积分形式，处处可导）。 -/
noncomputable def actualPressure (n : ℕ) (t : ℝ) : ℝ :=
  P_f + ∫ u in (0 : ℝ)..t, actualIntegrand n u

lemma actualIntegrand_continuous (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n) :
    Continuous (actualIntegrand n) := by
  unfold actualIntegrand
  exact (actualAHorizon_continuous n hn).mul
    ((actualGamma_continuous n hn F).sub (gChain_continuous n hn))

lemma actualPressure_hasDerivAt (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n)
    (t : ℝ) :
    HasDerivAt (actualPressure n) (actualIntegrand n t) t := by
  have hf := actualIntegrand_continuous n hn F
  have hint : IntervalIntegrable (actualIntegrand n) volume (0 : ℝ) t :=
    hf.intervalIntegrable 0 t
  have hmeas : StronglyMeasurableAtFilter (actualIntegrand n) (𝓝 t) volume :=
    hf.stronglyMeasurableAtFilter volume (𝓝 t)
  have h := intervalIntegral.integral_hasDerivAt_right
    (f := actualIntegrand n) (a := (0 : ℝ)) (b := t) hint hmeas hf.continuousAt
  have hconst := (hasDerivAt_const t P_f).add h
  convert hconst using 1
  · ext x
    simp [actualPressure]
  · ring

lemma actualPressure_continuous (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n) :
    Continuous (actualPressure n) :=
  continuous_iff_continuousAt.mpr
    (fun t => (actualPressure_hasDerivAt n hn F t).continuousAt)

/-- 在 `[0, exitTime 1]` 上，积分形式的 `actualPressure` 与真实出口压力
`pressureProfile` 相等（同初值、同导数）。 -/
lemma actualPressure_eq_pressureProfile (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n) :
    ∀ t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1),
      actualPressure n t = pressureProfile (gChain n) t := by
  intro t ht
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) t,
      HasDerivAt (pressureProfile (gChain n)) (actualIntegrand n x) x := by
    intro x hx
    have hxT : x ∈ Ioo 0 (exitTime (gChain n) 1) :=
      ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    have hpd := pressureProfile_hasDerivAt hg hxT
    refine hpd.congr_deriv ?_
    have hxIcc : x ∈ Icc (0 : ℝ) (exitTime (gChain n) 1) :=
      ⟨le_of_lt hx.1, le_of_lt hxT.2⟩
    unfold actualIntegrand actualAHorizon actualGamma actualA actualGammaFun
    rw [exitClamp_eq_of_mem hxIcc]
  have hPcont : ContinuousOn (pressureProfile (gChain n)) (Icc 0 t) :=
    (pressureProfile_continuousOn hg).mono
      (fun x hx => ⟨hx.1, le_trans hx.2 ht.2⟩)
  have hint : IntervalIntegrable (actualIntegrand n) volume (0 : ℝ) t :=
    (actualIntegrand_continuous n hn F).intervalIntegrable 0 t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hPcont hderiv hint
  have h0 : pressureProfile (gChain n) 0 = P_f := pressureProfile_zero hg
  calc actualPressure n t = P_f + ∫ x in (0 : ℝ)..t, actualIntegrand n x := rfl
    _ = P_f + (pressureProfile (gChain n) t - pressureProfile (gChain n) 0) := by rw [h]
    _ = pressureProfile (gChain n) t := by rw [h0]; ring

lemma actualPressure_at_exitTime (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n) :
    actualPressure n (exitTime (gChain n) 1) = outletPressure (gChain n) 1 := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  have h := actualPressure_eq_pressureProfile n hn F (exitTime (gChain n) 1)
    ⟨exitTime_one_nonneg n hn, le_rfl⟩
  rw [h]
  exact pressureProfile_tstar hg

lemma actualPressure_zero (n : ℕ) : actualPressure n 0 = P_f := by
  simp [actualPressure]

lemma P_f_lt : P_f < (2331 / 1000 : ℝ) := by
  have h5 : Real.sqrt 5 < (22361 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold P_f
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 875)]
  have h1 : 912 * Real.sqrt 5 < 912 * ((22361 / 10000 : ℝ)) := by
    nlinarith [h5]
  have h2 : (912 * ((22361 / 10000 : ℝ)) : ℝ) < 2331 / 1000 * 875 := by norm_num
  linarith

/-- 构造网络的出口压力在 `[1,R]` 上不是常值：入口端已大于 `P_f`。 -/
lemma outletPressure_chain_ne_at_R (n : ℕ) (hn : 0 < n) :
    ∃ s ∈ Icc (1 : ℝ) R,
      outletPressure (gChain n) s ≠ outletPressure (gChain n) R := by
  refine ⟨1, ⟨le_rfl, by norm_num [R]⟩, ?_⟩
  rw [outletPressure_at_R (gChain_heatBudget n hn)]
  have hgt := outletPressure_one_gt n hn
  have hlt := P_f_lt
  linarith

lemma P_f_gt_26_mul (n : ℕ) (hn : 0 < n) :
    26 * twoStepTime n (n - 1) < P_f := by
  have hlast : n - 1 < n := by omega
  have ht : twoStepTime n (n - 1) < 1 / 200 := twoStepTime_lt_one_twohundred hn hlast
  have h5 := sqrt5_bounds.1
  have hPf : (2 : ℝ) < P_f := by
    unfold P_f
    nlinarith [h5]
  nlinarith

lemma exists_pressure_horizon (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n) :
    ∃ T : ℝ, 4 * twoStepTime n (n - 1) < T ∧
      T < exitTime (gChain n) 1 ∧ (234 / 100 : ℝ) < actualPressure n T := by
  let E : ℝ := exitTime (gChain n) 1
  have hEpos : 0 ≤ E := exitTime_one_nonneg n hn
  have hPgt : (234 / 100 : ℝ) < actualPressure n E := by
    have h := actualPressure_at_exitTime n hn F
    rw [h]
    exact outletPressure_one_gt n hn
  have hcont : ContinuousAt (actualPressure n) E :=
    (actualPressure_hasDerivAt n hn F E).continuousAt
  have hev : ∀ᶠ t in 𝓝 E, (234 / 100 : ℝ) < actualPressure n t :=
    hcont.eventually (Ioi_mem_nhds hPgt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  have hT0lt : 4 * twoStepTime n (n - 1) < E := by
    simpa [E] using four_mul_twoStepTime_lt_exitTime_one n hn
  have hgap : 0 < E - 4 * twoStepTime n (n - 1) := by linarith
  let δ' : ℝ := min δ (E - 4 * twoStepTime n (n - 1))
  have hδ'pos : 0 < δ' := lt_min hδpos hgap
  let T : ℝ := E - δ' / 2
  have hT4 : 4 * twoStepTime n (n - 1) < T := by
    have hle : δ' ≤ E - 4 * twoStepTime n (n - 1) := min_le_right _ _
    dsimp [T]
    linarith
  have hTT : T < E := by
    dsimp [T]
    linarith
  have hdist : dist T E < δ := by
    rw [Real.dist_eq]
    have hneg : T - E = -(δ' / 2) := by dsimp [T]; ring
    rw [hneg, abs_neg, abs_of_pos (by linarith)]
    have hle : δ' ≤ δ := min_le_left _ _
    linarith
  refine ⟨T, hT4, by simpa [E] using hTT, ?_⟩
  exact hδ hdist

/-- 给定数据族，构造满足 `PressureCurve` 的实际压力曲线。 -/
noncomputable def pressureCurveOfFamily (n : ℕ) (hn : 0 < n) (F : ExitGammaFamily n)
    (T : ℝ) (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    PressureCurve (extremumDataOfFamily n hn F) T where
  P := actualPressure n
  a := actualA n
  T_gt := hT4
  a_pos := by
    intro t ht
    exact actualA_pos n hn ⟨ht.1, le_of_lt (lt_of_le_of_lt ht.2 hTT)⟩
  a_continuous := by
    exact (actualA_continuousOn n hn).mono
      (fun t ht => ⟨ht.1, le_of_lt (lt_of_le_of_lt ht.2 hTT)⟩)
  P_deriv := by
    intro t ht
    have hsub : t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1) :=
      ⟨ht.1, le_of_lt (lt_of_le_of_lt ht.2 hTT)⟩
    have hd := actualPressure_hasDerivAt n hn F t
    refine hd.congr_deriv ?_
    unfold actualIntegrand actualAHorizon
    rw [exitClamp_eq_of_mem hsub]
    rfl

/-! ## 主组装定理 -/

/-- **真实阈值族的实例化**：给定 `ExitGammaFamily n`，得到
`ActualExtremumInstantiation n`。其中 `D` 取实际出口阈值函数，`Q` 取实际出口
压力（积分形式），`T` 选在 `exitTime 1` 附近使 `P(T)>2.34`。 -/
noncomputable def actualExtremumInstantiation_of_exitGammaFamily {n : ℕ} (hn : 0 < n)
    (F : ExitGammaFamily n) : ActualExtremumInstantiation n := by
  classical
  let T : ℝ := Classical.choose (exists_pressure_horizon n hn F)
  have hspec := Classical.choose_spec (exists_pressure_horizon n hn F)
  obtain ⟨hT4, hTT, hPgt⟩ := hspec
  let D : ExtremumData n := extremumDataOfFamily n hn F
  let Q : PressureCurve D T := pressureCurveOfFamily n hn F T hT4 hTT
  have ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t :=
    fun t ht => (actualA_short_bounds n hn ht).1
  have ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ) :=
    fun t ht => (actualA_short_bounds n hn ht).2
  refine ⟨D, T, Q, ha_lo, ha_hi, ?_, ?_⟩
  · have hQ0 : Q.P 0 = P_f := actualPressure_zero n
    rw [hQ0]
    exact P_f_gt_26_mul n hn
  · have hlast : n - 1 < n := by omega
    have hup := pressure_upperCritical_upper D Q ha_lo ha_hi hlast
    have hQ0 : Q.P 0 = P_f := actualPressure_zero n
    have ht : twoStepTime n (n - 1) < 1 / 200 :=
      twoStepTime_lt_one_twohundred hn hlast
    have hlt : Q.P (upperCritical D (n - 1)) < 234 / 100 := by
      have hPf := P_f_lt
      nlinarith [hup, hQ0, ht, hPf]
    have hTval : Q.P T = actualPressure n T := rfl
    rw [hTval]
    exact lt_trans hlt hPgt

/-! ## 关于 `|secondVariationE|<3` 的显式检查 -/

/-- 提醒：库中 `secondVariationE_abs_lt_three` 把 `|E(T)|<3` 归约为
`|secondVariationCoeffA|≤A`、`|secondVariationCoeffC|≤C`、
`|jUpSecondDeriv s0|≤E0` 与 `exp(A T)(E0+exp(A T)C T)<3`。
其中 `A`、`C` 的逐点界与 `E0` 的界目前尚未证明，故本文件把短时
`exitTime g s0 ≤ 1/50` 时的 `|E(exitTime g s0)|<3` 作为
`ExitGammaFamily.data` 的显式字段。 -/
theorem secondVariationE_abs_lt_three_of_coeff_bounds {g : ℝ → ℝ} {s0 T A C E0 : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ exitTime g s0) (hA0 : 0 ≤ A)
    (hA : ∀ t ∈ Icc 0 T, |secondVariationCoeffA g s0 t| ≤ A)
    (hC : ∀ t ∈ Icc 0 T, |secondVariationCoeffC g s0 t| ≤ C)
    (hE0 : |jUpSecondDeriv s0| ≤ E0)
    (hsmall : Real.exp (A * T) * (E0 + Real.exp (A * T) * C * T) < 3) :
    |secondVariationE g s0 T| < 3 :=
  secondVariationE_abs_lt_three hT0 hT hA0 hA hC hE0 hsmall

end TransonicReaction
