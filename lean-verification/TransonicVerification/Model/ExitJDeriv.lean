import TransonicVerification.Model.ExitCurve

set_option maxHeartbeats 1600000

/-!
# 出口曲线 `J` 分量的可微性

本模块补上 `ExitCurve.lean` 中 `pressureProfile_hasDerivAt_of_exitJ` 的条件
`hJ`：证明 `outletJ` 在出口参数处的导数等于 `exitB - exitF * exitEta`，
从而得到无条件的压力导数公式。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter Function
open scoped Topology NNReal

/-! ### `paramB` 在出口时刻的左极限 -/

/-- `paramB` 导数的统一界。 -/
def exitBLipConst (g : ℝ → ℝ) (s0 : ℝ) : ℝ :=
  (393 / 50) * Real.sqrt (((paramEta g s0 0) ^ 2 + (paramB g s0 0) ^ 2) *
    Real.exp (20 * exitTime g s0))

lemma exitBLipConst_nonneg (g : ℝ → ℝ) (s0 : ℝ) : 0 ≤ exitBLipConst g s0 := by
  unfold exitBLipConst
  positivity

/-- 在出口之前 `B` 的导数有统一界。 -/
lemma paramB_deriv_abs_le {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    {t : ℝ} (ht0 : 0 < t) (ht : t < exitTime g s0) :
    |deriv (paramB g s0) t| ≤ exitBLipConst g s0 := by
  have hder := (paramB_hasDerivAt hs0 hg ht0 ht).deriv
  rw [hder]
  obtain ⟨hu0, hu1, hd0, hd1, ha10, ha1, hF0, hF, hr1⟩ :=
    flow_coeff_bounds hs0 hg ht0 ht
  let S : ℝ := Real.sqrt (((paramEta g s0 0) ^ 2 + (paramB g s0 0) ^ 2) *
    Real.exp (20 * exitTime g s0))
  have hSnonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hsq := param_sq_sum_le_exp hs0 hg (le_of_lt ht0) ht
  have hB_le : |paramB g s0 t| ≤ S := by
    apply Real.abs_le_sqrt
    have hsq' : (paramB g s0 t) ^ 2 ≤
        ((paramEta g s0 0) ^ 2 + (paramB g s0 0) ^ 2) *
          Real.exp (20 * exitTime g s0) := by
      nlinarith [hsq, sq_nonneg (paramEta g s0 t)]
    exact hsq'
  have hE_le : |paramEta g s0 t| ≤ S := by
    apply Real.abs_le_sqrt
    have hsq' : (paramEta g s0 t) ^ 2 ≤
        ((paramEta g s0 0) ^ 2 + (paramB g s0 0) ^ 2) *
          Real.exp (20 * exitTime g s0) := by
      nlinarith [hsq, sq_nonneg (paramB g s0 t)]
    exact hsq'
  have hUA : 0 ≤ flowU g s0 t * flowA1 g s0 t :=
    mul_nonneg (le_of_lt hu0) (le_of_lt ha10)
  have hUA_le : flowU g s0 t * flowA1 g s0 t ≤ 1 := by
    nlinarith [hu0, hu1, ha10, ha1, mul_pos hu0 ha10]
  have h1 : |flowU g s0 t * flowA1 g s0 t * paramB g s0 t| ≤ |paramB g s0 t| := by
    have hEq : flowU g s0 t * flowA1 g s0 t * paramB g s0 t =
        (flowU g s0 t * flowA1 g s0 t) * paramB g s0 t := by ring
    rw [hEq, abs_mul, abs_of_nonneg hUA]
    exact mul_le_of_le_one_left (abs_nonneg _) hUA_le
  have hcoef : 0 ≤ flowU g s0 t * flowF g s0 t / (globalState g s0 t).1 :=
    div_nonneg (mul_nonneg (le_of_lt hu0) (le_of_lt hF0)) (by linarith)
  have hcoef_le : flowU g s0 t * flowF g s0 t /
      (globalState g s0 t).1 ≤ 343 / 50 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (globalState g s0 t).1)]
    have h1 : flowU g s0 t * flowF g s0 t ≤ flowF g s0 t := by
      nlinarith [hu0, hu1, hF0]
    have h2 : flowF g s0 t ≤ (343 / 50) * (globalState g s0 t).1 := by
      nlinarith [hF, hr1]
    linarith
  have h2 : |flowU g s0 t * flowF g s0 t * paramEta g s0 t /
      (globalState g s0 t).1| ≤ (343 / 50) * |paramEta g s0 t| := by
    have hEq : flowU g s0 t * flowF g s0 t * paramEta g s0 t /
        (globalState g s0 t).1 =
        (flowU g s0 t * flowF g s0 t / (globalState g s0 t).1) * paramEta g s0 t := by
      ring
    rw [hEq, abs_mul, abs_of_nonneg hcoef]
    exact mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)
  have htri : |flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
      flowU g s0 t * flowF g s0 t * paramEta g s0 t /
        (globalState g s0 t).1| ≤
      |flowU g s0 t * flowA1 g s0 t * paramB g s0 t| +
        |flowU g s0 t * flowF g s0 t * paramEta g s0 t /
          (globalState g s0 t).1| := by
    have h := abs_sub (flowU g s0 t * flowA1 g s0 t * paramB g s0 t)
      (flowU g s0 t * flowF g s0 t * paramEta g s0 t /
        (globalState g s0 t).1)
    exact h
  calc
    |flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
        flowU g s0 t * flowF g s0 t * paramEta g s0 t /
          (globalState g s0 t).1|
        ≤ |paramB g s0 t| + (343 / 50) * |paramEta g s0 t| := by
          linarith
    _ ≤ S + (343 / 50) * S := by
          linarith
    _ = (393 / 50) * S := by ring
    _ = exitBLipConst g s0 := rfl

/-- `paramB` 在每个紧子区间 `[a,b] ⊂ (0,exitTime)` 上 Lipschitz。 -/
lemma paramB_lipschitz {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    {a b : ℝ} (_hab : a ≤ b) (ha0 : 0 < a) (hb : b < exitTime g s0) :
    ∀ x ∈ Icc a b,
      |paramB g s0 x - paramB g s0 a| ≤ exitBLipConst g s0 * (x - a) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := paramB g s0) (f' := fun x => deriv (paramB g s0) x)
    (a := a) (b := b) (C := exitBLipConst g s0)
    (fun x hx => by
      have hd := paramB_hasDerivAt hs0 hg (lt_of_lt_of_le ha0 hx.1)
        (lt_of_le_of_lt hx.2 hb)
      exact hd.hasDerivWithinAt.congr_deriv hd.deriv.symm)
    (fun x hx => by
      have hxIoo : x ∈ Ioo 0 (exitTime g s0) :=
        ⟨lt_of_lt_of_le ha0 hx.1, lt_trans hx.2 hb⟩
      rw [Real.norm_eq_abs]
      exact paramB_deriv_abs_le hs0 hg hxIoo.1 hxIoo.2)
  intro x hx
  have hx' := h x hx
  simpa [Real.norm_eq_abs] using hx'

/-- `paramB` 在出口时刻满足 Cauchy 条件，从而左极限存在。 -/
lemma paramB_cauchy {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    Cauchy (Filter.map (paramB g s0) (𝓝[<] (exitTime g s0))) := by
  let T0 : ℝ := exitTime g s0
  let C : ℝ := exitBLipConst g s0
  have hC : 0 ≤ C := exitBLipConst_nonneg g s0
  have hT0pos : 0 < T0 := exitTime_pos_of_mem_Ioo hs0 hg
  rw [Metric.cauchy_iff]
  constructor
  · infer_instance
  · intro ε hε
    let δ : ℝ := min (T0 / 2) (ε / (C + 1))
    have hC1 : 0 < C + 1 := by linarith
    have hδpos : 0 < δ := lt_min (by linarith) (div_pos hε hC1)
    have hδT : δ ≤ T0 / 2 := min_le_left _ _
    have hδε : δ ≤ ε / (C + 1) := min_le_right _ _
    have hS : Ioo (T0 - δ) T0 ∈ 𝓝[<] T0 := Ioo_mem_nhdsLT (by linarith)
    refine ⟨paramB g s0 '' Ioo (T0 - δ) T0, image_mem_map hS, ?_⟩
    intro x hx y hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have ha_pos : 0 < a := by linarith [ha.1, hδT, hT0pos]
    have hb_pos : 0 < b := by linarith [hb.1, hδT, hT0pos]
    have ha_lt : a < T0 := ha.2
    have hb_lt : b < T0 := hb.2
    have hgap : |a - b| < δ := by
      rw [abs_lt]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have hbound : |paramB g s0 a - paramB g s0 b| ≤ C * δ := by
      rcases le_total a b with hab | hba
      · have h := paramB_lipschitz hs0 hg hab ha_pos hb_lt b ⟨hab, le_rfl⟩
        have hdiff : b - a < δ := by
          have := (abs_lt.mp hgap).2
          rw [abs_of_nonpos (by linarith [hab])] at hgap
          linarith
        have h1 : |paramB g s0 b - paramB g s0 a| ≤ C * (b - a) := h
        have h2 : C * (b - a) ≤ C * δ :=
          mul_le_mul_of_nonneg_left (le_of_lt hdiff) hC
        rw [abs_sub_comm]
        exact le_trans h1 h2
      · have h := paramB_lipschitz hs0 hg hba hb_pos ha_lt a ⟨hba, le_rfl⟩
        have hdiff : a - b < δ := by
          have := (abs_lt.mp hgap).1
          rw [abs_of_nonneg (by linarith [hba])] at hgap
          linarith
        have h1 : |paramB g s0 a - paramB g s0 b| ≤ C * (a - b) := h
        have h2 : C * (a - b) ≤ C * δ :=
          mul_le_mul_of_nonneg_left (le_of_lt hdiff) hC
        exact le_trans h1 h2
    have hCδ : C * δ ≤ C * (ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left hδε hC
    have hfrac : C * (ε / (C + 1)) < ε := by
      have hlt : C / (C + 1) < 1 := by
        rw [div_lt_one hC1]
        linarith
      have hpos : 0 < ε := hε
      have := mul_lt_mul_of_pos_right hlt hpos
      have hEq : C * (ε / (C + 1)) = (C / (C + 1)) * ε := by
        field_simp [ne_of_gt hC1]
      rw [hEq]
      simpa using this
    have hdist : dist (paramB g s0 a) (paramB g s0 b) < ε := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (le_trans hbound hCδ) hfrac
    exact hdist

/-- `paramB` 在出口时刻存在真实左极限。 -/
lemma paramB_tendsto_lt_exit {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ∃ L : ℝ, Tendsto (paramB g s0) (𝓝[<] (exitTime g s0)) (𝓝 L) :=
  cauchy_map_iff_exists_tendsto.mp (paramB_cauchy hs0 hg)

/-- 若 `paramB` 沿左侧趋于 `L`，则 `exitB` 就等于 `L`。 -/
lemma exitB_eq_of_tendsto {g : ℝ → ℝ} {s0 L : ℝ}
    (h : Tendsto (paramB g s0) (𝓝[<] (exitTime g s0)) (𝓝 L)) :
    exitB g s0 = L := by
  simpa [exitB] using h.limUnder_eq

/-- `paramB` 沿左侧趋于 `exitB`。 -/
lemma paramB_tendsto_exitB {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    Tendsto (paramB g s0) (𝓝[<] (exitTime g s0)) (𝓝 (exitB g s0)) := by
  obtain ⟨L, hL⟩ := paramB_tendsto_lt_exit hs0 hg
  have hEq : exitB g s0 = L := exitB_eq_of_tendsto hL
  rwa [hEq]

/-- `paramEta` 沿左侧趋于 `exitEta`。 -/
lemma paramEta_tendsto_exitEta {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    Tendsto (paramEta g s0) (𝓝[<] (exitTime g s0)) (𝓝 (exitEta g s0)) := by
  obtain ⟨L, hL⟩ := paramEta_tendsto_lt_exit hs0 hg
  have hEq : exitEta g s0 = L := exitEta_eq_of_tendsto hL
  rwa [hEq]

/-! ### 一致差商极限下的复合函数求导 -/

/-- 若 `F(s,·)` 的 `s`-差商在 `τ0` 附近一致收敛到 `η`，且 `F(s0,·)` 在 `τ0`
可导、`τ` 在 `s0` 可导且导数非零，则 `s ↦ F(s,τ(s))` 在 `s0` 可导。
这是不要求 `F` 联合 `C¹` 的链式法则版本。 -/
lemma hasDerivAt_comp_of_uniform_sderiv
    {F : ℝ → ℝ → ℝ} {τ : ℝ → ℝ} {s0 τ0 τ' d : ℝ} {η : ℝ → ℝ}
    (hτ0 : τ s0 = τ0) (hτcont : ContinuousAt τ s0)
    (hτderiv : HasDerivAt τ τ' s0) (hτ' : τ' ≠ 0)
    (hFderiv : HasDerivAt (F s0) d τ0)
    (hηcont : ContinuousAt η τ0) {ρ : ℝ} (hρ : 0 < ρ)
    (huniform : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ →
      ∀ t : ℝ, |t - τ0| < ρ → |(F (s0 + h) t - F s0 t) / h - η t| < ε) :
    HasDerivAt (fun s => F s (τ s)) (η τ0 + d * τ') s0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  classical
  let l : Filter ℝ := 𝓝[≠] (0 : ℝ)
  let A : ℝ → ℝ := fun h => (F (s0 + h) (τ (s0 + h)) - F s0 (τ (s0 + h))) / h
  let B : ℝ → ℝ := fun h => (F s0 (τ (s0 + h)) - F s0 (τ s0)) / h
  have hshift : Tendsto (fun h : ℝ => s0 + h) l (𝓝 s0) := by
    have h1 : Tendsto (fun h : ℝ => s0 + h) (𝓝 (0 : ℝ)) (𝓝 s0) := by
      have hc : Tendsto (fun _ : ℝ => s0) (𝓝 (0 : ℝ)) (𝓝 s0) := tendsto_const_nhds
      simpa using hc.add tendsto_id
    exact h1.mono_left nhdsWithin_le_nhds
  have hτ_tend : Tendsto (fun h : ℝ => τ (s0 + h)) l (𝓝 τ0) := by
    have h := hτcont.tendsto.comp hshift
    simpa [Function.comp_def, hτ0] using h
  have hA_tend : Tendsto A l (𝓝 (η τ0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ1, hδ1pos, hδ1⟩ := huniform (ε / 2) (by positivity)
    have hev_h : ∀ᶠ h in l, h ≠ 0 ∧ |h| < δ1 := by
      have h0 : Tendsto (fun h : ℝ => h) l (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hball := h0.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ1pos)
      filter_upwards [self_mem_nhdsWithin, hball] with h hh hb
      have hhabs : |h| < δ1 := by
        simpa [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using hb
      exact ⟨hh, hhabs⟩
    have hev_t : ∀ᶠ h in l, |τ (s0 + h) - τ0| < ρ := by
      have hball := hτ_tend.eventually (Metric.ball_mem_nhds τ0 hρ)
      filter_upwards [hball] with h hh
      simpa [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using hh
    have hev_eta : ∀ᶠ h in l, |η (τ (s0 + h)) - η τ0| < ε / 2 := by
      have hcont := hηcont.tendsto.comp hτ_tend
      have hdist := (Metric.tendsto_nhds.mp hcont) (ε / 2) (by positivity)
      filter_upwards [hdist] with h hh
      simpa [Real.dist_eq] using hh
    filter_upwards [hev_h, hev_t, hev_eta] with h hhsmall htnear hηnear
    have hA_bound := hδ1 h hhsmall.1 hhsmall.2 (τ (s0 + h)) htnear
    have hdist : dist (A h) (η τ0) < ε := by
      rw [Real.dist_eq]
      have htri : |A h - η τ0| ≤ |A h - η (τ (s0 + h))| + |η (τ (s0 + h)) - η τ0| := by
        have := abs_add_le (A h - η (τ (s0 + h))) (η (τ (s0 + h)) - η τ0)
        convert this using 2 <;> ring
      linarith
    exact hdist
  have hq_tend : Tendsto (fun h : ℝ => h⁻¹ * (τ (s0 + h) - τ0)) l (𝓝 τ') := by
    have h := hτderiv.tendsto_slope_zero
    simpa [l, hτ0, smul_eq_mul] using h
  have hΔ_ne : ∀ᶠ h in l, τ (s0 + h) ≠ τ0 := by
    have hev : {0}ᶜ ∈ 𝓝 τ' := compl_singleton_mem_nhds hτ'
    have h1 : ∀ᶠ h in l, h⁻¹ * (τ (s0 + h) - τ0) ≠ 0 := by
      filter_upwards [hq_tend.eventually hev] with h hh
      simpa using hh
    filter_upwards [h1, self_mem_nhdsWithin] with h hh hhne
    intro hzero
    rw [show τ (s0 + h) - τ0 = 0 from sub_eq_zero.mpr hzero, mul_zero] at hh
    exact hh rfl
  have hslope_tend : Tendsto (fun h : ℝ => slope (F s0) τ0 (τ (s0 + h))) l (𝓝 d) := by
    have htend_ne : Tendsto (fun h : ℝ => τ (s0 + h)) l (𝓝[≠] τ0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hτ_tend, ?_⟩
      filter_upwards [hΔ_ne] with h hh
      simpa [Set.mem_compl_iff] using hh
    exact hFderiv.tendsto_slope.comp htend_ne
  have hB_tend : Tendsto B l (𝓝 (d * τ')) := by
    have hprod := hq_tend.mul hslope_tend
    have hprod' : Tendsto (fun h : ℝ =>
        (h⁻¹ * (τ (s0 + h) - τ0)) * slope (F s0) τ0 (τ (s0 + h))) l (𝓝 (τ' * d)) := hprod
    have hprod'' : Tendsto (fun h : ℝ =>
        (h⁻¹ * (τ (s0 + h) - τ0)) * slope (F s0) τ0 (τ (s0 + h))) l (𝓝 (d * τ')) := by
      simpa [mul_comm] using hprod'
    have hEq : B =ᶠ[l] fun h : ℝ =>
        (h⁻¹ * (τ (s0 + h) - τ0)) * slope (F s0) τ0 (τ (s0 + h)) := by
      filter_upwards [hΔ_ne, self_mem_nhdsWithin] with h hne hhne
      dsimp [B]
      rw [slope_def_field, hτ0]
      have hΔ : τ (s0 + h) - τ0 ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hhne, hΔ]
    exact hprod''.congr' hEq.symm
  have hsum := hA_tend.add hB_tend
  have hEqAB : (fun h : ℝ => h⁻¹ • (F (s0 + h) (τ (s0 + h)) - F s0 (τ s0))) =ᶠ[l]
      fun h : ℝ => A h + B h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    dsimp [A, B]
    have hτs : F s0 (τ s0) = F s0 τ0 := by rw [hτ0]
    rw [hτs]
    field_simp [hh]
    ring
  exact hsum.congr' hEqAB.symm

/-! ### 出口 `J` 的导数 -/

/-- `outletJ` 在出口参数 `s0` 处可微，导数等于 `exitB - exitF * exitEta`。 -/
theorem outletJ_hasDerivAt {g : ℝ → ℝ} (hg : HeatBudget g) {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    HasDerivAt (fun s => outletJ g s)
      (exitB g s0 - exitF g s0 * exitEta g s0) s0 := by
  classical
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hRval : R = 5 / 4 := rfl
  let T0 : ℝ := exitTime g s0
  have hT0pos : 0 < T0 := exitTime_pos_of_mem_Ioo hs0 hg
  have hT0ltTmax : T0 < Tmax := by
    have hle := FirstExitSolution.T_div_three_le hg (exitTime_exitState_spec hs0Icc hg)
    have hTmaxVal : Tmax = 3 / 4 := rfl
    rw [hTmaxVal]
    have hT0le : T0 ≤ 3 * (R - s0) := by linarith [hle]
    linarith [hT0le, hs0.1, hRval]
  let xstar : ℝ × ℝ := globalState g s0 T0
  have hspec0 := exitTime_exitState_spec hs0Icc hg
  have hEqStar : xstar = exitState g s0 T0 := by
    dsimp [xstar, T0]
    exact globalState_eq_exitState hs0Icc hg (exitTime g s0) ⟨le_of_lt hT0pos, le_rfl⟩
  have hxstar_r : xstar.1 = R := by
    rw [hEqStar]
    exact hspec0.r_exit
  have hJstar_gt : jOne < xstar.2 := by
    have hmono := globalSol_J_monotone hg
      (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
    have hT0mem : T0 ∈ Icc 0 Tmax := ⟨le_of_lt hT0pos, le_of_lt hT0ltTmax⟩
    have h0mem : (0 : ℝ) ∈ Icc 0 Tmax := ⟨le_rfl, le_of_lt Tmax_pos⟩
    have hle := hmono h0mem hT0mem (le_of_lt hT0pos)
    have h0eq : (globalState g s0 0).2 = jUp s0 := by rw [globalState_zero hs0Icc hg]
    have hle' : jUp s0 ≤ xstar.2 := by simpa [xstar, T0, h0eq] using hle
    have hJup_gt : jOne < jUp s0 := by
      have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
      have hlt := jUp_strictMonoOn h1 hs0Icc hs0.1
      rwa [jUp_one] at hlt
    linarith
  have hJstar_c : xstar.2 < cSplit := by
    have hb := (postshock_bounds (exitSolution_postshock hs0Icc hg) T0
      ⟨le_of_lt hT0pos, le_rfl⟩).2.1
    have h2 : xstar.2 = (exitState g s0 T0).2 := by rw [hEqStar]
    have h343 : (343 / 100 : ℝ) < cSplit := by norm_num [cSplit]
    rw [h2]
    linarith
  let a : ℝ := min (1 / 4) (min ((xstar.2 - jOne) / 2) ((cSplit - xstar.2) / 2))
  have hapos : 0 < a := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have ha_le_q : a ≤ 1 / 4 := min_le_left _ _
  have ha_le_Jlo : a ≤ (xstar.2 - jOne) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ha_le_Jhi : a ≤ (cSplit - xstar.2) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let aN : ℝ≥0 := NNReal.mk a hapos.le
  let rN : ℝ≥0 := NNReal.mk (a / 2) (by linarith [hapos])
  let LN : ℝ≥0 := NNReal.mk 100 (by norm_num)
  let E : ℝ := min (a / 200) ((Tmax - T0) / 2)
  have hEpos : 0 < E := lt_min (by positivity) (by linarith [hT0ltTmax])
  have hE_le_a : 100 * E ≤ a / 2 := by
    have hE : E ≤ a / 200 := min_le_left _ _
    linarith
  have hE_le_Tmax : E ≤ (Tmax - T0) / 2 := min_le_right _ _
  let δ : ℝ := min (min (E / 4) (T0 / 2)) (a / 400)
  have hδpos : 0 < δ := by
    dsimp [δ]
    refine lt_min (lt_min ?_ ?_) ?_
    · linarith [hEpos]
    · linarith [hT0pos]
    · positivity
  have hδ_E4 : δ ≤ E / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_T02 : δ ≤ T0 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_a400 : δ ≤ a / 400 := min_le_right _ _
  let t0 : ℝ := T0 - δ
  have ht0pos : 0 < t0 := by dsimp [t0]; linarith
  have ht0_lt_T0 : t0 < T0 := by dsimp [t0]; linarith [hδpos]
  have hT0_lt_t0E : T0 < t0 + E := by dsimp [t0]; linarith
  have ht0E_le_Tmax : t0 + E ≤ Tmax := by dsimp [t0]; linarith [hδpos, hE_le_Tmax]
  have hT0_sub_t0 : T0 - t0 = δ := by dsimp [t0]; ring
  have hsubIcc : Icc t0 (t0 + E) ⊆ Icc 0 Tmax := by
    intro t ht
    exact ⟨le_trans (le_of_lt ht0pos) ht.1, le_trans ht.2 ht0E_le_Tmax⟩
  have ht0_Icc_Tmax : t0 ∈ Icc 0 Tmax :=
    ⟨le_of_lt ht0pos, le_trans (le_of_lt ht0_lt_T0) (le_of_lt hT0ltTmax)⟩
  have hT0_Icc_Tmax : T0 ∈ Icc 0 Tmax := ⟨le_of_lt hT0pos, le_of_lt hT0ltTmax⟩
  have hball_box : ∀ z ∈ Metric.closedBall xstar a,
      z.1 ∈ Icc (1 : ℝ) 2 ∧ z.2 ∈ Icc jOne cSplit := by
    intro z hz
    have hzn : ‖z - xstar‖ ≤ a := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hcr : |z.1 - xstar.1| ≤ a := le_trans (abs_fst_sub_le_norm z xstar) hzn
    have hcJ : |z.2 - xstar.2| ≤ a := le_trans (abs_snd_sub_le_norm z xstar) hzn
    have h1 := abs_le.mp hcr
    have h2 := abs_le.mp hcJ
    have hxr : xstar.1 = R := hxstar_r
    constructor
    · constructor <;> linarith [h1.1, h1.2, hRval, ha_le_q]
    · constructor <;> linarith [h2.1, h2.2, ha_le_Jlo, ha_le_Jhi]
  obtain ⟨M, L, hL, hMbound, hLipJac⟩ := flowJac_bounds
  have hballM : ∀ t ∈ Icc t0 (t0 + E), ∀ y ∈ Metric.closedBall xstar a,
      ‖fderiv ℝ (odeVec g t) y‖ ≤ (M : ℝ) := by
    intro t ht y hy
    have htmax := hsubIcc ht
    have hybox := hball_box y hy
    have hyJbox : y.2 ∈ Jbox :=
      ⟨hybox.2.1, le_trans hybox.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
    have hH : Hfun g t ∈ Hbox := Hfun_bounds hg htmax.1
    have hrad := radicand_pos_of_mem_Jbox hyJbox hH
    have hode := odeVec_hasFDerivAt (g := g) (t := t) (r := y.1) (J := y.2)
      (by linarith [hybox.1.1]) hrad
    rw [hode.fderiv]
    have hpK3 : (y.1, y.2, Hfun g t) ∈ flowBox3K := by
      refine ⟨⟨by linarith [hybox.1.1], by linarith [hybox.1.2]⟩,
        ⟨hybox.2.1, hybox.2.2⟩, hH⟩
    have hp := partialJac3_eq (flowBox3K_subset_flowDomain3 hpK3)
    rw [show flowJac y.1 y.2 (Hfun g t) = partialJac3 (y.1, y.2, Hfun g t) from hp.symm]
    exact hMbound _ hpK3
  have hPL : IsPicardLindelof (fun t z => odeVec g t z)
      (⟨t0, le_rfl, by linarith [hEpos]⟩ : Icc t0 (t0 + E)) xstar aN rN LN M := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      have htIcc : t ∈ Icc t0 (t0 + E) := ht
      have hball_eq : Metric.closedBall xstar (aN : ℝ) = Metric.closedBall xstar a := by
        simp [aN]
      rw [hball_eq]
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      have hdiff : ∀ y ∈ Metric.closedBall xstar a, DifferentiableAt ℝ (odeVec g t) y := by
        intro y hy
        have hybox := hball_box y hy
        have hyJbox : y.2 ∈ Jbox :=
          ⟨hybox.2.1, le_trans hybox.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
        have hH : Hfun g t ∈ Hbox := Hfun_bounds hg (hsubIcc htIcc).1
        have hrad := radicand_pos_of_mem_Jbox hyJbox hH
        exact (odeVec_hasFDerivAt (by linarith [hybox.1.1]) hrad).differentiableAt
      have hbound : ∀ y ∈ Metric.closedBall xstar a,
          ‖fderiv ℝ (odeVec g t) y‖ ≤ (M : ℝ) :=
        fun y hy => hballM t htIcc y hy
      have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
        (convex_closedBall xstar a) hw hz
      simpa [dist_eq_norm] using hmean
    · intro x hx
      have hx' : x ∈ Metric.closedBall xstar a := by simpa [aN] using hx
      have hxbox := hball_box x hx'
      have hxJbox : x.2 ∈ Jbox :=
        ⟨hxbox.2.1, le_trans hxbox.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
      exact odeVec_continuousOn_fixed hg hxJbox hsubIcc
    · intro t ht x hx
      have htmax := hsubIcc ht
      have hx' : x ∈ Metric.closedBall xstar a := by simpa [aN] using hx
      have hxbox := hball_box x hx'
      have hH : Hfun g t ∈ Hbox := Hfun_bounds hg htmax.1
      have h := odeVec_norm_le_of_box (g := g) (t := t) (r := x.1) (J := x.2)
        (by linarith [hxbox.1.1]) hxbox.2.1 hxbox.2.2 hH
      simpa [LN] using h
    · have hmax : max ((t0 + E) - t0) (t0 - t0) = E := by
        rw [show (t0 + E) - t0 = E by ring, show t0 - t0 = 0 by ring,
          max_eq_left (le_of_lt hEpos)]
      rw [hmax]
      have hle : rN ≤ aN := by
        rw [← NNReal.coe_le_coe]
        simp [aN, rN]
        linarith [hapos]
      have hrhs : ((aN - rN : ℝ≥0) : ℝ) = a / 2 := by
        rw [NNReal.coe_sub hle]
        simp [aN, rN]
        ring
      rw [← NNReal.coe_sub hle, hrhs]
      simpa [LN] using hE_le_a
  -- 初值点 `globalState g s0 t0` 到 `xstar` 的距离
  have hdist_s0star : dist (globalState g s0 t0) xstar ≤ 23 * δ := by
    have hf : ∀ x ∈ Icc t0 T0,
        HasDerivWithinAt (globalState g s0) (globalVec g x (globalState g s0 x))
          (Icc t0 T0) x := by
      intro x hx
      have hxmax : x ∈ Icc 0 Tmax :=
        ⟨le_trans (le_of_lt ht0pos) hx.1, le_trans hx.2 (le_of_lt hT0ltTmax)⟩
      exact (globalState_hasDerivWithinAt hs0Icc hg hxmax).mono
        (fun y hy => ⟨le_trans (le_of_lt ht0pos) hy.1,
          le_trans hy.2 (le_of_lt hT0ltTmax)⟩)
    have hb : ∀ x ∈ Ico t0 T0, ‖globalVec g x (globalState g s0 x)‖ ≤ 23 := by
      intro x hx
      have hxmax : x ∈ Icc 0 Tmax :=
        ⟨le_trans (le_of_lt ht0pos) hx.1, le_trans (le_of_lt hx.2) (le_of_lt hT0ltTmax)⟩
      exact globalVec_norm_le hg hxmax _
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := globalState g s0) (f' := fun x => globalVec g x (globalState g s0 x))
      (a := t0) (b := T0) (C := 23) hf hb T0 ⟨le_of_lt ht0_lt_T0, le_rfl⟩
    have h' : ‖xstar - globalState g s0 t0‖ ≤ 23 * δ := by
      have hxx : xstar = globalState g s0 T0 := rfl
      rw [hxx]
      simpa [hT0_sub_t0] using h
    rw [dist_eq_norm, norm_sub_rev]
    exact h'
  -- 初值点关于 `s` 的连续性
  have hjcont : ContinuousAt jUp s0 :=
    (jUp_continuousOn.continuousWithinAt hs0Icc).continuousAt (Icc_mem_nhds hs0.1 hs0.2)
  have hφcont : ContinuousAt (fun s : ℝ => ((s, jUp s) : ℝ × ℝ)) s0 :=
    continuousAt_id.prodMk hjcont
  have hdistφ_tend : Tendsto (fun s : ℝ => dist ((s, jUp s) : ℝ × ℝ)
      ((s0, jUp s0) : ℝ × ℝ)) (𝓝 s0) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => ((s0, jUp s0) : ℝ × ℝ))
        (𝓝 s0) (𝓝 ((s0, jUp s0) : ℝ × ℝ)) := tendsto_const_nhds
    have h := Filter.Tendsto.dist hφcont.tendsto hconst
    simpa using h
  have hgstate_tend : Tendsto (fun s : ℝ => dist (globalState g s t0) (globalState g s0 t0))
      (𝓝 s0) (𝓝 0) := by
    have hbound_tend : Tendsto (fun s : ℝ => dist ((s, jUp s) : ℝ × ℝ)
        ((s0, jUp s0) : ℝ × ℝ) * Real.exp ((globalLip : ℝ) * Tmax)) (𝓝 s0) (𝓝 0) := by
      simpa using hdistφ_tend.mul_const (Real.exp ((globalLip : ℝ) * Tmax))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend ?_ ?_
    · filter_upwards with s
      exact dist_nonneg
    · filter_upwards [Ioo_mem_nhds hs0.1 hs0.2] with s hs
      exact globalState_dist_le (g := g) (hg := hg) ⟨le_of_lt hs.1, le_of_lt hs.2⟩ hs0Icc t0
        ⟨le_of_lt ht0pos,
          le_trans (le_of_lt ht0_lt_T0) (le_of_lt hT0ltTmax)⟩
  have hev_close : ∀ᶠ s in 𝓝 s0,
      dist (globalState g s t0) (globalState g s0 t0) < a / 4 :=
    hgstate_tend.eventually (Iio_mem_nhds (by linarith [hapos]))
  rw [Metric.eventually_nhds_iff] at hev_close
  obtain ⟨δc, hδcpos, hδc⟩ := hev_close
  let δs2 : ℝ := min (min ((s0 - 1) / 2) ((R - s0) / 2)) δc
  have hδs2pos : 0 < δs2 := by
    dsimp [δs2]
    refine lt_min (lt_min ?_ ?_) hδcpos
    · linarith [hs0.1]
    · linarith [hs0.2]
  have hδs2_s : δs2 ≤ (s0 - 1) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδs2_R : δs2 ≤ (R - s0) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδs2_c : δs2 ≤ δc := min_le_right _ _
  have h_mem_Ioo : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2), s ∈ Ioo (1 : ℝ) R := by
    intro s hs
    have hhlt : |s - s0| < δs2 := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have h1 : |s - s0| < (s0 - 1) / 2 := lt_of_lt_of_le hhlt hδs2_s
    have h2 : |s - s0| < (R - s0) / 2 := lt_of_lt_of_le hhlt hδs2_R
    have hlow : s > (s0 + 1) / 2 := by
      have := (abs_lt.mp h1).1
      linarith
    have hhigh : s < (R + s0) / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    constructor <;> linarith [hs0.1, hs0.2]
  have hdist_init_s : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      dist (globalState g s t0) (globalState g s0 t0) < a / 4 := by
    intro s hs
    have hhlt : |s - s0| < δs2 := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hlt : dist s s0 < δc := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le hhlt hδs2_c
    exact hδc hlt
  have hzstar_bound : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      dist (globalState g s t0) xstar < a / 2 := by
    intro s hs
    have h1 := hdist_init_s s hs
    have h2 : dist (globalState g s0 t0) xstar < a / 4 := by
      have hlt : 23 * δ < a / 4 := by
        have hle : 23 * δ ≤ 23 * (a / 400) := by gcongr
        nlinarith [hapos]
      linarith [hdist_s0star]
    have htri := dist_triangle (globalState g s t0) (globalState g s0 t0) xstar
    linarith
  have hexist : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      ∃ α : ℝ → ℝ × ℝ,
        α t0 = globalState g s t0 ∧
        (∀ t ∈ Icc t0 (t0 + E),
          HasDerivWithinAt α (odeVec g t (α t)) (Icc t0 (t0 + E)) t) ∧
        (∀ t ∈ Icc t0 (t0 + E), α t ∈ Metric.closedBall xstar a) := by
    intro s hs
    have hz : globalState g s t0 ∈ Metric.closedBall xstar (rN : ℝ) := by
      rw [Metric.mem_closedBall]
      have hrN : (rN : ℝ) = a / 2 := by simp [rN]
      rw [hrN]
      exact le_of_lt (hzstar_bound s hs)
    exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt_mem hPL hz
  let X : ℝ → ℝ → ℝ × ℝ := fun s τ =>
    if hs : s ∈ Ioo (s0 - δs2) (s0 + δs2) then
      Classical.choose (hexist s hs) (t0 + τ)
    else xstar
  have hX_eq_choose : ∀ s (hs : s ∈ Ioo (s0 - δs2) (s0 + δs2)) (τ : ℝ),
      X s τ = Classical.choose (hexist s hs) (t0 + τ) := by
    intro s hs τ
    dsimp [X]
    rw [dif_pos hs]
  have hX0 : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      X s 0 = globalState g s t0 := by
    intro s hs
    have hspecs := Classical.choose_spec (hexist s hs)
    rw [hX_eq_choose s hs 0]
    simpa using hspecs.1
  have hXode : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2), ∀ τ ∈ Icc 0 E,
      HasDerivWithinAt (X s) (odeVec g (t0 + τ) (X s τ)) (Icc 0 E) τ := by
    intro s hs τ hτ
    let shift : ℝ → ℝ := fun u => t0 + u
    have hspecs := Classical.choose_spec (hexist s hs)
    have hder := hspecs.2.1 (t0 + τ)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hfun : X s = Classical.choose (hexist s hs) ∘ shift := by
      funext u
      dsimp [shift]
      exact hX_eq_choose s hs u
    rw [hfun]
    have hgder : HasDerivWithinAt shift 1 (Icc 0 E) τ := by
      simpa [shift] using ((hasDerivAt_id τ).const_add t0).hasDerivWithinAt
    have hmaps : MapsTo shift (Icc 0 E) (Icc t0 (t0 + E)) := by
      intro u hu
      exact ⟨by dsimp [shift]; linarith [hu.1], by dsimp [shift]; linarith [hu.2]⟩
    have hF1 : HasFDerivWithinAt (Classical.choose (hexist s hs))
        (ContinuousLinearMap.toSpanSingleton ℝ
          (odeVec g (t0 + τ) (Classical.choose (hexist s hs) (t0 + τ))))
        (Icc t0 (t0 + E)) (t0 + τ) := hder.hasFDerivWithinAt
    have hF2 : HasFDerivWithinAt shift
        (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) (Icc 0 E) τ :=
      hgder.hasFDerivWithinAt
    have hcomp := hF1.comp τ hF2 hmaps
    have hcompD : HasDerivWithinAt
        (Classical.choose (hexist s hs) ∘ shift)
        (odeVec g (t0 + τ) (Classical.choose (hexist s hs) (t0 + τ)))
        (Icc 0 E) τ := by
      have h := hcomp.hasDerivWithinAt
      simpa [ContinuousLinearMap.comp_apply] using h
    exact hcompD
  have hXmem : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2), ∀ τ ∈ Icc 0 E,
      X s τ ∈ Metric.closedBall xstar a := by
    intro s hs τ hτ
    have hspecs := Classical.choose_spec (hexist s hs)
    rw [hX_eq_choose s hs τ]
    exact hspecs.2.2 (t0 + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let gField : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun τ z => odeVec g (t0 + τ) z
  have hgField_deriv : ∀ τ ∈ Icc 0 E, ∀ z ∈ Metric.closedBall xstar a,
      HasFDerivAt (gField τ) (flowJac z.1 z.2 (Hfun g (t0 + τ))) z := by
    intro τ hτ z hz
    have htmax : t0 + τ ∈ Icc 0 Tmax := hsubIcc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hzbox := hball_box z hz
    have hzJbox : z.2 ∈ Jbox :=
      ⟨hzbox.2.1, le_trans hzbox.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
    have hH : Hfun g (t0 + τ) ∈ Hbox := Hfun_bounds hg htmax.1
    have hrad := radicand_pos_of_mem_Jbox hzJbox hH
    exact odeVec_hasFDerivAt (by linarith [hzbox.1.1]) hrad
  have hgField_diff : ∀ τ ∈ Icc 0 E, ∀ z ∈ Metric.closedBall xstar a,
      DifferentiableAt ℝ (gField τ) z := by
    intro τ hτ z hz
    exact (hgField_deriv τ hτ z hz).differentiableAt
  have hgField_bound : ∀ τ ∈ Icc 0 E, ∀ z ∈ Metric.closedBall xstar a,
      ‖fderiv ℝ (gField τ) z‖ ≤ (M : ℝ) := by
    intro τ hτ z hz
    change ‖fderiv ℝ (odeVec g (t0 + τ)) z‖ ≤ (M : ℝ)
    exact hballM (t0 + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ z hz
  have hgField_lip : ∀ τ ∈ Icc 0 E, ∀ z ∈ Metric.closedBall xstar a,
      ∀ w ∈ Metric.closedBall xstar a,
        ‖fderiv ℝ (gField τ) z - fderiv ℝ (gField τ) w‖ ≤ L * ‖z - w‖ := by
    intro τ hτ z hz w hw
    have htmax : t0 + τ ∈ Icc 0 Tmax := hsubIcc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hzbox := hball_box z hz
    have hwbox := hball_box w hw
    have hfd_z := (hgField_deriv τ hτ z hz).fderiv
    have hfd_w := (hgField_deriv τ hτ w hw).fderiv
    have hpK3 : (z.1, z.2, Hfun g (t0 + τ)) ∈ flowBox3K := by
      refine ⟨⟨by linarith [hzbox.1.1], by linarith [hzbox.1.2]⟩,
        ⟨hzbox.2.1, hzbox.2.2⟩, Hfun_bounds hg htmax.1⟩
    have hqK3 : (w.1, w.2, Hfun g (t0 + τ)) ∈ flowBox3K := by
      refine ⟨⟨by linarith [hwbox.1.1], by linarith [hwbox.1.2]⟩,
        ⟨hwbox.2.1, hwbox.2.2⟩, Hfun_bounds hg htmax.1⟩
    have hp := partialJac3_eq (flowBox3K_subset_flowDomain3 hpK3)
    have hq := partialJac3_eq (flowBox3K_subset_flowDomain3 hqK3)
    rw [hfd_z, hfd_w, ← hp, ← hq]
    have h := hLipJac (z.1, z.2, Hfun g (t0 + τ)) hpK3
      (w.1, w.2, Hfun g (t0 + τ)) hqK3
    have hzw : ‖z - w‖ = max |z.1 - w.1| |z.2 - w.2| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    simpa [hzw] using h
  have hφloc : HasDerivAt (fun s => globalState g s t0)
      (paramEta g s0 t0, paramB g s0 t0) s0 := by
    have h1 := globalState_hasDerivAt_fst hs0 hg (le_of_lt ht0pos) ht0_lt_T0
    have h2 := globalState_hasDerivAt_snd hs0 hg (le_of_lt ht0pos) ht0_lt_T0
    have hprod := h1.prodMk h2
    simpa using hprod
  obtain ⟨Y, hY0, hYcont, hYsderiv, hYode, hYunif⟩ :=
    exists_uniform_variational_derivative
      (f := gField) (x := X) (φ := fun s => globalState g s t0)
      (v0 := (paramEta g s0 t0, paramB g s0 t0)) (s0 := s0) (T := E)
      (δ := δs2) (K := Metric.closedBall xstar a)
      M L hL hδs2pos (le_of_lt hEpos) (convex_closedBall xstar a)
      hX0 hXode hXmem hφloc hgField_diff hgField_bound hgField_lip
  let τ0 : ℝ := T0 - t0
  have hτ0_eq : τ0 = δ := hT0_sub_t0
  have hτ0_pos : 0 < τ0 := by rw [hτ0_eq]; exact hδpos
  have hτ0_lt_E : τ0 < E := by
    rw [hτ0_eq]; linarith [hδ_E4, hEpos, hδpos]
  have hτ0_mem : τ0 ∈ Icc 0 E := ⟨le_of_lt hτ0_pos, le_of_lt hτ0_lt_E⟩
  -- 在出口附近 `odeVec` 的解与全局解一致
  let Kbox : Set (ℝ × ℝ) := Icc (1 : ℝ) 2 ×ˢ Icc jOne cSplit
  have hKbox_fderiv : ∀ t ∈ Icc t0 (t0 + E), ∀ y ∈ Kbox,
      DifferentiableAt ℝ (odeVec g t) y ∧ ‖fderiv ℝ (odeVec g t) y‖ ≤ (M : ℝ) := by
    intro t ht y hy
    have htmax := hsubIcc ht
    have hyJbox : y.2 ∈ Jbox :=
      ⟨hy.2.1, le_trans hy.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
    have hH : Hfun g t ∈ Hbox := Hfun_bounds hg htmax.1
    have hrad := radicand_pos_of_mem_Jbox hyJbox hH
    have hode := odeVec_hasFDerivAt (g := g) (t := t) (r := y.1) (J := y.2)
      (by linarith [hy.1.1]) hrad
    refine ⟨hode.differentiableAt, ?_⟩
    rw [hode.fderiv]
    have hpK3 : (y.1, y.2, Hfun g t) ∈ flowBox3K := by
      refine ⟨⟨by linarith [hy.1.1], hy.1.2⟩, ⟨hy.2.1, hy.2.2⟩, hH⟩
    have hp := partialJac3_eq (flowBox3K_subset_flowDomain3 hpK3)
    rw [show flowJac y.1 y.2 (Hfun g t) = partialJac3 (y.1, y.2, Hfun g t) from hp.symm]
    exact hMbound _ hpK3
  have hLipK : ∀ t ∈ Icc t0 (t0 + E),
      LipschitzOnWith M (odeVec g t) Kbox := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have hdiff : ∀ y ∈ Kbox, DifferentiableAt ℝ (odeVec g t) y :=
      fun y hy => (hKbox_fderiv t ht y hy).1
    have hbound : ∀ y ∈ Kbox, ‖fderiv ℝ (odeVec g t) y‖ ≤ (M : ℝ) :=
      fun y hy => (hKbox_fderiv t ht y hy).2
    have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
      ((convex_Icc (1 : ℝ) 2).prod (convex_Icc jOne cSplit)) hw hz
    simpa [dist_eq_norm] using hmean
  have hX_eq_global : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      ∀ τ ∈ Icc 0 E, t0 + τ ≤ exitTime g s →
        X s τ = globalState g s (t0 + τ) := by
    intro s hs τ hτ hle
    have hsIoo := h_mem_Ioo s hs
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    have hspec := exitTime_exitState_spec hsIcc hg
    have hx1cont : ContinuousOn (fun u => X s u) (Icc 0 τ) := by
      intro u hu
      have huE : u ∈ Icc 0 E := ⟨hu.1, le_trans hu.2 hτ.2⟩
      exact ((hXode s hs u huE).continuousWithinAt).mono
        (fun v hv => ⟨hv.1, le_trans hv.2 hτ.2⟩)
    have hx1ode : ∀ u ∈ Ico (0 : ℝ) τ,
        HasDerivWithinAt (fun u => X s u) (odeVec g (t0 + u) (X s u))
          (Ici u) u := by
      intro u hu
      have huE : u ∈ Icc 0 E := ⟨hu.1, le_trans (le_of_lt hu.2) hτ.2⟩
      have huElt : u < E := lt_of_lt_of_le hu.2 hτ.2
      have hmem : Icc 0 E ∈ 𝓝[Ici u] u := by
        have h1 : Icc u E ∈ 𝓝[Ici u] u :=
          Icc_mem_nhdsGE_of_mem ⟨le_rfl, huElt⟩
        refine mem_of_superset h1 ?_
        intro v hv
        exact ⟨le_trans hu.1 hv.1, hv.2⟩
      exact (hXode s hs u huE).mono_of_mem_nhdsWithin hmem
    have hx1K : ∀ u ∈ Ico (0 : ℝ) τ, X s u ∈ Kbox := by
      intro u hu
      have huE : u ∈ Icc 0 E := ⟨hu.1, le_trans (le_of_lt hu.2) hτ.2⟩
      exact hball_box (X s u) (hXmem s hs u huE)
    have hx2cont : ContinuousOn (fun u => globalState g s (t0 + u)) (Icc 0 τ) := by
      have hshift : ContinuousOn (fun u : ℝ => t0 + u) (Icc 0 τ) :=
        continuousOn_const.add continuousOn_id
      have hmaps : MapsTo (fun u : ℝ => t0 + u) (Icc 0 τ) (Icc 0 Tmax) := by
        intro u hu
        refine hsubIcc ⟨by linarith [hu.1], by linarith [hu.2, hτ.2]⟩
      have hcomp := (globalState_continuousOn hsIcc hg).comp hshift hmaps
      simpa [Function.comp_def] using hcomp
    have hx2ode : ∀ u ∈ Ico (0 : ℝ) τ,
        HasDerivWithinAt (fun u => globalState g s (t0 + u))
          (odeVec g (t0 + u) (globalState g s (t0 + u))) (Ici u) u := by
      intro u hu
      have htIoo : t0 + u ∈ Ioo 0 (exitTime g s) := by
        refine ⟨by linarith [ht0pos, hu.1], by linarith [hle, hu.2]⟩
      have heq : globalState g s =ᶠ[𝓝 (t0 + u)] exitState g s := by
        filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with v hv
        exact globalState_eq_exitState hsIcc hg v ⟨le_of_lt hv.1, le_of_lt hv.2⟩
      have hder_at : HasDerivAt (globalState g s)
          (odeVec g (t0 + u) (globalState g s (t0 + u))) (t0 + u) := by
        have h := (hspec.ode (t0 + u) htIoo).congr_of_eventuallyEq heq
        have hpt : exitState g s (t0 + u) = globalState g s (t0 + u) :=
          heq.self_of_nhds.symm
        rwa [hpt] at h
      have hshift : HasDerivAt (fun u : ℝ => t0 + u) 1 u := by
        simpa using (hasDerivAt_id u).const_add t0
      have hF1 := hder_at.hasFDerivAt
      have hF2 : HasFDerivAt (fun u : ℝ => t0 + u)
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) u := hshift.hasFDerivAt
      have hcomp := hF1.comp u hF2
      have hcompD : HasDerivAt (fun u => globalState g s (t0 + u))
          (odeVec g (t0 + u) (globalState g s (t0 + u))) u := by
        have h := hcomp.hasDerivAt
        simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using h
      exact hcompD.hasDerivWithinAt
    have hx2K : ∀ u ∈ Ico (0 : ℝ) τ,
        globalState g s (t0 + u) ∈ Kbox := by
      intro u hu
      have htmem : t0 + u ∈ Icc 0 (exitTime g s) :=
        ⟨by linarith [ht0pos, hu.1], by linarith [hle, hu.2]⟩
      have hEqv := globalState_eq_exitState hsIcc hg (t0 + u) htmem
      have hr := hspec.r_range (t0 + u) htmem
      have hpost := postshock_bounds (exitSolution_postshock hsIcc hg) (t0 + u) htmem
      have hcs : (343 / 100 : ℝ) < cSplit := by norm_num [cSplit]
      constructor
      · constructor
        · rw [hEqv]; exact hr.1
        · rw [hEqv]; exact le_trans hr.2 (by norm_num [R])
      · constructor
        · rw [hEqv]; exact hpost.1
        · rw [hEqv]; exact le_of_lt (lt_trans hpost.2.1 hcs)
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun u z => odeVec g (t0 + u) z) (s := fun _ => Kbox) (K := M)
      (a := 0) (b := τ) (f := fun u => X s u)
      (g := fun u => globalState g s (t0 + u))
      (fun u hu => hLipK (t0 + u) ⟨by linarith [hu.1], by linarith [hu.2, hτ.2]⟩)
      hx1cont hx1ode hx1K hx2cont hx2ode hx2K (by simpa using hX0 s hs)
    exact huniq ⟨hτ.1, le_rfl⟩
  have hs0_mem2 : s0 ∈ Ioo (s0 - δs2) (s0 + δs2) :=
    ⟨by linarith [hδs2pos], by linarith [hδs2pos]⟩
  -- `paramEta`、`paramB` 在 `(t0,T0)` 上由局部变分轨道 `Y` 给出
  have hparam_eq : ∀ t ∈ Ioo t0 T0,
      paramEta g s0 t = (Y (t - t0)).1 ∧ paramB g s0 t = (Y (t - t0)).2 := by
    intro t ht
    have htpos : 0 < t := lt_trans ht0pos ht.1
    have htT0 : t < exitTime g s0 := ht.2
    have hder_fst := globalState_hasDerivAt_fst hs0 hg (le_of_lt htpos) htT0
    have hrlt : (globalState g s0 t).1 < R := by
      have heq := globalState_eq_exitState hs0Icc hg t
        ⟨le_of_lt htpos, le_of_lt htT0⟩
      rw [heq]
      exact exitState_r_before hs0Icc hg (le_of_lt htpos) htT0
    have hev_lt : ∀ᶠ s in 𝓝 s0, (globalState g s t).1 < R :=
      hder_fst.continuousAt.eventually (Iio_mem_nhds hrlt)
    have hev_I : ∀ᶠ s in 𝓝 s0, s ∈ Ioo (s0 - δs2) (s0 + δs2) :=
      Ioo_mem_nhds (by linarith [hδs2pos]) (by linarith [hδs2pos])
    have hev_eq : (fun s => X s (t - t0)) =ᶠ[𝓝 s0]
        (fun s => globalState g s t) := by
      filter_upwards [hev_I, hev_lt] with s hs hsr
      have hsIoo := h_mem_Ioo s hs
      have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
      have hts : t < exitTime g s := by
        by_contra hle
        push_neg at hle
        have hmono := globalSol_r_monotone hg
          (fun τ hτ => globalState_hasDerivWithinAt hsIcc hg hτ)
          (globalState_zero hsIcc hg) hsIcc
        have hspec := exitTime_exitState_spec hsIcc hg
        have hTle := FirstExitSolution.T_le_Tmax hg hspec
        have hTmem : exitTime g s ∈ Icc 0 Tmax := ⟨hspec.T_nonneg, hTle⟩
        have htmem : t ∈ Icc 0 Tmax :=
          ⟨le_of_lt htpos, by linarith [ht.2, hT0ltTmax]⟩
        have hle' := hmono hTmem htmem hle
        have hR : (globalState g s (exitTime g s)).1 = R := by
          have heq := globalState_eq_exitState hsIcc hg (exitTime g s)
            ⟨hspec.T_nonneg, le_rfl⟩
          rw [heq]
          exact exitState_r_exit hsIcc hg
        linarith [hle', hR, hsr]
      have htδ : t - t0 < τ0 := by
        rw [hτ0_eq]
        linarith [ht.2, hT0_sub_t0]
      have hτIcc : t - t0 ∈ Icc 0 E :=
        ⟨by linarith [ht.1], le_of_lt (lt_trans htδ hτ0_lt_E)⟩
      have hcond : t0 + (t - t0) ≤ exitTime g s := by
        rw [show t0 + (t - t0) = t by ring]
        exact le_of_lt hts
      have hx := hX_eq_global s hs (t - t0) hτIcc hcond
      rwa [show t0 + (t - t0) = t by ring] at hx
    have htδ : t - t0 < τ0 := by
      rw [hτ0_eq]
      linarith [ht.2, hT0_sub_t0]
    have hYsd := hYsderiv (t - t0)
      ⟨by linarith [ht.1], le_of_lt (lt_trans htδ hτ0_lt_E)⟩
    have hpair_deriv : HasDerivAt (fun s => globalState g s t) (Y (t - t0)) s0 :=
      hYsd.congr_of_eventuallyEq hev_eq.symm
    constructor
    · have hgd : HasDerivAt (fun s => (globalState g s t).1) (Y (t - t0)).1 s0 := by
        simpa using hpair_deriv.hasFDerivAt.fst.hasDerivAt
      exact (hgd.unique (globalState_hasDerivAt_fst hs0 hg (le_of_lt htpos) htT0)).symm
    · have hgd : HasDerivAt (fun s => (globalState g s t).2) (Y (t - t0)).2 s0 := by
        simpa using hpair_deriv.hasFDerivAt.snd.hasDerivAt
      exact (hgd.unique (globalState_hasDerivAt_snd hs0 hg (le_of_lt htpos) htT0)).symm
  -- `Y τ0` 的第二个分量等于 `exitB`
  have hlim_paramB : Tendsto (paramB g s0) (𝓝[<] T0) (𝓝 ((Y τ0).2)) := by
    have hmem : Icc (0 : ℝ) E ∈ 𝓝 (T0 - t0) := by
      have hEq : T0 - t0 = τ0 := rfl
      rw [hEq]
      exact Icc_mem_nhds hτ0_pos hτ0_lt_E
    have hYat : ContinuousAt Y (T0 - t0) := hYcont.continuousAt hmem
    have hsub : ContinuousAt (fun t : ℝ => t - t0) T0 :=
      continuousAt_id.sub_const t0
    have hcontAt : ContinuousAt (fun t : ℝ => (Y (t - t0)).2) T0 :=
      hYat.snd.comp (f := fun t : ℝ => t - t0) (x := T0) hsub
    have hYlim : Tendsto (fun t : ℝ => (Y (t - t0)).2) (𝓝[<] T0)
        (𝓝 ((Y τ0).2)) := by
      simpa [τ0] using hcontAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hYlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht0_lt_T0] with t ht
    exact (hparam_eq t ht).2.symm
  have hYτ0_eq_exitB : (Y τ0).2 = exitB g s0 :=
    tendsto_nhds_unique hlim_paramB (paramB_tendsto_exitB hs0 hg)
  -- `t0 + τ0 = T0` 且 `X s0 τ0 = xstar`
  have hX_s0_τ0 : X s0 τ0 = xstar := by
    have hcond : t0 + τ0 ≤ exitTime g s0 := by
      rw [show t0 + τ0 = T0 by dsimp [τ0]; ring]
    have hxeq := hX_eq_global s0 hs0_mem2 τ0 hτ0_mem hcond
    rw [hxeq, show t0 + τ0 = T0 by dsimp [τ0]; ring]
  -- `X s0` 的第二个分量在 `τ0` 的导数
  have hFderiv2 : HasDerivAt (fun τ => (X s0 τ).2) (odeVec g T0 xstar).2 τ0 := by
    have hode := (hXode s0 hs0_mem2 τ0 hτ0_mem).hasDerivAt
      (Icc_mem_nhds hτ0_pos hτ0_lt_E)
    have hsnd : HasDerivAt (fun τ => (X s0 τ).2)
        ((odeVec g (t0 + τ0) (X s0 τ0)).2) τ0 := by
      simpa using hode.hasFDerivAt.snd.hasDerivAt
    have ht : t0 + τ0 = T0 := by dsimp [τ0]; ring
    rwa [hX_s0_τ0, ht] at hsnd
  -- 出口处 `odeVec` 的第二个分量等于 `outletU * exitF`
  have hF2 : (odeVec g T0 xstar).2 = outletU g s0 * exitF g s0 := by
    have hJ : outletJ g s0 = xstar.2 := by
      have h := (congrArg Prod.snd hEqStar).symm
      simpa [outletJ, outletState, outletTime, T0] using h
    have hH : outletH g s0 = Hfun g T0 := by
      simp [outletH, outletTime, T0]
    have hxr : xstar.1 = R := hxstar_r
    rw [odeVec_snd, exitF, outletW]
    rw [← hJ, ← hH]
    simp only [outletU]
    rw [← hJ] at *
    rw [hxr]
    ring
  -- 出口时刻导数为负，从而非零
  have hflowU : flowU g s0 (exitTime g s0) = outletU g s0 := by
    unfold flowU outletU outletJ outletH outletState outletTime
    rw [globalState_eq_exitState hs0Icc hg (exitTime g s0)
      ⟨exitTime_nonneg_of_mem hs0Icc hg, le_rfl⟩]
  have hUpos : 0 < outletU g s0 := by
    have h := (outlet_bounds hs0Icc hg).2.2.2.1
    linarith
  have hτderiv : HasDerivAt (fun s : ℝ => exitTime g s - t0)
      (-(exitEta g s0) / outletU g s0) s0 := by
    have h := (exitTime_hasDerivAt hs0 hg).sub_const t0
    rwa [hflowU] at h
  have hτ' : (-(exitEta g s0) / outletU g s0) ≠ 0 := by
    apply div_ne_zero
    · exact neg_ne_zero.mpr (ne_of_gt (exitEta_pos hs0 hg))
    · exact ne_of_gt hUpos
  have hτcont : ContinuousAt (fun s : ℝ => exitTime g s - t0) s0 :=
    (exitTime_hasDerivAt hs0 hg).continuousAt.sub_const t0
  -- 一致差商估计
  let ρ : ℝ := min (τ0 / 2) ((E - τ0) / 2)
  have hρpos : 0 < ρ := lt_min (by positivity) (by linarith [hτ0_lt_E])
  have huniform : ∀ ε > 0, ∃ δ' > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ' →
      ∀ t : ℝ, |t - τ0| < ρ →
        |((X (s0 + h) t).2 - (X s0 t).2) / h - (Y t).2| < ε := by
    intro ε hε
    obtain ⟨r, hrpos, hr⟩ := hYunif ε hε
    refine ⟨r, hrpos, ?_⟩
    intro h hh hhr t ht
    have htIcc : t ∈ Icc 0 E := by
      have hlt := abs_lt.mp ht
      constructor
      · have hρ1 : ρ ≤ τ0 / 2 := min_le_left _ _
        linarith
      · have hρ2 : ρ ≤ (E - τ0) / 2 := min_le_right _ _
        linarith
    have hnorm := (hr h hh hhr).2 t htIcc
    have hle : |((X (s0 + h) t).2 - (X s0 t).2) / h - (Y t).2| ≤
        ‖h⁻¹ • (X (s0 + h) t - X s0 t) - Y t‖ := by
      have := abs_snd_sub_le_norm (h⁻¹ • (X (s0 + h) t - X s0 t)) (Y t)
      simpa [Pi.smul_apply, Prod.snd_sub, smul_eq_mul, div_eq_mul_inv,
        mul_comm, mul_left_comm, mul_assoc] using this
    exact lt_of_le_of_lt hle hnorm
  have hηcont : ContinuousAt (fun t : ℝ => (Y t).2) τ0 :=
    (hYcont.continuousAt (Icc_mem_nhds hτ0_pos hτ0_lt_E)).snd
  have hcomp := hasDerivAt_comp_of_uniform_sderiv
    (F := fun s t => (X s t).2) (τ := fun s => exitTime g s - t0)
    (s0 := s0) (τ0 := τ0) (τ' := -(exitEta g s0) / outletU g s0)
    (d := (odeVec g T0 xstar).2) (η := fun t => (Y t).2)
    rfl hτcont hτderiv hτ' hFderiv2 hηcont hρpos huniform
  have hderivX : HasDerivAt (fun s => (X s (exitTime g s - t0)).2)
      (exitB g s0 - exitF g s0 * exitEta g s0) s0 := by
    convert hcomp using 1
    rw [hYτ0_eq_exitB, hF2]
    have hUne : outletU g s0 ≠ 0 := ne_of_gt hUpos
    field_simp [hUne]
    ring
  -- 在 `s0` 附近 `outletJ` 与局部流一致
  have hevent_eq : (fun s => outletJ g s) =ᶠ[𝓝 s0]
      (fun s => (X s (exitTime g s - t0)).2) := by
    have hmemδs3 : Ioo (s0 - δs2) (s0 + δs2) ∈ 𝓝 s0 :=
      Ioo_mem_nhds (by linarith [hδs2pos]) (by linarith [hδs2pos])
    have hmemT : Ioo t0 (t0 + E) ∈ 𝓝 (T0 : ℝ) :=
      Ioo_mem_nhds ht0_lt_T0 (by linarith [hT0_lt_t0E])
    have hevT : ∀ᶠ s in 𝓝 s0, exitTime g s ∈ Ioo t0 (t0 + E) :=
      ((exitTime_hasDerivAt hs0 hg).continuousAt.tendsto).eventually hmemT
    filter_upwards [hmemδs3, hevT] with s hs hT
    have hsIoo := h_mem_Ioo s hs
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    have hτIcc : exitTime g s - t0 ∈ Icc 0 E :=
      ⟨by linarith [hT.1], by linarith [hT.2]⟩
    have hxeq := hX_eq_global s hs (exitTime g s - t0) hτIcc (by linarith [hT.2])
    have hadd : t0 + (exitTime g s - t0) = exitTime g s := by ring
    rw [hadd] at hxeq
    have hspec := exitTime_exitState_spec hsIcc hg
    have hglob := globalState_eq_exitState hsIcc hg (exitTime g s)
      ⟨hspec.T_nonneg, le_rfl⟩
    calc
      outletJ g s = (exitState g s (exitTime g s)).2 := rfl
      _ = (globalState g s (exitTime g s)).2 := by rw [← hglob]
      _ = (X s (exitTime g s - t0)).2 := by rw [← hxeq]
  exact hderivX.congr_of_eventuallyEq hevent_eq

/-- 无条件的出口压力沿停留时间导数公式。 -/
theorem pressureProfile_hasDerivAt {g : ℝ → ℝ} (hg : HeatBudget g)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo 0 (exitTime g 1)) :
    HasDerivAt (pressureProfile g)
      (m * b /
          (R ^ 2 * dDisc (outletJ g (shockFromTime g t0))
            (outletH g (shockFromTime g t0))) *
        (exitGamma g (shockFromTime g t0) - g t0)) t0 := by
  have hs0 : shockFromTime g t0 ∈ Ioo (1 : ℝ) R := shockFromTime_mem_Ioo hg ht0
  exact pressureProfile_hasDerivAt_of_exitJ hg ht0 (outletJ_hasDerivAt hg hs0)

end TransonicReaction
