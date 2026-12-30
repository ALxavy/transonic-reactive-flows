import Mathlib

set_option maxHeartbeats 1600000

/-!
# ODE 解对初始参数的一阶灵敏度

本文件给出一个一般性的参数可微性引理：若一族解 `x s t` 在一个凸紧集内满足
`∂ₜ x = f(t,x)`，且 `f(t,·)` 在参数对应的轨道附近有 Lipschitz 连续的导数，
那么 `s ↦ x s t` 在固定 `t` 处可微，且差的商函数在 `t` 上一致收敛到变分方程的解。

这条一般引理完全在实赋范空间上表述，供 `Model/ParametricFlow.lean` 调用。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter MeasureTheory Metric
open scoped Interval Topology NNReal

/-! ### 两个基本估计 -/

/-- 在一点可导蕴含该点附近的一个线性界（用于初值差商的一致界）。 -/
lemma exists_norm_sub_le_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → E} {v0 : E} {s0 : ℝ} (h : HasDerivAt φ v0 s0) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h' : ℝ, h' ≠ 0 → |h'| < δ →
      ‖φ (s0 + h') - φ s0‖ ≤ C * |h'| := by
  have ht := hasDerivAt_iff_tendsto_slope.mp h
  have hev : ∀ᶠ y in 𝓝[≠] s0, ‖slope φ s0 y‖ < ‖v0‖ + 1 := by
    have hball : Metric.ball v0 (1 : ℝ) ∈ 𝓝 v0 :=
      Metric.ball_mem_nhds v0 (by norm_num)
    filter_upwards [ht.eventually hball] with y hy
    have h1 : ‖slope φ s0 y - v0‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h2 : ‖slope φ s0 y‖ ≤ ‖slope φ s0 y - v0‖ + ‖v0‖ :=
      norm_le_norm_sub_add _ _
    linarith
  have hev' : ∀ᶠ y in 𝓝 s0, y ≠ s0 → ‖slope φ s0 y‖ < ‖v0‖ + 1 := by
    rwa [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hev'
  refine ⟨‖v0‖ + 1, by positivity, δ, hδpos, ?_⟩
  intro h' hhne hhabs
  have hmem : s0 + h' ∈ Metric.ball s0 δ := by
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left]
    exact hhabs
  have hne : s0 + h' ≠ s0 := by
    intro hEq
    apply hhne
    linarith
  have hslope := hδ hmem hne
  have hslope_eq : slope φ s0 (s0 + h') = h'⁻¹ • (φ (s0 + h') - φ s0) := by
    unfold slope
    simp [add_sub_cancel_left]
  have hhalf : ‖φ (s0 + h') - φ s0‖ / |h'| < ‖v0‖ + 1 := by
    have habs : 0 < |h'| := abs_pos.mpr hhne
    rw [hslope_eq, norm_smul, norm_inv, Real.norm_eq_abs] at hslope
    simpa [div_eq_mul_inv, mul_comm] using hslope
  have habs : 0 < |h'| := abs_pos.mpr hhne
  have := (div_lt_iff₀ habs).mp hhalf
  simpa [mul_comm] using le_of_lt this

/-- 若 `f` 的导数在凸集 `K` 上以 `L` Lipschitz，则一阶 Taylor 余项被
`L*‖x-y‖²` 控制。 -/
lemma norm_sub_sub_le_of_lipschitz_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {A : E → E →L[ℝ] F} {K : Set E} {L : ℝ}
    (hK : Convex ℝ K) (hL : 0 ≤ L)
    (hf : ∀ z ∈ K, HasFDerivAt f (A z) z)
    (hLip : ∀ z ∈ K, ∀ w ∈ K, ‖A z - A w‖ ≤ L * ‖z - w‖)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖f x - f y - A y (x - y)‖ ≤ L * ‖x - y‖ ^ 2 := by
  let γ : ℝ → E := fun θ => y + θ • (x - y)
  let c : F := A y (x - y)
  let g : ℝ → F := fun θ => f (γ θ) - θ • c
  have hγ_mem : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ K := by
    intro θ hθ
    have hconv := hK hy hx (show 0 ≤ 1 - θ by linarith [hθ.2]) hθ.1
      (by ring : (1 - θ) + θ = 1)
    convert hconv using 1
    simp [γ, sub_eq_add_neg, add_smul, smul_sub]
    abel
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (x - y) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => y) (0 : E) θ := hasDerivAt_const θ y
    have h2 : HasDerivAt (fun θ : ℝ => θ • (x - y)) (x - y) θ := by
      simpa using (hasDerivAt_id θ).smul_const (x - y)
    have hfun : γ = (fun θ : ℝ => y) + (fun θ : ℝ => θ • (x - y)) := by
      ext θ
      simp [γ]
    rw [hfun]
    simpa using h1.add h2
  have hg_deriv : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((A (γ θ) - A y) (x - y)) (Icc (0 : ℝ) 1) θ := by
    intro θ hθ
    have hfγ : HasDerivAt (fun θ : ℝ => f (γ θ)) (A (γ θ) (x - y)) θ := by
      simpa [Function.comp_def] using
        (hf (γ θ) (hγ_mem θ hθ)).comp_hasDerivAt θ (hγ_deriv θ)
    have hlin : HasDerivAt (fun θ : ℝ => θ • c) c θ := by
      simpa using (hasDerivAt_id θ).smul_const c
    have hsub := hfγ.sub hlin
    have hderiv : HasDerivAt (fun θ : ℝ => f (γ θ) - θ • c)
        (A (γ θ) (x - y) - c) θ := by
      convert hsub using 1
    have hderiv' : HasDerivAt g ((A (γ θ) - A y) (x - y)) θ := by
      unfold g
      convert hderiv using 1
    exact hderiv'.hasDerivWithinAt
  have hbound : ∀ θ ∈ Ico (0 : ℝ) 1,
      ‖(A (γ θ) - A y) (x - y)‖ ≤ L * ‖x - y‖ ^ 2 := by
    intro θ hθ
    have hθIcc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1, le_of_lt hθ.2⟩
    have hmem : γ θ ∈ K := hγ_mem θ hθIcc
    have h1 : ‖(A (γ θ) - A y) (x - y)‖ ≤ ‖A (γ θ) - A y‖ * ‖x - y‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖A (γ θ) - A y‖ ≤ L * ‖γ θ - y‖ := hLip _ hmem _ hy
    have h3 : γ θ - y = θ • (x - y) := by
      simp [γ]
    have h4 : ‖γ θ - y‖ = θ * ‖x - y‖ := by
      rw [h3, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    have h5 : 0 ≤ ‖x - y‖ := norm_nonneg _
    have h6 : θ * ‖x - y‖ ≤ 1 * ‖x - y‖ := by gcongr; exact le_of_lt hθ.2
    calc
      ‖(A (γ θ) - A y) (x - y)‖ ≤ ‖A (γ θ) - A y‖ * ‖x - y‖ := h1
      _ ≤ (L * ‖γ θ - y‖) * ‖x - y‖ := by gcongr
      _ = L * θ * ‖x - y‖ ^ 2 := by rw [h4]; ring
      _ ≤ L * ‖x - y‖ ^ 2 := by
        have hle : L * θ ≤ L * 1 := mul_le_mul_of_nonneg_left (le_of_lt hθ.2) hL
        have hsq : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
        have := mul_le_mul_of_nonneg_right hle hsq
        simpa [mul_assoc] using this
  have hmain := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := g) (f' := fun θ => (A (γ θ) - A y) (x - y)) (C := L * ‖x - y‖ ^ 2)
    hg_deriv hbound
  have hmain' : ‖f x - c - f y‖ ≤ L * ‖x - y‖ ^ 2 := by
    simpa [g, γ, c] using hmain
  have hEq : f x - c - f y = f x - f y - A y (x - y) := by
    rw [show c = A y (x - y) from rfl]
    abel
  rwa [hEq] at hmain'

lemma exp_sub_one_le_mul_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have h := Real.add_one_le_exp (-x)
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hpos)
  rw [Real.exp_neg, inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
  nlinarith [hmul]

/-- 把 Grönwall 上界写成更方便的显式指数形式。 -/
lemma gronwallBound_le_exp {δ K ε T : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hT : 0 ≤ T) :
    gronwallBound δ K ε T ≤ (δ + ε * T) * Real.exp (K * T) := by
  by_cases hK0 : K = 0
  · subst K
    rw [gronwallBound_K0]
    simp only [zero_mul, Real.exp_zero, mul_one]
    nlinarith
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    rw [gronwallBound_of_K_ne_0 hK0]
    have hx : 0 ≤ K * T := mul_nonneg hK hT
    have hexp := exp_sub_one_le_mul_exp_of_nonneg hx
    have hterm : ε / K * (Real.exp (K * T) - 1) ≤ ε * T * Real.exp (K * T) := by
      have h1 : ε / K * (Real.exp (K * T) - 1) ≤ ε / K * (K * T * Real.exp (K * T)) := by
        gcongr
      calc
        ε / K * (Real.exp (K * T) - 1)
            ≤ ε / K * (K * T * Real.exp (K * T)) := h1
        _ = ε * T * Real.exp (K * T) := by field_simp [ne_of_gt hKpos]
    have hδe : δ * Real.exp (K * T) ≤ δ * Real.exp (K * T) := le_rfl
    nlinarith [hterm]

/-- Lipschitz 向量场的两条轨道之差由初值差乘指数因子控制。 -/
lemma norm_sub_le_of_ODE_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {x y : ℝ → E} {K : Set E} {T δ : ℝ} (M : ℝ≥0)
    (hT : 0 ≤ T)
    (hxcont : ContinuousOn x (Icc 0 T)) (hycont : ContinuousOn y (Icc 0 T))
    (hx' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt x (f t (x t)) (Icc 0 T) t)
    (hy' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt y (f t (y t)) (Icc 0 T) t)
    (hLip : ∀ t ∈ Ico (0 : ℝ) T, LipschitzOnWith M (f t) K)
    (hxK : ∀ t ∈ Ico (0 : ℝ) T, x t ∈ K) (hyK : ∀ t ∈ Ico (0 : ℝ) T, y t ∈ K)
    (h0 : ‖x 0 - y 0‖ ≤ δ) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖x t - y t‖ ≤ δ * Real.exp ((M : ℝ) * t) := by
  have hcont : ContinuousOn (fun t => x t - y t) (Icc 0 T) := hxcont.sub hycont
  have hderiv : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (fun t => x t - y t) (f t (x t) - f t (y t)) (Ici t) t := by
    intro t ht
    have hmem : Icc (0 : ℝ) T ∈ 𝓝[Ici t] t := by
      have h1 : Icc t T ∈ 𝓝[Ici t] t :=
        Icc_mem_nhdsGE_of_mem ⟨le_rfl, ht.2⟩
      refine mem_of_superset h1 ?_
      intro z hz
      exact ⟨le_trans ht.1 hz.1, hz.2⟩
    have hx_t : HasDerivWithinAt x (f t (x t)) (Ici t) t :=
      (hx' t ht).mono_of_mem_nhdsWithin hmem
    have hy_t : HasDerivWithinAt y (f t (y t)) (Ici t) t :=
      (hy' t ht).mono_of_mem_nhdsWithin hmem
    exact hx_t.sub hy_t
  have hbound : ∀ t ∈ Ico (0 : ℝ) T,
      ‖f t (x t) - f t (y t)‖ ≤ (M : ℝ) * ‖x t - y t‖ + 0 := by
    intro t ht
    have hlip := hLip t ht
    have hdist := hlip.dist_le_mul (x t) (hxK t ht) (y t) (hyK t ht)
    simpa [dist_eq_norm] using hdist
  have hmain := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t => x t - y t) (f' := fun t => f t (x t) - f t (y t))
    (δ := δ) (K := (M : ℝ)) (ε := 0) (a := 0) (b := T) hcont hderiv h0 hbound
  intro t ht
  have h := hmain t ht
  rw [gronwallBound_ε0] at h
  simpa using h

/-- **一般参数可微性引理**（允许端点，返回一致差商收敛）。

设 `x s t` 是 `∂ₜ x = f(t,x)` 的一族解，参数 `s` 在 `s0` 的邻域内变化，
且所有轨道落在凸集 `K` 内。若 `f(t,·)` 在 `K` 上可微，导数有界 `M` 且以 `L`
Lipschitz，并且初值 `φ` 在 `s0` 可导，那么存在变分轨道 `y`，使：
* 对每个固定 `t∈[0,T]`，`s ↦ x s t` 在 `s0` 可导且导数为 `y t`；
* 差商在 `[0,T]` 上一致收敛到 `y`；
* `y` 在 `(0,T)` 上解线性化方程 `y' = f_x(t,x(s0,t)) y`。
-/
theorem exists_uniform_variational_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {x : ℝ → ℝ → E} {φ : ℝ → E} {v0 : E}
    {s0 T δ : ℝ} {K : Set E} (M : ℝ≥0) (L : ℝ)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hT : 0 ≤ T) (hK : Convex ℝ K)
    (hx0 : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), x s 0 = φ s)
    (hxsol : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (x s) (f t (x s t)) (Icc 0 T) t)
    (hxK : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ t ∈ Icc 0 T, x s t ∈ K)
    (hφ : HasDerivAt φ v0 s0)
    (hdiff : ∀ t ∈ Icc 0 T, ∀ z ∈ K, DifferentiableAt ℝ (f t) z)
    (hAbound : ∀ t ∈ Icc 0 T, ∀ z ∈ K, ‖fderiv ℝ (f t) z‖ ≤ (M : ℝ))
    (hAlip : ∀ t ∈ Icc 0 T, ∀ z ∈ K, ∀ w ∈ K,
      ‖fderiv ℝ (f t) z - fderiv ℝ (f t) w‖ ≤ L * ‖z - w‖) :
    ∃ y : ℝ → E,
      y 0 = v0 ∧ ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt (fun s => x s t) (y t) s0) ∧
      (∀ t ∈ Ioo 0 T,
        HasDerivAt y (fderiv ℝ (f t) (x s0 t) (y t)) t) ∧
      (∀ ε > 0, ∃ r > 0, ∀ h : ℝ, h ≠ 0 → |h| < r →
        s0 + h ∈ Ioo (s0 - δ) (s0 + δ) ∧
        ∀ t ∈ Icc 0 T, ‖h⁻¹ • (x (s0 + h) t - x s0 t) - y t‖ < ε) := by
  classical
  have hs0 : s0 ∈ Ioo (s0 - δ) (s0 + δ) := ⟨by linarith, by linarith⟩
  have hcont : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ContinuousOn (x s) (Icc 0 T) := by
    intro s hs t ht
    exact (hxsol s hs t ht).continuousWithinAt
  obtain ⟨C0, hC0pos, δ0, hδ0pos, hφbound⟩ := exists_norm_sub_le_of_hasDerivAt hφ
  let r : ℝ := min δ (min δ0 1)
  have hrpos : 0 < r := lt_min hδ (lt_min hδ0pos zero_lt_one)
  have hrδ : r ≤ δ := min_le_left _ _
  have hrδ0 : r ≤ δ0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr1 : r ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hLipf : ∀ t ∈ Ico (0 : ℝ) T, LipschitzOnWith M (f t) K := by
    intro t ht
    have htIcc : t ∈ Icc 0 T := ⟨ht.1, le_of_lt ht.2⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have hdiffK : ∀ z ∈ K, DifferentiableAt ℝ (f t) z := fun z hz => hdiff t htIcc z hz
    have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f t) (s := K)
      (C := (M : ℝ)) hdiffK (fun z hz => hAbound t htIcc z hz) hK hw hz
    simpa [dist_eq_norm] using hmean
  have hinit : ∀ h : ℝ, h ≠ 0 → |h| < r →
      ‖φ (s0 + h) - φ s0‖ ≤ C0 * |h| := by
    intro h hh hhr
    exact hφbound h hh (lt_of_lt_of_le hhr hrδ0)
  have hOrig : ∀ h : ℝ, h ≠ 0 → |h| < r → ∀ t ∈ Icc 0 T,
      ‖x (s0 + h) t - x s0 t‖ ≤ C0 * |h| * Real.exp ((M : ℝ) * T) := by
    intro h hh hhr t ht
    have hhδabs : |h| < δ := lt_of_lt_of_le hhr hrδ
    have hsIh : s0 + h ∈ Ioo (s0 - δ) (s0 + δ) := by
      have := abs_lt.mp hhδabs
      constructor <;> linarith
    have hGron := norm_sub_le_of_ODE_lipschitz
      (f := f) (x := x (s0 + h)) (y := x s0) (K := K) M hT (δ := C0 * |h|)
      (hcont (s0 + h) hsIh) (hcont s0 hs0)
      (fun t ht' => hxsol (s0 + h) hsIh t ⟨ht'.1, le_of_lt ht'.2⟩)
      (fun t ht' => hxsol s0 hs0 t ⟨ht'.1, le_of_lt ht'.2⟩)
      (fun t ht' => hLipf t ht')
      (fun t ht' => hxK (s0 + h) hsIh t ⟨ht'.1, le_of_lt ht'.2⟩)
      (fun t ht' => hxK s0 hs0 t ⟨ht'.1, le_of_lt ht'.2⟩)
      (by
        rw [hx0 (s0 + h) hsIh, hx0 s0 hs0]
        exact hinit h hh hhr)
    have h1 := hGron t ht
    have hexp_le : Real.exp ((M : ℝ) * t) ≤ Real.exp ((M : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg M))
    calc
      ‖x (s0 + h) t - x s0 t‖ ≤ C0 * |h| * Real.exp ((M : ℝ) * t) := h1
      _ ≤ C0 * |h| * Real.exp ((M : ℝ) * T) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (le_of_lt hC0pos) (abs_nonneg h))
  let eT : ℝ := Real.exp ((M : ℝ) * T)
  let CR : ℝ := L * C0 ^ 2 * eT ^ 2
  have hCR_nonneg : 0 ≤ CR := by
    simp only [CR]
    positivity
  let q : ℝ → ℝ → E := fun h t => h⁻¹ • (x (s0 + h) t - x s0 t)
  let Rrem : ℝ → ℝ → E := fun h t =>
    h⁻¹ • (f t (x (s0 + h) t) - f t (x s0 t)
      - fderiv ℝ (f t) (x s0 t) (x (s0 + h) t - x s0 t))
  let A : ℝ → E →L[ℝ] E := fun t => fderiv ℝ (f t) (x s0 t)
  have hRem : ∀ h : ℝ, h ≠ 0 → |h| < r → ∀ t ∈ Icc 0 T,
      ‖Rrem h t‖ ≤ CR * |h| := by
    intro h hh hhr t ht
    have hhδabs : |h| < δ := lt_of_lt_of_le hhr hrδ
    have hsIh : s0 + h ∈ Ioo (s0 - δ) (s0 + δ) := by
      have := abs_lt.mp hhδabs
      constructor <;> linarith
    have hrem := norm_sub_sub_le_of_lipschitz_fderiv hK hL
      (fun z hz => (hdiff t ht z hz).hasFDerivAt)
      (fun z hz w hw => hAlip t ht z hz w hw)
      (hxK (s0 + h) hsIh t ht) (hxK s0 hs0 t ht)
    have hsq : ‖x (s0 + h) t - x s0 t‖ ^ 2 ≤ (C0 * |h| * eT) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hOrig h hh hhr t ht) 2
    have h1 : ‖f t (x (s0 + h) t) - f t (x s0 t)
        - fderiv ℝ (f t) (x s0 t) (x (s0 + h) t - x s0 t)‖
        ≤ L * (C0 * |h| * eT) ^ 2 :=
      le_trans hrem (mul_le_mul_of_nonneg_left hsq hL)
    have hRnorm : ‖Rrem h t‖ = |h|⁻¹ * ‖f t (x (s0 + h) t) - f t (x s0 t)
        - fderiv ℝ (f t) (x s0 t) (x (s0 + h) t - x s0 t)‖ := by
      simp only [Rrem, norm_smul, Real.norm_eq_abs, abs_inv]
    have hhabs : 0 < |h| := abs_pos.mpr hh
    calc
      ‖Rrem h t‖ = |h|⁻¹ * ‖f t (x (s0 + h) t) - f t (x s0 t)
          - fderiv ℝ (f t) (x s0 t) (x (s0 + h) t - x s0 t)‖ := hRnorm
      _ ≤ |h|⁻¹ * (L * (C0 * |h| * eT) ^ 2) := by gcongr
      _ = CR * |h| := by
        simp only [CR]
        field_simp [ne_of_gt hhabs]
  have hderivIci : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (x s) (f t (x s t)) (Ici t) t := by
    intro s hs t ht
    have hmem : Icc (0 : ℝ) T ∈ 𝓝[Ici t] t := by
      have h1 : Icc t T ∈ 𝓝[Ici t] t :=
        Icc_mem_nhdsGE_of_mem ⟨le_rfl, ht.2⟩
      refine mem_of_superset h1 ?_
      intro z hz
      exact ⟨le_trans ht.1 hz.1, hz.2⟩
    exact (hxsol s hs t ⟨ht.1, le_of_lt ht.2⟩).mono_of_mem_nhdsWithin hmem
  have hq_deriv_eq : ∀ h t : ℝ,
      h⁻¹ • (f t (x (s0 + h) t) - f t (x s0 t)) = A t (q h t) + Rrem h t := by
    intro h t
    simp only [q, Rrem, Pi.smul_apply, Pi.sub_apply]
    rw [map_smul, ← smul_add]
    congr 1
    abel
  have hq_deriv : ∀ h : ℝ, h ≠ 0 → |h| < r → ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (q h) (A t (q h t) + Rrem h t) (Ici t) t := by
    intro h hh hhr t ht
    have hhδabs : |h| < δ := lt_of_lt_of_le hhr hrδ
    have hsIh : s0 + h ∈ Ioo (s0 - δ) (s0 + δ) := by
      have := abs_lt.mp hhδabs
      constructor <;> linarith
    have hsub := (hderivIci (s0 + h) hsIh t ht).sub (hderivIci s0 hs0 t ht)
    have hsmul := hsub.const_smul h⁻¹
    rw [hq_deriv_eq] at hsmul
    convert hsmul using 1
  have hq_hasDeriv : ∀ h : ℝ, h ≠ 0 → |h| < r → ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (q h) (A t (q h t) + Rrem h t) t := by
    intro h hh hhr t ht
    have hhδabs : |h| < δ := lt_of_lt_of_le hhr hrδ
    have hsIh : s0 + h ∈ Ioo (s0 - δ) (s0 + δ) := by
      have := abs_lt.mp hhδabs
      constructor <;> linarith
    have htIcc : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hsub := ((hxsol (s0 + h) hsIh t htIcc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
      ((hxsol s0 hs0 t htIcc).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have hsmul := hsub.const_smul h⁻¹
    rw [hq_deriv_eq] at hsmul
    convert hsmul using 1
  have hqcont : ∀ h : ℝ, h ≠ 0 → |h| < r → ContinuousOn (q h) (Icc 0 T) := by
    intro h hh hhr
    have hhδabs : |h| < δ := lt_of_lt_of_le hhr hrδ
    have hsIh : s0 + h ∈ Ioo (s0 - δ) (s0 + δ) := by
      have := abs_lt.mp hhδabs
      constructor <;> linarith
    have h1 : ContinuousOn (fun t => x (s0 + h) t - x s0 t) (Icc 0 T) :=
      (hcont (s0 + h) hsIh).sub (hcont s0 hs0)
    have h2 : ContinuousOn (fun t => h⁻¹ • (x (s0 + h) t - x s0 t)) (Icc 0 T) :=
      h1.const_smul h⁻¹
    simpa [q, Pi.smul_apply, Pi.sub_apply] using h2
  have hq_bound : ∀ h : ℝ, h ≠ 0 → |h| < r → ∀ k : ℝ, k ≠ 0 → |k| < r →
      ∀ t ∈ Icc 0 T,
        ‖q h t - q k t‖ ≤
          (‖q h 0 - q k 0‖ + T * CR * (|h| + |k|)) * eT := by
    intro h hh hhr k hk hkr t ht
    have hz_cont : ContinuousOn (fun t => q h t - q k t) (Icc 0 T) :=
      (hqcont h hh hhr).sub (hqcont k hk hkr)
    have hz_deriv : ∀ t ∈ Ico (0 : ℝ) T,
        HasDerivWithinAt (fun t => q h t - q k t)
          ((A t (q h t) + Rrem h t) - (A t (q k t) + Rrem k t)) (Ici t) t := by
      intro t ht'
      exact (hq_deriv h hh hhr t ht').sub (hq_deriv k hk hkr t ht')
    have hz_bound : ∀ t ∈ Ico (0 : ℝ) T,
        ‖(A t (q h t) + Rrem h t) - (A t (q k t) + Rrem k t)‖
          ≤ (M : ℝ) * ‖q h t - q k t‖ + CR * (|h| + |k|) := by
      intro t ht'
      have htIcc : t ∈ Icc 0 T := ⟨ht'.1, le_of_lt ht'.2⟩
      have hA_norm : ‖A t‖ ≤ (M : ℝ) := by
        simpa [A] using hAbound t htIcc (x s0 t) (hxK s0 hs0 t htIcc)
      have h1 : ‖A t (q h t) - A t (q k t)‖ ≤ (M : ℝ) * ‖q h t - q k t‖ := by
        rw [← map_sub]
        calc
          ‖A t (q h t - q k t)‖ ≤ ‖A t‖ * ‖q h t - q k t‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M : ℝ) * ‖q h t - q k t‖ := by gcongr
      have h2 : ‖Rrem h t - Rrem k t‖ ≤ CR * (|h| + |k|) := by
        have h1 := hRem h hh hhr t htIcc
        have h2 := hRem k hk hkr t htIcc
        calc
          ‖Rrem h t - Rrem k t‖ ≤ ‖Rrem h t‖ + ‖Rrem k t‖ := norm_sub_le _ _
          _ ≤ CR * |h| + CR * |k| := add_le_add h1 h2
          _ = CR * (|h| + |k|) := by ring
      calc
        ‖(A t (q h t) + Rrem h t) - (A t (q k t) + Rrem k t)‖
            = ‖(A t (q h t) - A t (q k t)) + (Rrem h t - Rrem k t)‖ := by
                congr 1
                abel
        _ ≤ ‖A t (q h t) - A t (q k t)‖ + ‖Rrem h t - Rrem k t‖ := norm_add_le _ _
        _ ≤ (M : ℝ) * ‖q h t - q k t‖ + CR * (|h| + |k|) := add_le_add h1 h2
    have hδ_nonneg : 0 ≤ ‖q h 0 - q k 0‖ := norm_nonneg _
    have hε_nonneg : 0 ≤ CR * (|h| + |k|) := by positivity
    have hmain := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t => q h t - q k t)
      (f' := fun t => (A t (q h t) + Rrem h t) - (A t (q k t) + Rrem k t))
      (δ := ‖q h 0 - q k 0‖) (K := (M : ℝ)) (ε := CR * (|h| + |k|))
      (a := 0) (b := T) hz_cont hz_deriv le_rfl hz_bound
    have hgr := hmain t ht
    have hmono := gronwallBound_mono hδ_nonneg hε_nonneg (NNReal.coe_nonneg M) ht.2
    have hexp := gronwallBound_le_exp hδ_nonneg hε_nonneg (NNReal.coe_nonneg M) hT
    calc
      ‖q h t - q k t‖ ≤ gronwallBound ‖q h 0 - q k 0‖ (M : ℝ) (CR * (|h| + |k|)) t := by
        simpa using hgr
      _ ≤ gronwallBound ‖q h 0 - q k 0‖ (M : ℝ) (CR * (|h| + |k|)) T := hmono
      _ ≤ (‖q h 0 - q k 0‖ + CR * (|h| + |k|) * T) * Real.exp ((M : ℝ) * T) := hexp
      _ = (‖q h 0 - q k 0‖ + T * CR * (|h| + |k|)) * eT := by
        simp only [eT]
        ring
  let l : Filter ℝ := 𝓝[≠] (0 : ℝ)
  let S : Set ℝ := {h | h ≠ 0 ∧ s0 + h ∈ Ioo (s0 - δ) (s0 + δ)}
  have hshift_tend : Tendsto (fun h : ℝ => s0 + h) l (𝓝 s0) := by
    have h1 : Tendsto (fun h : ℝ => s0 + h) (𝓝 (0 : ℝ)) (𝓝 s0) := by
      have hc : Tendsto (fun _ : ℝ => s0) (𝓝 (0 : ℝ)) (𝓝 s0) := tendsto_const_nhds
      simpa using hc.add tendsto_id
    exact h1.mono_left nhdsWithin_le_nhds
  have hIev : ∀ᶠ h in l, s0 + h ∈ Ioo (s0 - δ) (s0 + δ) :=
    hshift_tend.eventually (isOpen_Ioo.mem_nhds hs0)
  have hS_mem : S ∈ l := by
    filter_upwards [self_mem_nhdsWithin, hIev] with h hh hI
    exact ⟨hh, hI⟩
  have hr_mem : ∀ᶠ h in l, |h| < r := by
    have h0 : Tendsto (fun h : ℝ => h) l (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [h0.eventually (Metric.ball_mem_nhds (0 : ℝ) hrpos)] with h hh
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using hh
  have hq_zero_tend : Tendsto (fun h : ℝ => q h 0) l (𝓝 v0) := by
    refine (hφ.tendsto_slope_zero).congr' ?_
    filter_upwards [hIev] with h hI
    simp [q, hx0 (s0 + h) hI, hx0 s0 hs0]
  let Q : ℝ → C(Icc 0 T, E) := fun h =>
    if hh : h ∈ S then
      let fh : ℝ → E := fun t => h⁻¹ • (x (s0 + h) t - x s0 t)
      ⟨(Icc 0 T).domRestrict fh, (by
        have hsIh : s0 + h ∈ Ioo (s0 - δ) (s0 + δ) := hh.2
        have h1 : ContinuousOn (fun t => x (s0 + h) t - x s0 t) (Icc 0 T) :=
          (hcont (s0 + h) hsIh).sub (hcont s0 hs0)
        exact ((h1.const_smul h⁻¹).domRestrict))⟩
    else 0
  have hQ_apply : ∀ h ∈ S, ∀ t : Icc 0 T, Q h t = q h (t : ℝ) := by
    intro h hh t
    simp [Q, hh, q]
  have hB_tend : Tendsto (fun p : ℝ × ℝ =>
      (‖q p.1 0 - q p.2 0‖ + T * CR * (|p.1| + |p.2|)) * eT)
      (l ×ˢ l) (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun p : ℝ × ℝ => q p.1 0 - q p.2 0) (l ×ˢ l) (𝓝 (v0 - v0)) :=
      (hq_zero_tend.comp Filter.tendsto_fst).sub (hq_zero_tend.comp Filter.tendsto_snd)
    have h1n : Tendsto (fun p : ℝ × ℝ => ‖q p.1 0 - q p.2 0‖) (l ×ˢ l) (𝓝 0) := by
      simpa using h1.norm
    have habs : Tendsto (fun h : ℝ => |h|) l (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ => h) l (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [Real.norm_eq_abs] using h0.norm
    have hnorm1 : Tendsto (fun p : ℝ × ℝ => |p.1|) (l ×ˢ l) (𝓝 0) :=
      habs.comp Filter.tendsto_fst
    have hnorm2 : Tendsto (fun p : ℝ × ℝ => |p.2|) (l ×ˢ l) (𝓝 0) :=
      habs.comp Filter.tendsto_snd
    have h2 : Tendsto (fun p : ℝ × ℝ => T * CR * (|p.1| + |p.2|)) (l ×ˢ l) (𝓝 0) := by
      have hsum := hnorm1.add hnorm2
      have hmul := hsum.const_mul (T * CR)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    have hsum := h1n.add h2
    have hmul := hsum.mul_const eT
    simpa using hmul
  have hcauchy : Cauchy (Filter.map Q l) := by
    rw [Metric.cauchy_iff]
    constructor
    · exact Filter.map_neBot
    · intro ε hε
      have hBev : ∀ᶠ p : ℝ × ℝ in l ×ˢ l,
          (‖q p.1 0 - q p.2 0‖ + T * CR * (|p.1| + |p.2|)) * eT < ε := by
        have hb := hB_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
        filter_upwards [hb] with p hp
        have hnonneg : 0 ≤ (‖q p.1 0 - q p.2 0‖ + T * CR * (|p.1| + |p.2|)) * eT := by
          positivity
        have hdist : dist ((‖q p.1 0 - q p.2 0‖ + T * CR * (|p.1| + |p.2|)) * eT) 0 < ε := by
          simpa [Metric.mem_ball] using hp
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
      rw [Filter.eventually_prod_iff] at hBev
      obtain ⟨pa, hpa, pb, hpb, hbound⟩ := hBev
      let Tset : Set ℝ := {h | pa h ∧ pb h ∧ h ∈ S ∧ |h| < r}
      have hTset_mem : Tset ∈ l := by
        filter_upwards [hpa, hpb, hS_mem, hr_mem] with h h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      have hImage : Q '' Tset ∈ Filter.map Q l := by
        rw [Filter.mem_map]
        exact Filter.mem_of_superset hTset_mem (fun h hh => ⟨h, hh, rfl⟩)
      refine ⟨Q '' Tset, hImage, ?_⟩
      intro a ha b hb
      rcases ha with ⟨h, hhT, rfl⟩
      rcases hb with ⟨k, hkT, rfl⟩
      have hhS : h ∈ S := hhT.2.2.1
      have hhr : |h| < r := hhT.2.2.2
      have hkS : k ∈ S := hkT.2.2.1
      have hkr : |k| < r := hkT.2.2.2
      have hBnonneg : 0 ≤ (‖q h 0 - q k 0‖ + T * CR * (|h| + |k|)) * eT := by positivity
      have hdist_le : dist (Q h) (Q k) ≤ (‖q h 0 - q k 0‖ + T * CR * (|h| + |k|)) * eT := by
        rw [ContinuousMap.dist_le hBnonneg]
        intro t
        rw [hQ_apply h hhS t, hQ_apply k hkS t, dist_eq_norm]
        exact hq_bound h hhS.1 hhr k hkS.1 hkr (t : ℝ) t.2
      have hlt : (‖q h 0 - q k 0‖ + T * CR * (|h| + |k|)) * eT < ε :=
        hbound hhT.1 hkT.2.1
      exact lt_of_le_of_lt hdist_le hlt
  obtain ⟨yC, hyC⟩ := CompleteSpace.complete hcauchy
  have hyTend : Tendsto Q l (𝓝 yC) := hyC
  let y : ℝ → E := fun t => if ht : t ∈ Icc 0 T then yC ⟨t, ht⟩ else 0
  have hpoint : ∀ t ∈ Icc 0 T, Tendsto (fun h : ℝ => q h t) l (𝓝 (y t)) := by
    intro t ht
    have hQt : Tendsto (fun h : ℝ => Q h ⟨t, ht⟩) l (𝓝 (yC ⟨t, ht⟩)) := by
      simpa [Function.comp_def] using
        ((continuous_eval_const (X := E) ⟨t, ht⟩).tendsto yC).comp hyTend
    have hyt : y t = yC ⟨t, ht⟩ := by
      dsimp only [y]
      rw [dif_pos ht]
    rw [← hyt] at hQt
    refine hQt.congr' ?_
    filter_upwards [hS_mem] with h hh
    exact hQ_apply h hh ⟨t, ht⟩
  have hy0 : y 0 = v0 := by
    have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hpt := hpoint 0 h0mem
    exact tendsto_nhds_unique hpt hq_zero_tend
  have hycont : ContinuousOn y (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Icc 0 T).domRestrict y = fun t : Icc 0 T => yC t := by
      ext t
      dsimp only [Set.domRestrict, y]
      rw [dif_pos t.2]
    rw [hEq]
    exact yC.continuous
  have hsderiv : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => x s t) (y t) s0 := by
    intro t ht
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa [q, Pi.smul_apply] using hpoint t ht
  have huniform : ∀ ε > 0, ∃ r' > 0, ∀ h : ℝ, h ≠ 0 → |h| < r' →
      s0 + h ∈ Ioo (s0 - δ) (s0 + δ) ∧
      ∀ t ∈ Icc 0 T, ‖h⁻¹ • (x (s0 + h) t - x s0 t) - y t‖ < ε := by
    intro ε hε
    have hevBall : ∀ᶠ h in l, Q h ∈ Metric.ball yC ε :=
      hyTend.eventually (Metric.ball_mem_nhds yC hε)
    have hev : ∀ᶠ h in l, Q h ∈ Metric.ball yC ε ∧ h ∈ S ∧ |h| < r := by
      filter_upwards [hevBall, hS_mem, hr_mem] with h h1 h2 h3
      exact ⟨h1, h2, h3⟩
    change {h : ℝ | Q h ∈ Metric.ball yC ε ∧ h ∈ S ∧ |h| < r} ∈ 𝓝[≠] (0 : ℝ) at hev
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨η, hηpos, hη⟩ := hev
    refine ⟨min η r, lt_min hηpos hrpos, ?_⟩
    intro h hh hhlt
    have hhη : h ∈ Metric.ball (0 : ℝ) η := by
      have : |h| < η := lt_of_lt_of_le hhlt (min_le_left _ _)
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using this
    have hhr : |h| < r := lt_of_lt_of_le hhlt (min_le_right _ _)
    have hmem := hη ⟨hhη, hh⟩
    refine ⟨hmem.2.1.2, ?_⟩
    intro t ht
    have hQh : Q h ⟨t, ht⟩ = q h t := hQ_apply h hmem.2.1 ⟨t, ht⟩
    have hdist : dist (Q h ⟨t, ht⟩) (yC ⟨t, ht⟩) < ε := by
      have hle := ContinuousMap.dist_apply_le_dist (f := Q h) (g := yC) ⟨t, ht⟩
      have hball := hmem.1
      rw [Metric.mem_ball] at hball
      exact lt_of_le_of_lt hle hball
    have hyt : y t = yC ⟨t, ht⟩ := by
      dsimp only [y]
      rw [dif_pos ht]
    rw [← hyt] at hdist
    rw [hQh] at hdist
    simpa [dist_eq_norm] using hdist
  have huniform_deriv : TendstoUniformlyOn
      (fun h : ℝ => fun t : ℝ => A t (q h t) + Rrem h t)
      (fun t : ℝ => A t (y t)) l (Ioo 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hM1 : 0 < (M : ℝ) + 1 := by positivity
    obtain ⟨δ1, hδ1pos, hδ1⟩ := huniform (ε / (2 * ((M : ℝ) + 1))) (by positivity)
    have hCR1 : 0 < CR + 1 := by positivity
    let δR : ℝ := ε / (2 * (CR + 1))
    have hδRpos : 0 < δR := by positivity
    let δe : ℝ := min (min δ1 δR) r
    have hδepos : 0 < δe := lt_min (lt_min hδ1pos hδRpos) hrpos
    have hδe_δ1 : δe ≤ δ1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδe_R : δe ≤ δR := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδe_r : δe ≤ r := min_le_right _ _
    have hev_small : ∀ᶠ h in l, h ≠ 0 ∧ |h| < δe := by
      have h0 : Tendsto (fun h : ℝ => h) l (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,
        h0.eventually (Metric.ball_mem_nhds (0 : ℝ) hδepos)] with h hh hball
      have hhabs : |h| < δe := by
        simpa [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using hball
      exact ⟨hh, hhabs⟩
    filter_upwards [hev_small] with h hh
    intro t ht
    have htIcc : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hqy := hδ1 h hh.1 (lt_of_lt_of_le hh.2 hδe_δ1)
    have hqy_t : ‖q h t - y t‖ < ε / (2 * ((M : ℝ) + 1)) := hqy.2 t htIcc
    have hR_t : ‖Rrem h t‖ ≤ CR * |h| :=
      hRem h hh.1 (lt_of_lt_of_le hh.2 hδe_r) t htIcc
    have hdiff : A t (y t) - (A t (q h t) + Rrem h t)
        = A t (y t - q h t) - Rrem h t := by
      rw [map_sub]
      abel
    have hA_norm : ‖A t‖ ≤ (M : ℝ) := by
      simpa [A] using hAbound t htIcc (x s0 t) (hxK s0 hs0 t htIcc)
    have h1 : ‖A t (y t - q h t)‖ ≤ (M : ℝ) * ‖q h t - y t‖ := by
      have harg : y t - q h t = -(q h t - y t) := by abel
      rw [harg, map_neg, norm_neg]
      calc
        ‖A t (q h t - y t)‖ ≤ ‖A t‖ * ‖q h t - y t‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M : ℝ) * ‖q h t - y t‖ := by gcongr
    have h2 : (M : ℝ) * ‖q h t - y t‖ < ε / 2 := by
      have hlt : (M : ℝ) * (ε / (2 * ((M : ℝ) + 1))) < ε / 2 := by
        have hratio : (M : ℝ) / ((M : ℝ) + 1) < 1 := by
          rw [div_lt_iff₀ hM1]
          linarith [NNReal.coe_nonneg M]
        have hEq : (M : ℝ) * (ε / (2 * ((M : ℝ) + 1)))
            = ε / 2 * ((M : ℝ) / ((M : ℝ) + 1)) := by
          field_simp [ne_of_gt hM1]
        rw [hEq]
        calc
          ε / 2 * ((M : ℝ) / ((M : ℝ) + 1)) < ε / 2 * 1 := by gcongr
          _ = ε / 2 := by ring
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hqy_t) (NNReal.coe_nonneg M)) hlt
    have h3 : CR * |h| < ε / 2 := by
      have hle : CR * |h| ≤ CR * δR := by
        have hhR : |h| < δR := lt_of_lt_of_le hh.2 hδe_R
        gcongr
      have hlt : CR * δR < ε / 2 := by
        by_cases hCR0 : CR = 0
        · rw [hCR0, zero_mul]
          positivity
        · have hCRpos : 0 < CR := lt_of_le_of_ne hCR_nonneg (Ne.symm hCR0)
          have hratio : CR / (CR + 1) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith [hCR_nonneg]
          have hEq : CR * (ε / (2 * (CR + 1))) = ε / 2 * (CR / (CR + 1)) := by
            field_simp [ne_of_gt hCR1]
          rw [show δR = ε / (2 * (CR + 1)) from rfl, hEq]
          calc
            ε / 2 * (CR / (CR + 1)) < ε / 2 * 1 := by gcongr
            _ = ε / 2 := by ring
      linarith
    have hbound : ‖A t (y t) - (A t (q h t) + Rrem h t)‖ < ε := by
      rw [hdiff]
      calc
        ‖A t (y t - q h t) - Rrem h t‖
            ≤ ‖A t (y t - q h t)‖ + ‖Rrem h t‖ := norm_sub_le _ _
        _ ≤ (M : ℝ) * ‖q h t - y t‖ + CR * |h| := add_le_add h1 hR_t
        _ < ε / 2 + ε / 2 := add_lt_add h2 h3
        _ = ε := by ring
    simpa [dist_eq_norm] using hbound
  have hysol : ∀ t ∈ Ioo 0 T,
      HasDerivAt y (fderiv ℝ (f t) (x s0 t) (y t)) t := by
    intro t ht
    have h := hasDerivAt_of_tendstoUniformlyOn (l := l)
      (f := fun h : ℝ => fun τ : ℝ => q h τ)
      (g := y)
      (f' := fun h : ℝ => fun τ : ℝ => A τ (q h τ) + Rrem h τ)
      (g' := fun τ : ℝ => A τ (y τ))
      (s := Ioo 0 T) isOpen_Ioo huniform_deriv ?_ ?_ ht
    · simpa [A] using h
    · filter_upwards [hS_mem, hr_mem] with h hh hhr
      intro τ hτ
      exact hq_hasDeriv h hh.1 hhr τ hτ
    · intro τ hτ
      exact hpoint τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
  refine ⟨y, hy0, hycont, hsderiv, hysol, huniform⟩

lemma exists_ball_abs_lt_of_tendsto_nhdsWithin_zero
    {f : ℝ → ℝ} (h : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ y : ℝ, y ≠ 0 → |y| < δ → |f y| < c := by
  have hev : ∀ᶠ y in 𝓝[≠] (0 : ℝ), |f y| < c := by
    have hdist := (Metric.tendsto_nhds.mp h) c hc
    filter_upwards [hdist] with y hy
    simpa [Real.dist_eq] using hy
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hδpos, ?_⟩
  intro y hyne hyabs
  have hyball : y ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using hyabs
  exact hδ hyball hyne

/-- 隐函数求导的“一阶展开”形式：沿一族零点 `F(s,τ(s))=0`，
若 `s`-方向导数在 `τ` 上一致收敛、`τ`-方向在 `(s0,τ0)` 可导且导数非零，
则 `τ` 在 `s0` 可导。这里不要求 `F` 联合 `C¹`。 -/
lemma hasDerivAt_of_zero_curve
    {F : ℝ → ℝ → ℝ} {τ : ℝ → ℝ} {s0 τ0 u ρ : ℝ} {η : ℝ → ℝ}
    (hτ0 : τ s0 = τ0) (hτcont : ContinuousAt τ s0)
    (hF0 : F s0 τ0 = 0)
    (hroot : ∀ᶠ s in 𝓝 s0, F s (τ s) = 0)
    (hu : 0 < u)
    (hFderiv : HasDerivAt (F s0) u τ0)
    (hηcont : ContinuousAt η τ0)
    (hρ : 0 < ρ)
    (huniform : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ →
      ∀ t : ℝ, |t - τ0| < ρ →
        |(F (s0 + h) t - F s0 t) / h - η t| < ε) :
    HasDerivAt τ (-(η τ0) / u) s0 := by
  classical
  let l : Filter ℝ := 𝓝[≠] (0 : ℝ)
  let A : ℝ → ℝ := fun h => (F (s0 + h) (τ (s0 + h)) - F s0 (τ (s0 + h))) / h
  let Δ : ℝ → ℝ := fun h => τ (s0 + h) - τ0
  let R : ℝ → ℝ := fun y => F s0 (τ0 + y) - F s0 τ0 - y * u
  have hshift : Tendsto (fun h : ℝ => s0 + h) l (𝓝 s0) := by
    have h1 : Tendsto (fun h : ℝ => s0 + h) (𝓝 (0 : ℝ)) (𝓝 s0) := by
      have hc : Tendsto (fun _ : ℝ => s0) (𝓝 (0 : ℝ)) (𝓝 s0) := tendsto_const_nhds
      simpa using hc.add tendsto_id
    exact h1.mono_left nhdsWithin_le_nhds
  have hτ_tend : Tendsto (fun h : ℝ => τ (s0 + h)) l (𝓝 τ0) := by
    have h := hτcont.tendsto.comp hshift
    simpa [Function.comp_def, hτ0] using h
  have hΔ_tend : Tendsto Δ l (𝓝 0) := by
    have h := hτ_tend.sub (tendsto_const_nhds (x := τ0))
    simpa [Δ] using h
  have hroot_h : ∀ᶠ h in l, F (s0 + h) (τ (s0 + h)) = 0 := by
    filter_upwards [hshift.eventually hroot] with h hh
    exact hh
  -- 差商 `A` 在 `h→0` 时趋于 `η τ0`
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
      have hball := hΔ_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) hρ)
      filter_upwards [hball] with h hh
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs, Δ] using hh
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
  have hA_bdd : ∀ᶠ h in l, |A h| ≤ |η τ0| + 1 := by
    have h1 := (Metric.tendsto_nhds.mp hA_tend) 1 zero_lt_one
    filter_upwards [h1] with h hh
    have hdist : |A h - η τ0| < 1 := by simpa [Real.dist_eq] using hh
    have htri : |A h| ≤ |A h - η τ0| + |η τ0| := by
      have := abs_add_le (A h - η τ0) (η τ0)
      convert this using 2 <;> ring
    linarith
  -- `F(s0,·)` 在 `τ0` 的线性化余项
  have hR_tend : Tendsto (fun y : ℝ => R y / y) l (𝓝 0) := by
    have hslope := hFderiv.tendsto_slope_zero
    have hsub : Tendsto
        (fun y : ℝ => y⁻¹ * (F s0 (τ0 + y) - F s0 τ0) - u) l (𝓝 0) := by
      have hc : Tendsto (fun _ : ℝ => u) l (𝓝 u) := tendsto_const_nhds
      have := hslope.sub hc
      simpa [sub_eq_add_neg, smul_eq_mul] using this
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hynz : y ≠ 0 := hy
    dsimp [R]
    field_simp [hynz]
  have hR_small : ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ, y ≠ 0 → |y| < δ →
      |R y| < ε * |y| := by
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ :=
      exists_ball_abs_lt_of_tendsto_nhdsWithin_zero hR_tend (c := ε) hε
    refine ⟨δ, hδpos, ?_⟩
    intro y hyne hyabs
    have h1 := hδ y hyne hyabs
    have hypos : 0 < |y| := abs_pos.mpr hyne
    have hEq : R y = (R y / y) * y := by field_simp [hyne]
    calc
      |R y| = |(R y / y) * y| := congrArg abs hEq
      _ = |R y / y| * |y| := by rw [abs_mul]
      _ < ε * |y| := mul_lt_mul_of_pos_right h1 hypos
  let C : ℝ := |η τ0| + 1
  have hCpos : 0 < C := by
    have := abs_nonneg (η τ0)
    dsimp [C]
    linarith
  let K : ℝ := 2 * C / u
  have hKpos : 0 < K := by positivity
  obtain ⟨δR, hδRpos, hRbd⟩ := hR_small (u / 2) (by linarith)
  have hΔ_small : ∀ᶠ h in l, |Δ h| < δR := by
    have hball := hΔ_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) hδRpos)
    filter_upwards [hball] with h hh
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs, Δ] using hh
  have hDelta_bound : ∀ᶠ h in l, |Δ h| ≤ K * |h| := by
    filter_upwards [hA_bdd, hroot_h, hΔ_small, self_mem_nhdsWithin] with h hAb hroot1 hΔsm hhne
    have hAdef : h * A h = F (s0 + h) (τ (s0 + h)) - F s0 (τ (s0 + h)) := by
      have hh : h ≠ 0 := by simpa using hhne
      dsimp [A]
      field_simp [hh]
    have hRdef : R (Δ h) = F s0 (τ (s0 + h)) - F s0 τ0 - u * (τ (s0 + h) - τ0) := by
      dsimp [R, Δ]
      have hteq : τ0 + (τ (s0 + h) - τ0) = τ (s0 + h) := by ring
      rw [hteq]
      ring
    have hEq : h * A h + u * Δ h + R (Δ h) = 0 := by
      rw [hAdef, hRdef]
      have hF0' : F s0 τ0 = 0 := hF0
      rw [hroot1, hF0']
      ring
    by_cases hΔ0 : Δ h = 0
    · rw [hΔ0]
      simpa using mul_nonneg hKpos.le (abs_nonneg h)
    · have hRbound := hRbd (Δ h) hΔ0 hΔsm
      have hEq2 : u * Δ h = -(h * A h + R (Δ h)) := by linarith
      have hHalf : (u / 2) * |Δ h| ≤ C * |h| := by
        have h1 : u * |Δ h| ≤ |h| * C + (u / 2) * |Δ h| := by
          calc
            u * |Δ h| = |u * Δ h| := by rw [abs_mul, abs_of_pos hu]
            _ = |-(h * A h + R (Δ h))| := by rw [hEq2]
            _ = |h * A h + R (Δ h)| := abs_neg _
            _ ≤ |h * A h| + |R (Δ h)| := abs_add_le _ _
            _ = |h| * |A h| + |R (Δ h)| := by rw [abs_mul]
            _ ≤ |h| * C + (u / 2) * |Δ h| := by
              gcongr
        have h2 : (u / 2) * |Δ h| ≤ C * |h| := by linarith
        linarith
      have h5 : u * |Δ h| ≤ 2 * C * |h| := by linarith
      calc
        |Δ h| ≤ (2 * C * |h|) / u := by
          apply (le_div_iff₀ hu).mpr
          linarith [h5]
        _ = K * |h| := by
          dsimp [K]
          field_simp [ne_of_gt hu]
  -- `R(Δ h)/h → 0`
  have hR_over_h_tend : Tendsto (fun h : ℝ => R (Δ h) / h) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hK1 : 0 < K + 1 := by linarith [hKpos]
    obtain ⟨δ2, hδ2pos, hR2⟩ := hR_small (ε / (K + 1)) (by positivity)
    have hsmall : ∀ᶠ h in l, |h| < δ2 / (K + 1) := by
      have h0 : Tendsto (fun h : ℝ => h) l (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hball := h0.eventually (Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ2pos hK1))
      filter_upwards [hball] with h hh
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using hh
    have hΔ2 : ∀ᶠ h in l, |Δ h| < δ2 := by
      have hball := hΔ_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ2pos)
      filter_upwards [hball] with h hh
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs, Δ] using hh
    filter_upwards [hsmall, hΔ2, hDelta_bound, self_mem_nhdsWithin] with h hhs hΔ2 hDb hhne
    by_cases hΔ0 : Δ h = 0
    · have hR0 : R (Δ h) = 0 := by
        rw [hΔ0]
        dsimp [R]
        ring
      have hdist : dist (R (Δ h) / h) 0 < ε := by
        simpa [hR0] using hε
      exact hdist
    · have hRb := hR2 (Δ h) hΔ0 hΔ2
      have hhpos : 0 < |h| := abs_pos.mpr hhne
      have hbound' : |R (Δ h)| / |h| < ε := by
        have h1 : |R (Δ h)| / |h| < ((ε / (K + 1)) * |Δ h|) / |h| :=
          div_lt_div_of_pos_right hRb hhpos
        have h2 : ((ε / (K + 1)) * |Δ h|) / |h| =
            (ε / (K + 1)) * (|Δ h| / |h|) := by
          field_simp [ne_of_gt hhpos]
        have h3 : |Δ h| / |h| ≤ K := by
          rw [div_le_iff₀ hhpos]
          exact hDb
        have h4 : (ε / (K + 1)) * (|Δ h| / |h|) ≤ (ε / (K + 1)) * K := by
          gcongr
        have h5 : (ε / (K + 1)) * K < ε := by
          have hK1 : 0 < K + 1 := by positivity
          have hEq : (ε / (K + 1)) * K = ε * (K / (K + 1)) := by
            field_simp [ne_of_gt hK1]
          rw [hEq]
          have hratio : K / (K + 1) < 1 := by
            rw [div_lt_one hK1]
            linarith
          calc
            ε * (K / (K + 1)) < ε * 1 := by gcongr
            _ = ε := by ring
        linarith
      have hbound : |R (Δ h) / h| < ε := by
        simpa [abs_div] using hbound'
      have hdist : dist (R (Δ h) / h) 0 < ε := by
        rw [Real.dist_eq, sub_zero]
        exact hbound
      exact hdist
  have hEq_tend : Tendsto (fun h : ℝ => A h + R (Δ h) / h) l (𝓝 (η τ0)) := by
    have h := hA_tend.add hR_over_h_tend
    simpa using h
  have hC_tend : Tendsto (fun h : ℝ => Δ h / h) l (𝓝 (-(η τ0) / u)) := by
    have hdiv : Tendsto (fun h : ℝ => -(A h + R (Δ h) / h) / u) l (𝓝 (-(η τ0) / u)) := by
      have h := hEq_tend.neg.div_const u
      simpa using h
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hroot_h] with h hhne hroot1
    have hh : h ≠ 0 := by simpa using hhne
    have hAdef : h * A h = F (s0 + h) (τ (s0 + h)) - F s0 (τ (s0 + h)) := by
      dsimp [A]
      field_simp [hh]
    have hRdef : R (Δ h) = F s0 (τ (s0 + h)) - F s0 τ0 - u * (τ (s0 + h) - τ0) := by
      dsimp [R, Δ]
      have hteq : τ0 + (τ (s0 + h) - τ0) = τ (s0 + h) := by ring
      rw [hteq]
      ring
    have hEq : h * A h + u * Δ h + R (Δ h) = 0 := by
      rw [hAdef, hRdef, hroot1, hF0]
      ring
    have hEq' : A h + u * (Δ h / h) + R (Δ h) / h = 0 := by
      have hmul : h * (A h + u * (Δ h / h) + R (Δ h) / h) = 0 := by
        calc
          h * (A h + u * (Δ h / h) + R (Δ h) / h)
              = h * A h + u * (h * (Δ h / h)) + h * (R (Δ h) / h) := by ring
          _ = h * A h + u * Δ h + R (Δ h) := by
            field_simp [hh]
          _ = 0 := hEq
      rcases mul_eq_zero.mp hmul with hzero | hzero
      · exact absurd hzero hh
      · exact hzero
    have hu_ne : u ≠ 0 := ne_of_gt hu
    have hformula : Δ h / h = -(A h + R (Δ h) / h) / u := by
      rw [eq_div_iff hu_ne]
      nlinarith [hEq']
    exact hformula.symm
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hfun : (fun h : ℝ => h⁻¹ • (τ (s0 + h) - τ s0)) = fun h => Δ h / h := by
    funext h
    rw [hτ0]
    dsimp [Δ]
    rw [div_eq_mul_inv, mul_comm]
  rw [hfun]
  exact hC_tend

end TransonicReaction
