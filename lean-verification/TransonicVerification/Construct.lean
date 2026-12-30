import TransonicVerification.ScalarBounds

/-!
# 并联两步反应链的闭式与计时常数

本模块覆盖式 (3.1.1)–(3.1.2) 中不依赖 ODE 全局解的代数闭式与初等微积分：
时间尺度、权重归一、总能释放量、`t₁` 的精确值，以及
`S(y)=∫₀^y v e^{-v} dv` 的闭式与导数。
-/

noncomputable section

namespace TransonicReaction

open Real

/-- 论文中的尺度分离参数 `L=500`。 -/
def Lc : ℝ := 500

/-- `δ=1/(10n)`。 -/
def delta (n : ℕ) : ℝ := 1 / (10 * (n : ℝ))

/-- `∑_{j=0}^{n-1} 500^j`。 -/
def timeDenom (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, (500 : ℝ) ^ j

/-- 以零起点编号的第 `i` 条链的时间参数 `t_{i+1}`。 -/
def twoStepTime (n i : ℕ) : ℝ :=
  (2 / 5 * (500 : ℝ) ^ i) / ((80 + delta n) * timeDenom n)

/-- 第 `i` 条链的入口质量分数 `w_{i+1}=t_{i+1}/∑_j t_j`。 -/
def weight (n i : ℕ) : ℝ :=
  twoStepTime n i / ∑ j ∈ Finset.range n, twoStepTime n j

lemma delta_pos {n : ℕ} (hn : 0 < n) : 0 < delta n := by
  unfold delta
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma timeDenom_pos {n : ℕ} (hn : 0 < n) : 0 < timeDenom n := by
  unfold timeDenom
  exact Finset.sum_pos (fun j _ => by positivity)
    (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))

/-- 式 (3.1.1) 的和恒等式 `(80+δ)∑_i t_i = 0.4`。 -/
lemma sum_twoStepTime {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, twoStepTime n i = (2 / 5) / (80 + delta n) := by
  have hD : timeDenom n ≠ 0 := (timeDenom_pos hn).ne'
  have h80 : 80 + delta n ≠ 0 := by
    have := delta_pos hn
    positivity
  calc
    ∑ i ∈ Finset.range n, twoStepTime n i =
        ∑ i ∈ Finset.range n,
          ((2 / 5) / ((80 + delta n) * timeDenom n)) * (500 : ℝ) ^ i := by
      apply Finset.sum_congr rfl
      intro i _
      unfold twoStepTime
      ring
    _ = ((2 / 5) / ((80 + delta n) * timeDenom n)) *
          ∑ i ∈ Finset.range n, (500 : ℝ) ^ i := by
      rw [Finset.mul_sum]
    _ = (2 / 5) / (80 + delta n) := by
      unfold timeDenom
      have hD' : (∑ x ∈ Finset.range n, (500 : ℝ) ^ x) ≠ 0 := by
        simpa [timeDenom] using hD
      field_simp [hD', h80]

lemma sum_weights {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, weight n i = 1 := by
  have hsum : ∑ i ∈ Finset.range n, twoStepTime n i ≠ 0 := by
    rw [sum_twoStepTime hn]
    have h80 : 0 < 80 + delta n := by
      have := delta_pos hn
      positivity
    positivity
  unfold weight
  rw [← Finset.sum_div]
  exact div_self hsum

/-- 两条链每步的入口化学能。 -/
def eA : ℝ := 2 / 5

/-- 中间产物的化学能 `e_B = 0.4·80/(80+δ)`。 -/
def eB (n : ℕ) : ℝ := (2 / 5) * 80 / (80 + delta n)

lemma eA_sub_eB {n : ℕ} (hn : 0 < n) :
    eA - eB n = (2 / 5) * delta n / (80 + delta n) := by
  have h80 : 80 + delta n ≠ 0 := by
    have := delta_pos hn
    positivity
  unfold eA eB
  field_simp [h80]
  ring

lemma eB_nonneg (n : ℕ) : 0 ≤ eB n := by
  unfold eB
  have hδ : 0 ≤ delta n := by
    unfold delta
    positivity
  positivity

/-- 两条链最终完全燃烧的总放热量 `Q(∞)=∑ w_i e_{A_i}=0.4`。 -/
def totalHeat (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, weight n i * eA

lemma totalHeat_eq {n : ℕ} (hn : 0 < n) : totalHeat n = 2 / 5 := by
  unfold totalHeat
  calc
    ∑ i ∈ Finset.range n, weight n i * eA =
        (∑ i ∈ Finset.range n, weight n i) * eA := by rw [Finset.sum_mul]
    _ = 2 / 5 := by rw [sum_weights hn]; unfold eA; ring

/-- 五条并联链的第一条链时间尺度 `t₁` 的原式。 -/
def t1Five : ℝ :=
  (2 / 5 * (500 : ℝ) ^ 0) / ((80 + delta 5) * timeDenom 5)

/-- 论文式 (3.1.2) 后的精确有理数 `t₁ = 20/250563627254501`。 -/
lemma t1Five_eq : t1Five = 20 / 250563627254501 := by
  unfold t1Five delta timeDenom
  norm_num [Finset.sum_range_succ]

/-- `t₁/20` 的十进制夹逼（论文中约 `3.9910×10⁻¹⁵`）。 -/
lemma t1Five_div_twenty_bounds :
    (3.99095e-15 : ℝ) < t1Five / 20 ∧ t1Five / 20 < (3.99105e-15 : ℝ) := by
  rw [t1Five_eq]
  constructor <;> norm_num

/-- 论文中 `1.46 t₁ < 1.17×10⁻¹³` 的常数核。 -/
lemma t1Five_width_bound : (1.46 : ℝ) * t1Five < 1.17e-13 := by
  rw [t1Five_eq]
  norm_num

/-- 两条链共用的累计放热闭式 `S(y)=1-(1+y)e^{-y}`。 -/
def Sfun (y : ℝ) : ℝ := 1 - (1 + y) * Real.exp (-y)

lemma Sfun_zero : Sfun 0 = 0 := by
  unfold Sfun
  norm_num

/-- `S'(y)=y e^{-y}`。 -/
lemma Sfun_hasDerivAt (y : ℝ) :
    HasDerivAt Sfun (y * Real.exp (-y)) y := by
  unfold Sfun
  have hlin0 := (hasDerivAt_id y).neg
  have hlin : HasDerivAt (fun z : ℝ => -z) (-1) y :=
    hlin0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro z; rfl))
  have hexp0 := (Real.hasDerivAt_exp (-y)).comp y hlin
  have hexp1 : HasDerivAt (fun z : ℝ => Real.exp (-z))
      (Real.exp (-y) * (-1)) y :=
    hexp0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro z; rfl))
  have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y :=
    hexp1.congr_deriv (by ring)
  have h1_0 := (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
  have h1_1 : HasDerivAt (fun z : ℝ => 1 + z) (0 + 1) y :=
    h1_0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro z; rfl))
  have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 y :=
    h1_1.congr_deriv (by ring)
  have hprod0 := h1.mul hexp
  have hprod1 : HasDerivAt (fun z : ℝ => (1 + z) * Real.exp (-z))
      (1 * Real.exp (-y) + (1 + y) * (-Real.exp (-y))) y :=
    hprod0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro z; rfl))
  have hprod : HasDerivAt (fun z : ℝ => (1 + z) * Real.exp (-z))
      (Real.exp (-y) + (1 + y) * (-Real.exp (-y))) y :=
    hprod1.congr_deriv (by ring)
  have hres0 := (hasDerivAt_const y (1 : ℝ)).sub hprod
  have hres : HasDerivAt (fun z : ℝ => 1 - (1 + z) * Real.exp (-z))
      (0 - (Real.exp (-y) + (1 + y) * (-Real.exp (-y)))) y :=
    hres0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro z; rfl))
  convert hres using 1
  ring

/-- 单个第二步放热峰的闭式 `f_i(t)=80(t/t_i)e^{-t/t_i}`。 -/
def peak (t0 t : ℝ) : ℝ := 80 * (t / t0) * Real.exp (-t / t0)

/-- 峰值位置 `f_i(t_i)=80/e`。 -/
lemma peak_at_t0 (t0 : ℝ) (ht0 : t0 ≠ 0) :
    peak t0 t0 = 80 / Real.exp 1 := by
  unfold peak
  field_simp [ht0]
  rw [show -(1 : ℝ) = -1 by ring, Real.exp_neg]
  field_simp [Real.exp_ne_zero]

end TransonicReaction
