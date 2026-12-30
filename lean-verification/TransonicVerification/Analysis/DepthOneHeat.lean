import TransonicVerification.Analysis.DepthOne
import TransonicVerification.Model.Heat

set_option maxHeartbeats 800000

/-!
# 深度一网络的指数放热率

有限个一级反应的放热率为 `∑ i, qᵢ κᵢ exp (-κᵢ t)`。本模块从非负
`qᵢ`、`κᵢ` 和总放热预算出发，证明深度一计数与真实流所需的各项性质。
允许速率或放热量为零，不对速率作除法。
-/

noncomputable section

namespace TransonicReaction

open Real Set MeasureTheory
open scoped BigOperators Interval

/-- 有限指数混合及其总放热预算。 -/
structure DepthOneMixture (N : ℕ) where
  heat : Fin N → ℝ
  rate : Fin N → ℝ
  heat_nonneg : ∀ i, 0 ≤ heat i
  rate_nonneg : ∀ i, 0 ≤ rate i
  total_heat_le : ∑ i, heat i ≤ 2 / 5

/-- 完全点火后的瞬时放热率。 -/
def depthOneHeat {N : ℕ} (D : DepthOneMixture N) (t : ℝ) : ℝ :=
  ∑ i, D.heat i * D.rate i * Real.exp (-(D.rate i) * t)

/-- 瞬时放热率的原函数，在 `t=0` 时为零。 -/
def depthOneCumulative {N : ℕ} (D : DepthOneMixture N) (t : ℝ) : ℝ :=
  ∑ i, D.heat i * (1 - Real.exp (-(D.rate i) * t))

theorem depthOneHeat_continuous {N : ℕ} (D : DepthOneMixture N) :
    Continuous (depthOneHeat D) := by
  unfold depthOneHeat
  fun_prop

theorem depthOneHeat_nonneg {N : ℕ} (D : DepthOneMixture N) (t : ℝ) :
    0 ≤ depthOneHeat D t := by
  unfold depthOneHeat
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (D.heat_nonneg i) (D.rate_nonneg i))
    (Real.exp_pos _).le

theorem depthOneHeat_antitone {N : ℕ} (D : DepthOneMixture N) :
    Antitone (depthOneHeat D) := by
  intro s t hst
  unfold depthOneHeat
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (D.heat_nonneg i) (D.rate_nonneg i))
  apply Real.exp_le_exp.mpr
  nlinarith [D.rate_nonneg i]

/-- 论文中的 `t * g(t) ≤ (2/5) / exp 1`，使用等价的除法形式。 -/
theorem depthOneHeat_bound {N : ℕ} (D : DepthOneMixture N) {t : ℝ}
    (ht : 0 < t) :
    depthOneHeat D t ≤ (2 / 5 : ℝ) / (Real.exp 1 * t) := by
  have hterm : ∀ i : Fin N,
      t * (D.heat i * D.rate i * Real.exp (-(D.rate i) * t)) ≤
        D.heat i * Real.exp (-1) := by
    intro i
    have h := Real.mul_exp_neg_le_exp_neg_one (D.rate i * t)
    have h' := mul_le_mul_of_nonneg_left h (D.heat_nonneg i)
    rw [← neg_mul] at h'
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h'
  have hsum : t * depthOneHeat D t ≤ (∑ i, D.heat i) * Real.exp (-1) := by
    unfold depthOneHeat
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hterm i)
  have hbudget : (∑ i, D.heat i) * Real.exp (-1) ≤
      (2 / 5 : ℝ) * Real.exp (-1) :=
    mul_le_mul_of_nonneg_right D.total_heat_le (Real.exp_pos _).le
  rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) ht)]
  calc
    depthOneHeat D t * (Real.exp 1 * t) =
        Real.exp 1 * (t * depthOneHeat D t) := by ring
    _ ≤ Real.exp 1 * ((2 / 5 : ℝ) * Real.exp (-1)) :=
      mul_le_mul_of_nonneg_left (le_trans hsum hbudget) (Real.exp_pos 1).le
    _ = 2 / 5 := by
      rw [Real.exp_neg]
      field_simp

theorem depthOneCumulative_hasDerivAt {N : ℕ} (D : DepthOneMixture N) (t : ℝ) :
    HasDerivAt (depthOneCumulative D) (depthOneHeat D t) t := by
  unfold depthOneCumulative depthOneHeat
  apply HasDerivAt.fun_sum
  intro i _
  have hlin : HasDerivAt (fun x : ℝ => -(D.rate i) * x) (-(D.rate i)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(D.rate i))
  have hexp := (Real.hasDerivAt_exp (-(D.rate i) * t)).comp t hlin
  have h := ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (D.heat i)
  convert h using 1
  · funext x
    simp only [Pi.sub_apply, Function.comp_apply]
  · ring

@[simp] theorem depthOneCumulative_zero {N : ℕ} (D : DepthOneMixture N) :
    depthOneCumulative D 0 = 0 := by
  simp [depthOneCumulative]

theorem integral_depthOneHeat {N : ℕ} (D : DepthOneMixture N) (t : ℝ) :
    (∫ x in (0 : ℝ)..t, depthOneHeat D x) = depthOneCumulative D t := by
  have hint : IntervalIntegrable (depthOneHeat D) volume 0 t :=
    (depthOneHeat_continuous D).intervalIntegrable 0 t
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (depthOneCumulative D) (depthOneHeat D x) x :=
    fun x _ => depthOneCumulative_hasDerivAt D x
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

theorem depthOneCumulative_le_total {N : ℕ} (D : DepthOneMixture N) (t : ℝ) :
    depthOneCumulative D t ≤ ∑ i, D.heat i := by
  unfold depthOneCumulative
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left
    (show 1 - Real.exp (-(D.rate i) * t) ≤ 1 by linarith [Real.exp_pos (-(D.rate i) * t)])
    (D.heat_nonneg i)
  simpa using h

/-- 任意满足预算的深度一指数混合都满足真实流的热预算。 -/
theorem depthOneHeat_heatBudget {N : ℕ} (D : DepthOneMixture N) :
    HeatBudget (depthOneHeat D) := by
  refine ⟨(depthOneHeat_continuous D).continuousOn, ?_, ?_⟩
  · intro t _
    exact depthOneHeat_nonneg D t
  · intro t _
    rw [integral_depthOneHeat]
    exact le_trans (depthOneCumulative_le_total D t) D.total_heat_le

/-- 论文中的单步反应例子：总放热 `2/5`，速率 `40`。 -/
def exampleDepthOneMixture : DepthOneMixture 1 where
  heat := fun _ => 2 / 5
  rate := fun _ => 40
  heat_nonneg := by intro i; norm_num
  rate_nonneg := by intro i; norm_num
  total_heat_le := by simp

theorem exampleDepthOneMixture_heat :
    depthOneHeat exampleDepthOneMixture = fun t : ℝ => 16 * Real.exp (-40 * t) := by
  funext t
  norm_num [depthOneHeat, exampleDepthOneMixture]

theorem exp16_heatBudget :
    HeatBudget (fun t : ℝ => 16 * Real.exp (-40 * t)) := by
  rw [← exampleDepthOneMixture_heat]
  exact depthOneHeat_heatBudget exampleDepthOneMixture

end TransonicReaction
