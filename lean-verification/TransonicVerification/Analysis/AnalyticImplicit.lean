import Mathlib

/-! 由解析隐函数定理构造局部解析出口时间，并保留局部唯一性。 -/

noncomputable section

namespace TransonicReaction

open Filter
open scoped Topology ContDiff

theorem exists_analytic_implicit_curve {F : ℝ × ℝ → ℝ} {s₀ t₀ : ℝ}
    (hF : AnalyticAt ℝ F (s₀, t₀))
    (htrans : (fderiv ℝ F (s₀, t₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible) :
    ∃ T : ℝ → ℝ, AnalyticAt ℝ T s₀ ∧ T s₀ = t₀ ∧
      (∀ᶠ s in 𝓝 s₀, F (s, T s) = F (s₀, t₀)) ∧
      (∀ᶠ q in 𝓝 (s₀, t₀), F q = F (s₀, t₀) ↔ T q.1 = q.2) := by
  have hC : ContDiffAt ℝ ω F (s₀, t₀) := hF.contDiffAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let T := hC.implicitFunction hω htrans
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · exact (hC.contDiffAt_implicitFunction hω htrans).analyticAt
  · exact hC.implicitFunction_apply_self hω htrans
  · exact hC.eventually_apply_implicitFunction hω htrans
  · exact hC.eventually_apply_eq_iff_implicitFunction hω htrans

end TransonicReaction
