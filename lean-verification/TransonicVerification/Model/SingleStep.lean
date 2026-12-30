import TransonicVerification.Model.Network
import TransonicVerification.Analysis.DepthOneHeat

set_option maxHeartbeats 800000

/-!
# 单步反应网络的具体实例

两个组分分别是反应物和产物，唯一反应以速率 `40` 从反应物流向产物，
单位入口质量的化学能下降 `2/5`。
-/

noncomputable section

namespace TransonicReaction

open Real
open scoped BigOperators

/-- 论文中 `16 exp(-40t)` 对应的实际两组分一级反应网络。 -/
def singleStepNetwork : LinearNetwork 2 where
  rate := fun i j => if i = 0 ∧ j = 1 then 40 else 0
  rate_nonneg := by
    intro i j
    split <;> norm_num
  rate_self := by
    intro i
    fin_cases i <;> norm_num
  energy := fun i => if i = 0 then 2 / 5 else 0
  inlet := fun i => if i = 0 then 1 else 0
  inlet_nonneg := by
    intro i
    split <;> norm_num
  inlet_sum := by norm_num [Fin.sum_univ_two]
  heat_nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num

theorem singleStep_networkL_zero (Y : Fin 2 → ℝ) :
    networkL singleStepNetwork Y 0 = -40 * Y 0 := by
  rw [networkL_apply]
  norm_num [singleStepNetwork, networkOutRate, Fin.sum_univ_two]

theorem singleStep_source_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => networkY singleStepNetwork s 0)
      (-40 * networkY singleStepNetwork t 0) t := by
  have h := networkY_coord_hasDerivAt singleStepNetwork 0 t
  rw [singleStep_networkL_zero] at h
  exact h

theorem singleStep_source_eq_exp (t : ℝ) :
    networkY singleStepNetwork t 0 = Real.exp (-40 * t) := by
  let F : ℝ → ℝ := fun s => Real.exp (40 * s) * networkY singleStepNetwork s 0
  have hderiv : ∀ s, HasDerivAt F 0 s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => 40 * x) 40 s := by
      simpa using (hasDerivAt_id s).const_mul (40 : ℝ)
    have hexp := (Real.hasDerivAt_exp (40 * s)).comp s hlin
    have hprod := hexp.mul (singleStep_source_hasDerivAt s)
    convert hprod using 1
    · funext x
      rfl
    · simp only [Function.comp_apply]
      ring
  have hdiff : Differentiable ℝ F := fun s => (hderiv s).differentiableAt
  have hzero : ∀ s, deriv F s = 0 := fun s => (hderiv s).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hzero t 0
  have hF0 : F 0 = 1 := by
    simp [F, singleStepNetwork]
  have hFt : Real.exp (40 * t) * networkY singleStepNetwork t 0 = 1 := by
    change F t = 1
    rw [hconst, hF0]
  have hexp : Real.exp (-40 * t) * Real.exp (40 * t) = 1 := by
    rw [← Real.exp_add]
    have h : -40 * t + 40 * t = 0 := by ring
    rw [h, Real.exp_zero]
  calc
    networkY singleStepNetwork t 0 =
        (Real.exp (-40 * t) * Real.exp (40 * t)) *
          networkY singleStepNetwork t 0 := by rw [hexp, one_mul]
    _ = Real.exp (-40 * t) *
        (Real.exp (40 * t) * networkY singleStepNetwork t 0) := by ring
    _ = Real.exp (-40 * t) := by rw [hFt, mul_one]

theorem singleStep_networkG_apply (t : ℝ) :
    networkG singleStepNetwork t = 16 * Real.exp (-40 * t) := by
  have h : networkG singleStepNetwork t = 16 * networkY singleStepNetwork t 0 := by
    norm_num [networkG, networkHeat, singleStepNetwork, Fin.sum_univ_two]
  rw [h, singleStep_source_eq_exp]

theorem singleStep_networkG_eq_depthOne :
    networkG singleStepNetwork = depthOneHeat exampleDepthOneMixture := by
  rw [exampleDepthOneMixture_heat]
  funext t
  exact singleStep_networkG_apply t

end TransonicReaction
