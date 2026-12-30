import TransonicVerification.Analysis.FiniteZeros
import TransonicVerification.Theorems.ActualInstantiation
import TransonicVerification.Model.NetworkBudget

/-!
# 固定网络有限解数上界的解析性归约

本模块保留将固定网络有限性归约到全局 `outletPressure` 解析性的旧接口，
并证明热预算下真实出口压力非常值。由于物理区间外的默认定义在右端点
不连续，热预算下旧接口的解析前提不能成立；应使用
`FiniteBoundExtension` 中与物理区间一致的局部解析延拓接口。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

/-- 解析函数在紧区间上的水平集有限，只要区间内有一点不等于该水平。 -/
theorem finite_levelSet_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ} {a b c : ℝ}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Icc a b ⊆ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hne : ∃ x ∈ Icc a b, f x ≠ c) :
    {x : ℝ | x ∈ Icc a b ∧ f x = c}.Finite := by
  have hsub' : AnalyticOnNhd ℝ (fun x => f x - c) U :=
    hf.sub analyticOnNhd_const
  have hnot : ¬ EqOn (fun x => f x - c) 0 U := by
    intro hzero
    rcases hne with ⟨x, hxIcc, hfx⟩
    have hxU : x ∈ U := hsub hxIcc
    have h0 : f x - c = 0 := hzero hxU
    exact hfx (sub_eq_zero.mp h0)
  have hfin := finite_zeros_of_analyticOnNhd hUopen hUconn hsub hsub' hnot
  refine hfin.subset ?_
  rintro x ⟨hxIcc, hfx⟩
  exact ⟨hxIcc, sub_eq_zero.mpr hfx⟩

/-- **固定网络有限解数的解析性归约**：若出口压力在包含 `[1,R]` 的
预连通开集上实解析，且不恒等于出口端压力，则任一背压的水平集有限。 -/
theorem finite_outletPressure_levelSet_of_analyticOnNhd
    {g : ℝ → ℝ} {U : Set ℝ}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Icc (1 : ℝ) R ⊆ U)
    (hout : AnalyticOnNhd ℝ (outletPressure g) U)
    (hnotconst : ∃ s ∈ Icc (1 : ℝ) R, outletPressure g s ≠ outletPressure g R)
    (p : ℝ) :
    {x : ℝ | x ∈ Icc (1 : ℝ) R ∧ outletPressure g x = p}.Finite := by
  have hne : ∃ x ∈ Icc (1 : ℝ) R, outletPressure g x ≠ p := by
    by_cases hp : p = outletPressure g R
    · rcases hnotconst with ⟨x, hx, hne⟩
      refine ⟨x, hx, ?_⟩
      simpa [hp] using hne
    · refine ⟨R, ?_, ?_⟩
      · refine ⟨?_, le_rfl⟩
        norm_num [R]
      · exact Ne.symm hp
  exact finite_levelSet_of_analyticOnNhd hUopen hUconn hsub hout hne

/-- 热预算直接保证真实出口压力在两端取不同值。 -/
theorem outletPressure_one_ne_at_R_of_heatBudget {g : ℝ → ℝ} (hg : HeatBudget g) :
    outletPressure g 1 ≠ outletPressure g R := by
  have h1 := outletPressure_one_gt_of_heatBudget hg
  have hR : outletPressure g R = P_f := outletPressure_at_R hg
  have hPf := P_f_lt
  rw [hR]
  linarith

/-- 保留的旧归约接口；其全局压力解析前提在热预算下不成立。 -/
theorem finite_outletPressure_levelSet_of_heatBudget_analyticOnNhd
    {g : ℝ → ℝ} {U : Set ℝ} (hg : HeatBudget g)
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Icc (1 : ℝ) R ⊆ U)
    (hout : AnalyticOnNhd ℝ (outletPressure g) U) (p : ℝ) :
    {x : ℝ | x ∈ Icc (1 : ℝ) R ∧ outletPressure g x = p}.Finite := by
  apply finite_outletPressure_levelSet_of_analyticOnNhd hUopen hUconn hsub hout
  exact ⟨1, ⟨le_rfl, le_of_lt one_lt_R⟩, outletPressure_one_ne_at_R_of_heatBudget hg⟩

/-- 保留的旧网络接口；应改用局部解析延拓版本。 -/
theorem finite_network_outletPressure_levelSet_of_analyticOnNhd
    {N : ℕ} (net : LinearNetwork N) {U : Set ℝ}
    (hbudget : networkTotalHeat net ≤ 2 / 5)
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Icc (1 : ℝ) R ⊆ U)
    (hout : AnalyticOnNhd ℝ (outletPressure (networkG net)) U) (p : ℝ) :
    {x : ℝ | x ∈ Icc (1 : ℝ) R ∧ outletPressure (networkG net) x = p}.Finite :=
  finite_outletPressure_levelSet_of_heatBudget_analyticOnNhd
    ((networkG_heatBudget_iff net).2 hbudget) hUopen hUconn hsub hout p

end TransonicReaction
