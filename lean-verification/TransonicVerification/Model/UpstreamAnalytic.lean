import TransonicVerification.Model.UpstreamContinuous
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# 上游初始数据的局部解析延拓

`Uup` 在物理区间外采用默认值；此处构造局部解析函数，只要求它在物理
区间内与原函数一致，从而也覆盖两个端点。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

private lemma F0_deriv_neg_on_Icc {U : ℝ} (hU : U ∈ Icc (2 : ℝ) (Real.sqrt 5)) :
    deriv F0 U < 0 := by
  have hUpos : 0 < U := by linarith [hU.1]
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hsq : U ^ 2 ≤ 5 := by
    have h := pow_le_pow_left₀ (by linarith [hU.1] : 0 ≤ U) hU.2 2
    linarith
  have hbase : 0 < (9 - U ^ 2) / 5 := by linarith
  have hterm : 3 - 2 * U ^ 2 < 0 := by nlinarith [hU.1]
  rw [(F0_hasDerivAt U).deriv]
  exact mul_neg_of_pos_of_neg (pow_pos hbase 4)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hterm) (by norm_num))

/-- 上游速度在物理闭区间每一点均有与之局部一致的解析延拓。 -/
theorem Uup_has_local_analytic_extension {r : ℝ} (hr : r ∈ Icc (1 : ℝ) R) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f r ∧ f =ᶠ[𝓝[Icc (1 : ℝ) R] r] Uup := by
  have hF : AnalyticAt ℝ F0 (Uup r) := by
    unfold F0
    fun_prop
  have hderiv : deriv F0 (Uup r) ≠ 0 := ne_of_lt (F0_deriv_neg_on_Icc (Uup_mem hr))
  let invF : ℝ → ℝ :=
    hF.hasStrictDerivAt.localInverse F0 (deriv F0 (Uup r)) (Uup r) hderiv
  have hinv : AnalyticAt ℝ invF (4 / r ^ 4) := by
    simpa [invF, Uup_spec hr] using hF.analyticAt_localInverse hderiv
  have hrne : r ≠ 0 := by linarith [hr.1]
  have hy : AnalyticAt ℝ (fun s : ℝ => 4 / s ^ 4) r :=
    analyticAt_const.div (analyticAt_id.pow 4) (pow_ne_zero 4 hrne)
  have hcomp : AnalyticAt ℝ (fun s : ℝ => invF (4 / s ^ 4)) r :=
    AnalyticAt.comp (f := fun s : ℝ => 4 / s ^ 4) hinv hy
  have hleft : ∀ᶠ u in 𝓝 (Uup r), invF (F0 u) = u :=
    hF.hasStrictDerivAt.eventually_left_inverse hderiv
  have hcont : Tendsto Uup (𝓝[Icc (1 : ℝ) R] r) (𝓝 (Uup r)) :=
    (Uup_continuousOn r hr).tendsto
  refine ⟨fun s => invF (4 / s ^ 4), hcomp, ?_⟩
  filter_upwards [hcont.eventually hleft, self_mem_nhdsWithin] with s hleft' hs
  rw [← Uup_spec hs]
  exact hleft'

/-- 上游动量初值也在物理闭区间每一点有局部解析延拓。 -/
theorem jUp_has_local_analytic_extension {r : ℝ} (hr : r ∈ Icc (1 : ℝ) R) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f r ∧ f =ᶠ[𝓝[Icc (1 : ℝ) R] r] jUp := by
  obtain ⟨f, hf, heq⟩ := Uup_has_local_analytic_extension hr
  have hfr : f r = Uup r := heq.self_of_nhdsWithin hr
  have hne : f r ≠ 0 := by
    rw [hfr]
    have h := (Uup_mem hr).1
    linarith
  have hj : AnalyticAt ℝ j (f r) := by
    unfold j
    exact ((analyticAt_const (v := A)).mul analyticAt_id).add
      ((analyticAt_const (v := b * (9 / 2))).div analyticAt_id hne)
  refine ⟨fun s => j (f s), hj.comp hf, ?_⟩
  filter_upwards [heq] with s hs
  simp [jUp, hs]

theorem Uup_analyticAt {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) R) :
    AnalyticAt ℝ Uup r := by
  obtain ⟨f, hf, heq⟩ := Uup_has_local_analytic_extension ⟨hr.1.le, hr.2.le⟩
  rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hr.1 hr.2)] at heq
  exact hf.congr heq

theorem jUp_analyticAt {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) R) :
    AnalyticAt ℝ jUp r := by
  obtain ⟨f, hf, heq⟩ := jUp_has_local_analytic_extension ⟨hr.1.le, hr.2.le⟩
  rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hr.1 hr.2)] at heq
  exact hf.congr heq

end TransonicReaction
