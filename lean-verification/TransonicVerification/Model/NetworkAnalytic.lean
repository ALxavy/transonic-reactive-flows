import TransonicVerification.Model.NetworkBudget
import TransonicVerification.Model.GlobalExistence

/-!
# 有限网络的解析驱动与波后向量场

这里证明有限网络的焓函数以及非退化物理区域上的 ODE 向量场实解析；
这本身并不声称 ODE 解对初值或出口位置的解析依赖。
-/

noncomputable section

open Real Set Filter
open scoped BigOperators Topology

namespace TransonicReaction

theorem networkChemicalEnergy_analyticAt {N : ℕ} (net : LinearNetwork N) (t : ℝ) :
    AnalyticAt ℝ (networkChemicalEnergy net) t := by
  classical
  refine Finset.analyticAt_fun_sum (𝕜 := ℝ) (c := t)
    (f := fun i s => net.energy i * networkY net s i) Finset.univ ?_
  intro i _
  exact (analyticAt_const (v := net.energy i)).mul (networkY_coord_analyticAt net i t)

/-- 化学能恒等式将有限网络的累计放热延拓为整个实轴上的解析函数。 -/
theorem networkQfun_analyticAt {N : ℕ} (net : LinearNetwork N) (t : ℝ) :
    AnalyticAt ℝ (Qfun (networkG net)) t := by
  have heq : Qfun (networkG net) = fun x =>
      networkChemicalEnergy net 0 - networkChemicalEnergy net x := by
    funext x
    exact integral_networkG_eq_energy_drop net x
  rw [heq]
  exact analyticAt_const.sub (networkChemicalEnergy_analyticAt net t)

theorem networkHfun_analyticAt {N : ℕ} (net : LinearNetwork N) (t : ℝ) :
    AnalyticAt ℝ (Hfun (networkG net)) t := by
  unfold Hfun
  exact analyticAt_const.add (networkQfun_analyticAt net t)

private lemma analyticAt_real_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ Real.sqrt x := by
  have hlog : AnalyticAt ℝ (fun y : ℝ => Real.log y * (1 / 2 : ℝ)) x :=
    (analyticAt_log hx).mul analyticAt_const
  have hexp : AnalyticAt ℝ (fun y : ℝ => Real.exp (Real.log y * (1 / 2 : ℝ))) x :=
    analyticAt_rexp.comp hlog
  apply hexp.congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact ((Real.sqrt_eq_rpow y).trans (Real.rpow_def_of_pos hy _)).symm

/-- 判别式为正、半径非零时，未截断的流动向量场实解析。 -/
theorem rawVec3_analyticAt {q : ℝ × ℝ × ℝ} (hr : q.1 ≠ 0)
    (hdisc : 0 < q.2.1 ^ 2 - 4 * A * b * q.2.2) :
    AnalyticAt ℝ rawVec3 q := by
  have hR := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).analyticAt q
  have hrest := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).analyticAt q
  have hJ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt q.2).comp hrest
  have hH := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt q.2).comp hrest
  have hpoly : AnalyticAt ℝ
      (fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2 - 4 * A * b * p.2.2) q :=
    (hJ.pow 2).sub ((analyticAt_const (v := 4 * A * b)).mul hH)
  have hsqrt : AnalyticAt ℝ
      (fun p : ℝ × ℝ × ℝ => Real.sqrt (p.2.1 ^ 2 - 4 * A * b * p.2.2)) q :=
    AnalyticAt.comp (f := fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2 - 4 * A * b * p.2.2)
      (analyticAt_real_sqrt_of_pos hdisc) hpoly
  have hu : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => uSmall p.2.1 p.2.2) q := by
    unfold uSmall dDisc
    exact (hJ.sub hsqrt).div_const
  have hsecond := (((analyticAt_const (v := (2 : ℝ))).mul hu).mul (hJ.sub hu)).div hR hr
  exact hu.prod hsecond

/-- 有限网络驱动下，波后 ODE 的时间—状态联合向量场实解析。 -/
theorem network_odeVec_analyticAt {N : ℕ} (net : LinearNetwork N)
    {q : ℝ × ℝ × ℝ} (hr : q.2.1 ≠ 0)
    (hdisc : 0 < q.2.2 ^ 2 - 4 * A * b * Hfun (networkG net) q.1) :
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => odeVec (networkG net) p.1 p.2) q := by
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p => (p.2.1, p.2.2, Hfun (networkG net) p.1)
  have ht := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).analyticAt q
  have hs := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).analyticAt q
  have hr' := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt q.2).comp hs
  have hj := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt q.2).comp hs
  have hh := (networkHfun_analyticAt net q.1).comp ht
  have hF : AnalyticAt ℝ F q := hr'.prod (hj.prod hh)
  have hraw : AnalyticAt ℝ rawVec3 (F q) :=
    rawVec3_analyticAt hr hdisc
  exact hraw.comp hF

end TransonicReaction
