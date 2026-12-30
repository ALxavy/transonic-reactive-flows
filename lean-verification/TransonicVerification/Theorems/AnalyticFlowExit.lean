import TransonicVerification.Analysis.AnalyticImplicit
import TransonicVerification.Model.NetworkAnalytic
import TransonicVerification.Model.ExitCurve
import TransonicVerification.Theorems.FiniteBoundExtension

/-!
# 由解析流到局部解析出口压力

本文件不假设出口压力本身解析；给定与真实解一致且在出口满足 ODE 的
局部解析流，利用已有速度正下界和解析隐函数定理构造出口压力延拓。
本文件保留条件接口；真实网络的解析流实例见 `NetworkAnalyticFlow`。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

private theorem pressureFormula_analyticAt {z : ℝ × ℝ}
    (hdisc : 0 < z.1 ^ 2 - 4 * A * b * z.2) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => m / R ^ 2 * (p.1 - uSmall p.1 p.2)) z := by
  have harg : AnalyticAt ℝ (fun p : ℝ × ℝ => ((1 : ℝ), p.1, p.2)) z :=
    analyticAt_const.prod analyticAt_id
  have hraw : AnalyticAt ℝ rawVec3 (1, z.1, z.2) :=
    rawVec3_analyticAt (by norm_num) hdisc
  have hvec : AnalyticAt ℝ (fun p : ℝ × ℝ => rawVec3 (1, p.1, p.2)) z :=
    hraw.comp harg
  have hu : AnalyticAt ℝ (fun p : ℝ × ℝ => uSmall p.1 p.2) z :=
    AnalyticAt.comp (f := fun p : ℝ × ℝ => rawVec3 (1, p.1, p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (rawVec3 (1, z.1, z.2))) hvec
  have hj := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt z
  exact (analyticAt_const (v := m / R ^ 2)).mul (hj.sub hu)

/-- 与真实流一致且在出口满足 ODE 的解析流，推出局部解析压力延拓。 -/
theorem network_outlet_local_analytic_extension_of_flow
    {N : ℕ} (net : LinearNetwork N) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (1 : ℝ) R) (hbudget : networkTotalHeat net ≤ 2 / 5)
    (flow : ℝ × ℝ → ℝ × ℝ)
    (hflow : AnalyticAt ℝ flow (s₀, exitTime (networkG net) s₀))
    (hmatch : ∀ᶠ s in 𝓝[Icc (1 : ℝ) R] s₀,
      flow (s, exitTime (networkG net) s) =
        exitState (networkG net) s (exitTime (networkG net) s))
    (hode : HasDerivAt (fun t => flow (s₀, t))
      (odeVec (networkG net) (exitTime (networkG net) s₀)
        (flow (s₀, exitTime (networkG net) s₀)))
      (exitTime (networkG net) s₀)) :
    ∃ P : ℝ → ℝ, AnalyticAt ℝ P s₀ ∧
      P =ᶠ[𝓝[Icc (1 : ℝ) R] s₀] outletPressure (networkG net) := by
  let g := networkG net
  let t₀ := exitTime g s₀
  have hg : HeatBudget g := (networkG_heatBudget_iff net).2 hbudget
  have hflow₀ : flow (s₀, t₀) = exitState g s₀ t₀ :=
    hmatch.self_of_nhdsWithin hs₀
  have hradius : AnalyticAt ℝ (fun q => (flow q).1) (s₀, t₀) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (flow (s₀, t₀))).comp hflow
  have hpos : 0 < outletU g s₀ := by
    have h := (outlet_bounds hs₀ hg).2.2.2.1
    linarith
  have htime : HasDerivAt (fun t => (flow (s₀, t)).1) (outletU g s₀) t₀ := by
    have h : HasDerivAt (fun t => (flow (s₀, t)).1)
        (odeVec g t₀ (flow (s₀, t₀))).1 t₀ := by
      simpa [g, t₀] using hode.hasFDerivAt.fst.hasDerivAt
    rw [odeVec_fst, hflow₀] at h
    simpa [outletU, outletJ, outletH, outletState, outletTime, t₀, g] using h
  let e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (outletU g s₀) hpos.ne')
  have hequiv : HasFDerivAt (fun t => (flow (s₀, t)).1) (e : ℝ →L[ℝ] ℝ) t₀ :=
    htime.hasFDerivAt_equiv hpos.ne'
  have hcomp : HasFDerivAt (fun t => (flow (s₀, t)).1)
      (fderiv ℝ (fun q => (flow q).1) (s₀, t₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ) t₀ :=
    hradius.differentiableAt.hasFDerivAt.comp t₀ (hasFDerivAt_prodMk_right s₀ t₀)
  have htrans : (fderiv ℝ (fun q => (flow q).1) (s₀, t₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hcomp.unique hequiv]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨T, hT, hT₀, _, hunique⟩ :=
    exists_analytic_implicit_curve hradius htrans
  have hTactual : Tendsto (exitTime g) (𝓝[Icc (1 : ℝ) R] s₀) (𝓝 t₀) :=
    (exitTime_continuousOn hg s₀ hs₀).tendsto
  have hparam : Tendsto (fun s => (s, exitTime g s))
      (𝓝[Icc (1 : ℝ) R] s₀) (𝓝 (s₀, t₀)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hTactual
  have hTmatch : ∀ᶠ s in 𝓝[Icc (1 : ℝ) R] s₀, T s = exitTime g s := by
    filter_upwards [hparam.eventually hunique, hmatch, self_mem_nhdsWithin] with s hu hm hs
    apply hu.mp
    rw [hm, hflow₀, (exitTime_exitState_spec hs hg).r_exit,
      (exitTime_exitState_spec hs₀ hg).r_exit]
  have hdisc : 0 < (flow (s₀, t₀)).2 ^ 2 - 4 * A * b * Hfun g t₀ := by
    rw [hflow₀]
    have h := radicand_pos_of_mem_Jbox (outletJ_mem_Jbox hs₀ hg) (outletH_mem_Hbox hs₀ hg)
    simpa [outletJ, outletH, outletState, outletTime, t₀] using h
  have harg : AnalyticAt ℝ (fun s => (s, T s)) s₀ := analyticAt_id.prod hT
  have hflow' : AnalyticAt ℝ flow (s₀, T s₀) := by simpa [hT₀] using hflow
  have hstate : AnalyticAt ℝ (fun s => flow (s, T s)) s₀ :=
    AnalyticAt.comp (f := fun s : ℝ => (s, T s)) hflow' harg
  have hj : AnalyticAt ℝ (fun s => (flow (s, T s)).2) s₀ :=
    AnalyticAt.comp (f := fun s : ℝ => flow (s, T s))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (flow (s₀, T s₀))) hstate
  have hh : AnalyticAt ℝ (fun s => Hfun g (T s)) s₀ := by
    have hH : AnalyticAt ℝ (Hfun g) (T s₀) := by
      simpa [hT₀] using networkHfun_analyticAt net t₀
    exact AnalyticAt.comp (f := T) hH hT
  have hp : AnalyticAt ℝ
      (fun p : ℝ × ℝ => m / R ^ 2 * (p.1 - uSmall p.1 p.2))
      ((flow (s₀, T s₀)).2, Hfun g (T s₀)) := by
    apply pressureFormula_analyticAt
    simpa [hT₀] using hdisc
  let P : ℝ → ℝ := fun s =>
    m / R ^ 2 * ((flow (s, T s)).2 -
      uSmall ((flow (s, T s)).2) (Hfun g (T s)))
  refine ⟨P, ?_, ?_⟩
  · exact AnalyticAt.comp
      (f := fun s : ℝ => ((flow (s, T s)).2, Hfun g (T s))) hp (hj.prod hh)
  · filter_upwards [hTmatch, hmatch] with s ht hm
    change m / R ^ 2 * ((flow (s, T s)).2 -
      uSmall ((flow (s, T s)).2) (Hfun g (T s))) = outletPressure g s
    rw [ht, hm]
    rfl

/-- 每个物理点具有满足真实出口条件的局部解析 ODE 流，便可推出有限解数。 -/
theorem finite_network_shocks_of_local_analytic_flows
    {N : ℕ} (net : LinearNetwork N) (hbudget : networkTotalHeat net ≤ 2 / 5)
    (hflows : ∀ s₀ ∈ Icc (1 : ℝ) R, ∃ flow : ℝ × ℝ → ℝ × ℝ,
      AnalyticAt ℝ flow (s₀, exitTime (networkG net) s₀) ∧
      (∀ᶠ s in 𝓝[Icc (1 : ℝ) R] s₀,
        flow (s, exitTime (networkG net) s) =
          exitState (networkG net) s (exitTime (networkG net) s)) ∧
      HasDerivAt (fun t => flow (s₀, t))
        (odeVec (networkG net) (exitTime (networkG net) s₀)
          (flow (s₀, exitTime (networkG net) s₀)))
        (exitTime (networkG net) s₀))
    (p : ℝ) :
    {s : ℝ | s ∈ Icc (1 : ℝ) R ∧
      outletPressure (networkG net) s = p}.Finite := by
  apply finite_network_outletPressure_levelSet_of_local_analytic_extensions net hbudget
  intro s₀ hs₀
  obtain ⟨flow, hflow, hmatch, hode⟩ := hflows s₀ hs₀
  exact network_outlet_local_analytic_extension_of_flow
    net hs₀ hbudget flow hflow hmatch hode

end TransonicReaction
