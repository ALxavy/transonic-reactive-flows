import TransonicVerification.Analysis.AnalyticODEContinuation
import TransonicVerification.Analysis.UniformFiberBound
import TransonicVerification.Model.UpstreamAnalytic
import TransonicVerification.Theorems.AnalyticFlowExit

/-!
# 有限网络真实出口压力的解析延拓

将一般解析 ODE 流沿真实波后轨道传播，并在出口处与真实解比较。
由此消去出口压力局部解析延拓的额外前提，得到固定网络的统一有限解数界。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

private lemma network_globalState_field_analyticAt
    {N : ℕ} (net : LinearNetwork N) {s t : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget (networkG net))
    (ht : t ∈ Icc 0 (exitTime (networkG net) s)) :
    AnalyticAt ℝ (fun q : ℝ × (ℝ × ℝ) => odeVec (networkG net) q.1 q.2)
      (t, globalState (networkG net) s t) := by
  have heq := globalState_eq_exitState hs hg t ht
  have hspec := exitTime_exitState_spec hs hg
  have hr : (globalState (networkG net) s t).1 ≠ 0 := by
    rw [heq]
    have h := hspec.r_range t ht
    linarith [h.1]
  have hj : (globalState (networkG net) s t).2 ∈ Jbox := by
    rw [heq]
    exact hspec.J_range t ht
  have hdisc : 0 < (globalState (networkG net) s t).2 ^ 2 -
      4 * A * b * Hfun (networkG net) t :=
    radicand_pos_of_mem_Jbox hj (Hfun_bounds hg ht.1)
  exact network_odeVec_analyticAt net hr hdisc

private lemma globalState_odeVec_hasDerivWithinAt
    {g : ℝ → ℝ} {s t : ℝ} (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g)
    (ht : t ∈ Ico 0 (exitTime g s)) :
    HasDerivWithinAt (globalState g s) (odeVec g t (globalState g s t)) (Ici t) t := by
  have hspec := exitTime_exitState_spec hs hg
  have hTmax := exitTime_le_Tmax_of_mem hs hg
  have htIcc : t ∈ Icc 0 (exitTime g s) := ⟨ht.1, ht.2.le⟩
  have htmax : t ∈ Icc 0 Tmax := ⟨ht.1, ht.2.le.trans hTmax⟩
  have heq := globalState_eq_exitState hs hg t htIcc
  have hpost := postshock_bounds (exitSolution_postshock hs hg) t htIcc
  have hrbox : (globalState g s t).1 ∈ Rbox := by
    rw [heq]
    exact hspec.r_range t htIcc
  have hJbox : (globalState g s t).2 ∈ Jbox := by
    rw [heq]
    exact hspec.J_range t htIcc
  have hJc : (globalState g s t).2 ≤ cSplit := by
    rw [heq]
    exact le_of_lt (lt_trans hpost.2.1 (by norm_num [cSplit]))
  have hvec := globalVec_eq_odeVec hg htmax hrbox hJbox hJc
  have hlocal : Icc (0 : ℝ) Tmax ∈ 𝓝[Ici t] t := by
    have hmem : Icc t Tmax ∈ 𝓝[Ici t] t :=
      Icc_mem_nhdsGE_of_mem ⟨le_rfl, ht.2.trans_le hTmax⟩
    exact mem_of_superset hmem (fun u hu => ⟨ht.1.trans hu.1, hu.2⟩)
  have hderiv := (globalState_hasDerivWithinAt hs hg htmax).mono_of_mem_nhdsWithin hlocal
  simpa only [hvec] using hderiv

/-- 真实有限网络在每个物理参数处都有跨越出口且局部一致的解析流。 -/
theorem network_outlet_local_analytic_flow
    {N : ℕ} (net : LinearNetwork N) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (1 : ℝ) R) (hbudget : networkTotalHeat net ≤ 2 / 5) :
    ∃ flow : ℝ × ℝ → ℝ × ℝ,
      AnalyticAt ℝ flow (s₀, exitTime (networkG net) s₀) ∧
      (∀ᶠ s in 𝓝[Icc (1 : ℝ) R] s₀,
        flow (s, exitTime (networkG net) s) =
          exitState (networkG net) s (exitTime (networkG net) s)) ∧
      HasDerivAt (fun t => flow (s₀, t))
        (odeVec (networkG net) (exitTime (networkG net) s₀)
          (flow (s₀, exitTime (networkG net) s₀)))
        (exitTime (networkG net) s₀) := by
  let g := networkG net
  let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => odeVec g q.1 q.2
  let w : ℝ × ℝ → ℝ × ℝ := fun q => globalState g q.1 q.2
  have hg : HeatBudget g := (networkG_heatBudget_iff net).2 hbudget
  have hinit : ∃ h : ℝ → ℝ × ℝ, AnalyticAt ℝ h s₀ ∧
      h =ᶠ[𝓝[Icc (1 : ℝ) R] s₀] (fun s => w (s, 0)) := by
    obtain ⟨J, hJ, heq⟩ := jUp_has_local_analytic_extension hs₀
    refine ⟨fun s => (s, J s), analyticAt_id.prod hJ, ?_⟩
    filter_upwards [heq, self_mem_nhdsWithin] with s hJs hs
    change (s, J s) = globalState g s 0
    rw [globalState_zero hs hg, hJs]
  have hTbounds : ∀ s ∈ Icc (1 : ℝ) R, exitTime g s ∈ Icc 0 Tmax := by
    intro s hs
    exact ⟨exitTime_nonneg_of_mem hs hg, exitTime_le_Tmax_of_mem hs hg⟩
  have hwode : ∀ s ∈ Icc (1 : ℝ) R, ∀ t ∈ Ico 0 (exitTime g s),
      HasDerivWithinAt (fun u => w (s, u)) (F (t, w (s, t))) (Ici t) t := by
    intro s hs t ht
    exact globalState_odeVec_hasDerivWithinAt hs hg ht
  have hF : ∀ t ∈ Icc 0 (exitTime g s₀), AnalyticAt ℝ F (t, w (s₀, t)) := by
    intro t ht
    exact network_globalState_field_analyticAt net hs₀ hg ht
  obtain ⟨flow, hflow, hmatch, hode⟩ :=
    analyticODE_endpoint_flow F (Icc (1 : ℝ) R) s₀ 0 Tmax (exitTime g) hs₀
      (exitTime_continuousOn hg s₀ hs₀) hTbounds w (globalState_continuousOn_prod hg)
      hwode hF hinit
  refine ⟨flow, hflow, ?_, hode⟩
  filter_upwards [hmatch, self_mem_nhdsWithin] with s hm hs
  rw [hm]
  change globalState g s (exitTime g s) = exitState g s (exitTime g s)
  exact globalState_eq_exitState hs hg (exitTime g s)
    ⟨exitTime_nonneg_of_mem hs hg, le_rfl⟩

/-- 固定有限网络的真实出口压力在整个物理闭区间逐点具有解析延拓。 -/
theorem network_outlet_local_analytic_extension
    {N : ℕ} (net : LinearNetwork N) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (1 : ℝ) R) (hbudget : networkTotalHeat net ≤ 2 / 5) :
    ∃ P : ℝ → ℝ, AnalyticAt ℝ P s₀ ∧
      P =ᶠ[𝓝[Icc (1 : ℝ) R] s₀] outletPressure (networkG net) := by
  obtain ⟨flow, hflow, hmatch, hode⟩ := network_outlet_local_analytic_flow net hs₀ hbudget
  exact network_outlet_local_analytic_extension_of_flow net hs₀ hbudget
    flow hflow hmatch hode

/-- 每个满足热预算的固定有限网络，对所有背压共有有限解数上界。 -/
theorem uniform_network_outletPressure_finite_and_bounded
    {N : ℕ} (net : LinearNetwork N) (hbudget : networkTotalHeat net ≤ 2 / 5) :
    ∃ M : ℕ, ∀ p : ℝ,
      {s : ℝ | s ∈ Icc (1 : ℝ) R ∧
        outletPressure (networkG net) s = p}.Finite ∧
      {s : ℝ | s ∈ Icc (1 : ℝ) R ∧
        outletPressure (networkG net) s = p}.ncard ≤ M := by
  apply uniform_network_outletPressure_finite_and_bounded_of_local_extensions net hbudget
  intro s hs
  exact network_outlet_local_analytic_extension net hs hbudget

/-- 物理开区间中的真实激波位置同样有限，且上界与背压无关。 -/
theorem uniform_network_shockLevelSet_finite_and_bounded
    {N : ℕ} (net : LinearNetwork N) (hbudget : networkTotalHeat net ≤ 2 / 5) :
    ∃ M : ℕ, ∀ p : ℝ,
      {s : ℝ | s ∈ Ioo (1 : ℝ) R ∧
        outletPressure (networkG net) s = p}.Finite ∧
      {s : ℝ | s ∈ Ioo (1 : ℝ) R ∧
        outletPressure (networkG net) s = p}.ncard ≤ M := by
  obtain ⟨M, hM⟩ := uniform_network_outletPressure_finite_and_bounded net hbudget
  refine ⟨M, fun p => ?_⟩
  have hsub : {s : ℝ | s ∈ Ioo (1 : ℝ) R ∧
      outletPressure (networkG net) s = p} ⊆
      {s : ℝ | s ∈ Icc (1 : ℝ) R ∧
        outletPressure (networkG net) s = p} := by
    intro s hs
    exact ⟨⟨hs.1.1.le, hs.1.2.le⟩, hs.2⟩
  exact ⟨(hM p).1.subset hsub, (Set.ncard_le_ncard hsub (hM p).1).trans (hM p).2⟩

end TransonicReaction
