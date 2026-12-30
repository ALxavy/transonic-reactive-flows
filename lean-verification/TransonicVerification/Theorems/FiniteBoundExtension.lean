import TransonicVerification.Theorems.FiniteBoundReduction
import TransonicVerification.Analysis.AnalyticGluing

/-!
# 固定网络有限性的解析延拓接口

真实出口压力在物理区间外采用默认值，不能要求这个全局定义本身在端点解析。
正确的充分条件是存在与它在物理区间上一致的解析延拓。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

/-- 非物理区间上的默认出口压力由默认上游状态确定。 -/
theorem outletPressure_eq_of_not_mem {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∉ Icc (1 : ℝ) R) : outletPressure g s = 72 / 35 := by
  have hnot : ¬ ∃ T x, FirstExitSolution g s T x := by
    rintro ⟨T, x, hx⟩
    apply hs
    have hr := hx.r_range 0 ⟨le_rfl, hx.T_nonneg⟩
    simpa [hx.initial] using hr
  have ht : exitTime g s = 0 := by simp [exitTime, hnot]
  have hx : exitState g s = fun _ => (s, jUp s) := by simp [exitState, hnot]
  have huup : Uup s = 2 := by
    unfold Uup
    rw [dite_eq_right hs]
  have hj : jUp s = j 2 := by simp [jUp, huup]
  have hrad : j 2 ^ 2 - 4 * A * b * (9 / 2) = (15 / 14 : ℝ) ^ 2 := by
    norm_num [j, A, b]
  have hd : dDisc (j 2) (9 / 2) = 15 / 14 := by
    unfold dDisc
    rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15 / 14)]
  have hu : uSmall (j 2) (9 / 2) = 3 / 4 := by
    rw [uSmall, hd]
    norm_num [j, A, b]
  change m / R ^ 2 * ((exitState g s (exitTime g s)).2 -
    uSmall ((exitState g s (exitTime g s)).2) (Hfun g (exitTime g s))) = 72 / 35
  rw [ht, hx]
  dsimp only
  rw [hj, Hfun_zero, hu]
  norm_num [m, R, j, A, b]

/-- 当前全局定义在右端点不连续，因而它本身不可能在该点解析。 -/
theorem outletPressure_not_continuousAt_R {g : ℝ → ℝ} (hg : HeatBudget g) :
    ¬ ContinuousAt (outletPressure g) R := by
  intro hc
  have hevent : outletPressure g =ᶠ[𝓝[>] R] fun _ => (72 / 35 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact outletPressure_eq_of_not_mem (fun h => (not_le_of_gt hs) h.2)
  have hlim : Tendsto (outletPressure g) (𝓝[>] R) (𝓝 (72 / 35 : ℝ)) :=
    tendsto_const_nhds.congr' hevent.symm
  have hlim' : Tendsto (outletPressure g) (𝓝[>] R) (𝓝 (outletPressure g R)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have heq : outletPressure g R = 72 / 35 := tendsto_nhds_unique hlim' hlim
  rw [outletPressure_at_R hg] at heq
  have h5 := sqrt5_bounds.1
  unfold P_f at heq
  linarith

theorem outletPressure_not_analyticAt_R {g : ℝ → ℝ} (hg : HeatBudget g) :
    ¬ AnalyticAt ℝ (outletPressure g) R :=
  fun ha => outletPressure_not_continuousAt_R hg ha.continuousAt

/-- 与真实压力在物理区间上一致的解析延拓足以推出水平集有限。 -/
theorem finite_outletPressure_levelSet_of_analytic_extension
    {g f : ℝ → ℝ} {U : Set ℝ} (hg : HeatBudget g)
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Icc (1 : ℝ) R ⊆ U) (hf : AnalyticOnNhd ℝ f U)
    (heq : EqOn f (outletPressure g) (Icc (1 : ℝ) R)) (p : ℝ) :
    {s : ℝ | s ∈ Icc (1 : ℝ) R ∧ outletPressure g s = p}.Finite := by
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, one_lt_R.le⟩
  have hR : R ∈ Icc (1 : ℝ) R := ⟨one_lt_R.le, le_rfl⟩
  have hdiff : f 1 ≠ f R := by
    rw [heq h1, heq hR]
    exact outletPressure_one_ne_at_R_of_heatBudget hg
  have hne : ∃ s ∈ Icc (1 : ℝ) R, f s ≠ p := by
    by_cases hp : f R = p
    · refine ⟨1, h1, ?_⟩
      simpa [← hp] using hdiff
    · exact ⟨R, hR, hp⟩
  have hfinite := finite_levelSet_of_analyticOnNhd hUopen hUconn hsub hf hne
  exact hfinite.subset fun s hs => ⟨hs.1, (heq hs.1).trans hs.2⟩

/-- 一般有限网络的充分条件：存在与真实压力一致的解析延拓。 -/
theorem finite_network_outletPressure_levelSet_of_analytic_extension
    {N : ℕ} (net : LinearNetwork N) {f : ℝ → ℝ} {U : Set ℝ}
    (hbudget : networkTotalHeat net ≤ 2 / 5)
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Icc (1 : ℝ) R ⊆ U) (hf : AnalyticOnNhd ℝ f U)
    (heq : EqOn f (outletPressure (networkG net)) (Icc (1 : ℝ) R)) (p : ℝ) :
    {s : ℝ | s ∈ Icc (1 : ℝ) R ∧
      outletPressure (networkG net) s = p}.Finite :=
  finite_outletPressure_levelSet_of_analytic_extension
    ((networkG_heatBudget_iff net).2 hbudget) hUopen hUconn hsub hf heq p

/-- 逐点局部解析延拓即可推出有限性，无须预先假设全局延拓。 -/
theorem finite_outletPressure_levelSet_of_local_analytic_extensions
    {g : ℝ → ℝ} (hg : HeatBudget g)
    (hlocal : ∀ s ∈ Icc (1 : ℝ) R, ∃ f : ℝ → ℝ,
      AnalyticAt ℝ f s ∧ f =ᶠ[𝓝[Icc (1 : ℝ) R] s] outletPressure g)
    (p : ℝ) :
    {s : ℝ | s ∈ Icc (1 : ℝ) R ∧ outletPressure g s = p}.Finite := by
  obtain ⟨f, U, hUopen, hUconn, hsub, hf, heq⟩ :=
    analytic_extension_of_local_extensions one_lt_R (outletPressure g) hlocal
  exact finite_outletPressure_levelSet_of_analytic_extension
    hg hUopen hUconn hsub hf heq p

/-- 有限网络的局部解析延拓充分条件。 -/
theorem finite_network_outletPressure_levelSet_of_local_analytic_extensions
    {N : ℕ} (net : LinearNetwork N)
    (hbudget : networkTotalHeat net ≤ 2 / 5)
    (hlocal : ∀ s ∈ Icc (1 : ℝ) R, ∃ f : ℝ → ℝ,
      AnalyticAt ℝ f s ∧
        f =ᶠ[𝓝[Icc (1 : ℝ) R] s] outletPressure (networkG net))
    (p : ℝ) :
    {s : ℝ | s ∈ Icc (1 : ℝ) R ∧
      outletPressure (networkG net) s = p}.Finite :=
  finite_outletPressure_levelSet_of_local_analytic_extensions
    ((networkG_heatBudget_iff net).2 hbudget) hlocal p

end TransonicReaction
