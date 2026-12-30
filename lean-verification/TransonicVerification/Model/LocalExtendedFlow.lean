import TransonicVerification.Model.SecondDerivative

set_option maxHeartbeats 8000000

/-!
# 局部四维扩展流与跨越出口的变分轨道

本模块在 `SecondDerivative` 的真实流四维扩展系统
`realState = (r, J, η, B)` 之上构造一个真正跨越出口时刻的局部四维流族
`Y s τ` 及其关于参数 `s` 的变分轨道 `V`。

设 `0 < t0 < exitTime g s0`。主要定理 `exists_localExtendedFlow` 给出
`E > exitTime g s0 - t0`、`δ > 0`、`Y : ℝ → ℝ → ℝ⁴`、`V : ℝ → ℝ⁴`，使得：

* `Y s 0 = realState g s t0`；
* `Y s` 在 `[0,E]` 上解四维扩展系统
  `∂τ Y = extendedVec g (t0+τ) (Y s τ)`，连续并落在同一个 `fourBox C` 中；
* 在 `t0+τ < exitTime g s` 时 `Y s τ = realState g s (t0+τ)`；
  在 `t0+τ = exitTime g s` 时 `Y s τ` 等于出口极限状态
  `(exitState, exitEta, exitB)`；
* `V` 是 `Y` 关于 `s` 在 `s0` 处的变分（满足线性化方程与统一差商收敛）。

证明分两段：先用已证的全局真实流把初值从 `t0` 推到紧邻出口的时刻 `t1`，
再在 `t1` 附近对四维扩展向量场使用 Picard–Lindelöf 构造跨越出口的局部流。
最后对拼接后的 `Y` 应用 `ODESensitivity.exists_uniform_variational_derivative`。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter Function MeasureTheory
open scoped Topology NNReal

private abbrev Vec4 := ℝ × ℝ × ℝ × ℝ

private lemma abs_fst_sub_le_norm4 (z w : Vec4) : |z.1 - w.1| ≤ ‖z - w‖ := by
  simpa [Real.norm_eq_abs] using norm_fst_le (z - w)

private lemma abs_snd_fst_sub_le_norm4 (z w : Vec4) :
    |z.2.1 - w.2.1| ≤ ‖z - w‖ := by
  have h1 : ‖(z - w).2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
  have h2 : |z.2.1 - w.2.1| ≤ ‖(z - w).2‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le ((z - w).2)
  exact le_trans h2 h1

private lemma abs_snd_snd_fst_sub_le_norm4 (z w : Vec4) :
    |z.2.2.1 - w.2.2.1| ≤ ‖z - w‖ := by
  have h1 : ‖(z - w).2.2‖ ≤ ‖(z - w).2‖ := norm_snd_le ((z - w).2)
  have h2 : ‖(z - w).2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
  have h3 : |z.2.2.1 - w.2.2.1| ≤ ‖(z - w).2.2‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le ((z - w).2.2)
  exact le_trans h3 (le_trans h1 h2)

private lemma abs_snd_snd_snd_sub_le_norm4 (z w : Vec4) :
    |z.2.2.2 - w.2.2.2| ≤ ‖z - w‖ := by
  have h1 : ‖(z - w).2.2‖ ≤ ‖(z - w).2‖ := norm_snd_le ((z - w).2)
  have h2 : ‖(z - w).2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
  have h3 : |z.2.2.2 - w.2.2.2| ≤ ‖(z - w).2.2‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le ((z - w).2.2)
  exact le_trans h3 (le_trans h1 h2)

/-- 固定状态 `z`，扩展向量场 `t ↦ extendedVec g t z` 在时间区间上连续，
只要 `(z.1,z.2.1,Hfun g t)` 始终落在 `flowBox3K` 中。 -/
private lemma continuousOn_extendedVec_apply {g : ℝ → ℝ} (hg : HeatBudget g)
    {z : Vec4} {a b : ℝ}
    (hr : z.1 ∈ Icc (1 / 2 : ℝ) 2) (hJ : z.2.1 ∈ Icc jOne cSplit)
    (hsub : Icc a b ⊆ Icc 0 Tmax) :
    ContinuousOn (fun t => extendedVec g t z) (Icc a b) := by
  have hHcont : ContinuousOn (fun t => Hfun g t) (Icc a b) :=
    (Hfun_continuousOn hg (le_of_lt Tmax_pos)).mono hsub
  have hcont : ContinuousOn (fun t : ℝ => extEmb g t z) (Icc a b) := by
    have h1 : ContinuousOn (fun t : ℝ => (z.1, z.2.1, Hfun g t)) (Icc a b) :=
      continuousOn_const.prodMk (continuousOn_const.prodMk hHcont)
    have h2 : ContinuousOn (fun _ : ℝ => z.2.2) (Icc a b) := continuousOn_const
    have h := h1.prodMk h2
    simpa [extEmb] using h
  have hmaps : MapsTo (fun t : ℝ => extEmb g t z) (Icc a b)
      (flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
    intro t ht
    have hbox : (z.1, z.2.1, Hfun g t) ∈ flowBox3K :=
      ⟨hr, hJ, Hfun_bounds hg (hsub ht).1⟩
    exact ⟨flowBox3K_subset_flowDomain3 hbox, trivial⟩
  have hcomp : ContinuousOn (fun t => extVec5 (extEmb g t z)) (Icc a b) :=
    (contDiffOn_extVec5.continuousOn).comp hcont hmaps
  have heq : ∀ t ∈ Icc a b, extVec5 (extEmb g t z) = extendedVec g t z := by
    intro t ht
    have hbox : (z.1, z.2.1, Hfun g t) ∈ flowBox3K :=
      ⟨hr, hJ, Hfun_bounds hg (hsub ht).1⟩
    have hdom := flowBox3K_subset_flowDomain3 hbox
    simp only [extVec5, extEmb, extendedVec, rawVec3, odeVec]
    rw [partialJac3_eq hdom]
  refine hcomp.congr ?_
  intro t ht
  exact (heq t ht).symm

/-- 在严格早于出口的任意时刻 `0 < t < exitTime g s`，真实四维状态
`realState g s` 满足扩展系统的常微分方程。 -/
lemma realState_hasDerivAt_of_lt_exit {g : ℝ → ℝ} {s t : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 < t) (ht : t < exitTime g s) :
    HasDerivAt (fun u => realState g s u)
      (extendedVec g t (realState g s t)) t := by
  have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hspec := exitTime_exitState_spec hsIcc hg
  have hT0le : exitTime g s ≤ Tmax := FirstExitSolution.T_le_Tmax hg hspec
  have hTmax : t ∈ Icc 0 Tmax :=
    ⟨le_of_lt ht0, le_trans (le_of_lt ht) hT0le⟩
  have htTmax : t < Tmax := lt_of_lt_of_le ht hT0le
  have htexit : t ∈ Icc 0 (exitTime g s) := ⟨le_of_lt ht0, le_of_lt ht⟩
  have hEq_exit := globalState_eq_exitState hsIcc hg t htexit
  have hpost := postshock_bounds (exitSolution_postshock hsIcc hg) t htexit
  have hrbox : (globalState g s t).1 ∈ Rbox := by
    rw [hEq_exit]; exact hspec.r_range t htexit
  have hJbox : (globalState g s t).2 ∈ Jbox := by
    rw [hEq_exit]; exact hspec.J_range t htexit
  have hJc : (globalState g s t).2 ≤ cSplit := by
    rw [hEq_exit]
    exact le_of_lt (lt_trans hpost.2.1 (by norm_num [cSplit]))
  have hode_eq : globalVec g t (globalState g s t) =
      odeVec g t (globalState g s t) :=
    globalVec_eq_odeVec hg hTmax hrbox hJbox hJc
  have hG : HasDerivAt (globalState g s)
      (odeVec g t (globalState g s t)) t := by
    have h := (globalState_hasDerivWithinAt hsIcc hg hTmax).hasDerivAt
      (Icc_mem_nhds ht0 htTmax)
    rwa [hode_eq] at h
  have hr : HasDerivAt (fun u => (globalState g s u).1)
      ((odeVec g t (globalState g s t)).1) t := by
    simpa using hG.hasFDerivAt.fst.hasDerivAt
  have hJ : HasDerivAt (fun u => (globalState g s u).2)
      ((odeVec g t (globalState g s t)).2) t := by
    simpa using hG.hasFDerivAt.snd.hasDerivAt
  have hη : HasDerivAt (paramEta g s)
      (varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t)) t :=
    paramEta_hasDerivAt_varEtaDot hs hg ht0 ht
  have hB : HasDerivAt (paramB g s)
      (varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
        (paramEta g s t) (paramB g s t)) t :=
    paramB_hasDerivAt_varBDot hs hg ht0 ht
  have hpair := hr.prodMk (hJ.prodMk (hη.prodMk hB))
  have hdom : ((globalState g s t).1, (globalState g s t).2, Hfun g t) ∈
      flowDomain3 :=
    flowBox3K_subset_flowDomain3 (globalState_three_mem_flowBox3K hsIcc hg htexit)
  have hflow : flowJac (globalState g s t).1 (globalState g s t).2 (Hfun g t)
      (paramEta g s t, paramB g s t) =
      (varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t),
        varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
          (paramEta g s t) (paramB g s t)) := by
    rw [← partialJac3_eq hdom, partialJac3_apply_eq_varDots hsIcc hg htexit]
  refine hpair.congr_deriv ?_
  simp only [extendedVec, realState]
  rw [hflow]

/-- 严格位于出口之前时，`realState g s` 在 `[0,T]` 上连续。 -/
lemma continuousOn_realState_of_lt_exit {g : ℝ → ℝ} {s T : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T < exitTime g s) :
    ContinuousOn (fun t => realState g s t) (Icc 0 T) := by
  have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hTle : T ≤ Tmax :=
    le_trans (le_of_lt hT)
      (FirstExitSolution.T_le_Tmax hg (exitTime_exitState_spec hsIcc hg))
  have hG : ContinuousOn (fun t => globalState g s t) (Icc 0 T) :=
    (globalState_continuousOn hsIcc hg).mono
      (fun t ht => ⟨ht.1, le_trans ht.2 hTle⟩)
  have hη : ContinuousOn (paramEta g s) (Icc 0 T) :=
    paramEta_continuousOn_prefix hs hg hT
  have hB : ContinuousOn (paramB g s) (Icc 0 T) :=
    paramB_continuousOn_prefix hs hg hT
  have h := hG.fst.prodMk (hG.snd.prodMk (hη.prodMk hB))
  simpa [realState] using h

/-- 出口延拓后的四维状态：把 `paramEta`、`paramB` 在出口时刻的值换成真实左极限。 -/
private noncomputable def exitFullState (g : ℝ → ℝ) (s t : ℝ) : Vec4 :=
  ((globalState g s t).1, (globalState g s t).2,
    exitParamEta g s t, exitParamB g s t)

private lemma exitFullState_eq_realState_of_ne {g : ℝ → ℝ} {s t : ℝ}
    (ht : t ≠ exitTime g s) :
    exitFullState g s t = realState g s t := by
  unfold exitFullState realState
  rw [exitParamEta_eq_of_ne ht, exitParamB_eq_of_ne ht]

private lemma exitFullState_at_exit (g : ℝ → ℝ) (s : ℝ) :
    exitFullState g s (exitTime g s) =
      ((globalState g s (exitTime g s)).1,
        (globalState g s (exitTime g s)).2, exitEta g s, exitB g s) := by
  simp [exitFullState, exitParamEta_at_exit, exitParamB_at_exit]

private lemma exitFullState_continuousOn {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ContinuousOn (fun t => exitFullState g s t) (Icc 0 (exitTime g s)) := by
  have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hTle : exitTime g s ≤ Tmax :=
    FirstExitSolution.T_le_Tmax hg (exitTime_exitState_spec hsIcc hg)
  have hG : ContinuousOn (fun t => globalState g s t) (Icc 0 (exitTime g s)) :=
    (globalState_continuousOn hsIcc hg).mono
      (fun t ht => ⟨ht.1, le_trans ht.2 hTle⟩)
  have hη := exitParamEta_continuousOn hs hg
  have hB := exitParamB_continuousOn hs hg
  have h := hG.fst.prodMk (hG.snd.prodMk (hη.prodMk hB))
  simpa [exitFullState] using h

/-- **局部四维流族（状态部分）**：对任意 `0 < t0 < exitTime g s0`，存在跨越
出口时刻的局部四维流族 `Y`，满足初值条件、四维扩展 ODE、同一个紧凸盒
`fourBox C` 中的一致界，并在出口之前与 `realState` 相等、在出口时刻取
出口极限状态。 -/
theorem exists_localExtendedFlow_state {g : ℝ → ℝ} (hg : HeatBudget g)
    {s0 t0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R)
    (ht0 : 0 < t0) (ht0_exit : t0 < exitTime g s0) :
    ∃ E : ℝ, exitTime g s0 - t0 < E ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∃ Y : ℝ → ℝ → ℝ × ℝ × ℝ × ℝ,
            (∀ s ∈ Ioo (s0 - δ) (s0 + δ),
              Y s 0 = realState g s t0) ∧
            (∀ s ∈ Ioo (s0 - δ) (s0 + δ),
              ContinuousOn (Y s) (Icc 0 E)) ∧
            (∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
              HasDerivWithinAt (Y s) (extendedVec g (t0 + τ) (Y s τ))
                (Icc 0 E) τ) ∧
            (∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
              Y s τ ∈ fourBox C) ∧
            (∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
              t0 + τ < exitTime g s →
                Y s τ = realState g s (t0 + τ)) ∧
            (∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
              t0 + τ = exitTime g s →
                Y s τ =
                  ((exitState g s (exitTime g s)).1,
                    (exitState g s (exitTime g s)).2,
                    exitEta g s, exitB g s)) ∧
            (∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
              t0 + τ ≤ exitTime g s →
                (Y s τ).1 = (realState g s (t0 + τ)).1 ∧
                (Y s τ).2.1 = (realState g s (t0 + τ)).2.1) := by
  classical
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  let T0 : ℝ := exitTime g s0
  have hT0pos : 0 < T0 := exitTime_pos_of_mem_Ioo hs0 hg
  have hRval : R = 5 / 4 := rfl
  have hT0ltTmax : T0 < Tmax := by
    have hle := FirstExitSolution.T_div_three_le hg (exitTime_exitState_spec hs0Icc hg)
    have hTmaxVal : Tmax = 3 / 4 := rfl
    dsimp [T0]
    rw [hTmaxVal]
    have hT0le : exitTime g s0 ≤ 3 * (R - s0) := by linarith [hle]
    linarith [hT0le, hs0.1, hRval]
  have hTmax_sub_T0 : 0 < Tmax - T0 := by linarith
  have hT0_sub_t0 : 0 < T0 - t0 := by dsimp [T0]; linarith [ht0_exit]
  let aS : ℝ := (1 + s0) / 2
  let bS : ℝ := (R + s0) / 2
  have haS : 1 < aS := by dsimp [aS]; linarith [hs0.1]
  have hbS : bS < R := by dsimp [bS]; linarith [hs0.2, hRval]
  have hs0_ab : s0 ∈ Ioo aS bS := by
    refine ⟨?_, ?_⟩
    · dsimp [aS]; linarith [hs0.1]
    · dsimp [bS]; linarith [hs0.2, hRval]
  obtain ⟨C0, hC0nonneg, hC0bound⟩ :=
    paramEta_paramB_abs_le (g := g) hg haS hbS
  let C : ℝ := C0 + 1
  have hCnonneg : 0 ≤ C := by dsimp [C]; linarith
  obtain ⟨M, L0, hMnonneg, hL0nonneg, hMbound, hLlip⟩ :=
    extendedVec_fderiv_bounds (g := g) hg (C := C)
  obtain ⟨Mj, Ljc, hLjc, hMjb⟩ := flowJac_bounds
  have hJ0_gt : jOne < jUp s0 := by
    have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
    have hlt := jUp_strictMonoOn h1 hs0Icc hs0.1
    rwa [jUp_one] at hlt
  have hJ0_lt : (globalState g s0 T0).2 < cSplit := by
    have hT0mem : T0 ∈ Icc 0 Tmax := ⟨le_of_lt hT0pos, le_of_lt hT0ltTmax⟩
    have hb := (postshock_bounds (exitSolution_postshock hs0Icc hg) T0
      ⟨le_of_lt hT0pos, le_rfl⟩).2.1
    have h343 : (343 / 100 : ℝ) < cSplit := by norm_num [cSplit]
    have hEq := globalState_eq_exitState hs0Icc hg T0 ⟨le_of_lt hT0pos, le_rfl⟩
    rw [hEq]
    linarith
  let a : ℝ := min (1 / 4)
    (min ((jUp s0 - jOne) / 2) ((cSplit - (globalState g s0 T0).2) / 2))
  have hapos : 0 < a := by
    dsimp [a]
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · linarith [hJ0_gt]
    · linarith [hJ0_lt]
  have ha_le_q : a ≤ 1 / 4 := min_le_left _ _
  have ha_le_Jlo : a ≤ (jUp s0 - jOne) / 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have ha_le_Jhi : a ≤ (cSplit - (globalState g s0 T0).2) / 2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  let Lbase : ℝ := max 100 ((Mj : ℝ) * C0)
  have hLbase_nonneg : 0 ≤ Lbase :=
    le_trans (by norm_num : (0 : ℝ) ≤ 100) (le_max_left _ _)
  let Lfield : ℝ := Lbase + M * a
  have hLfield_nonneg : 0 ≤ Lfield :=
    add_nonneg hLbase_nonneg (mul_nonneg hMnonneg hapos.le)
  let Lbig : ℝ := Lfield + 1
  have hLbigpos : 0 < Lbig := by dsimp [Lbig]; linarith
  let δ : ℝ := min (min ((T0 - t0) / 2) ((Tmax - T0) / 2)) (a / (8 * Lbig))
  have hδpos : 0 < δ := by
    refine lt_min (lt_min ?_ ?_) ?_
    · linarith [hT0_sub_t0]
    · linarith [hTmax_sub_T0]
    · positivity
  have hδ_t0 : δ ≤ (T0 - t0) / 2 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_Tmax : δ ≤ (Tmax - T0) / 2 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_a : δ ≤ a / (8 * Lbig) := min_le_right _ _
  let τ1 : ℝ := T0 - δ - t0
  have hτ1_pos : 0 < τ1 := by dsimp [τ1]; linarith
  let t1 : ℝ := t0 + τ1
  have ht1_eq : t1 = T0 - δ := by dsimp [t1, τ1]; ring
  have ht1_pos : 0 < t1 := by linarith [ht0, hτ1_pos]
  have ht1_lt_T0 : t1 < T0 := by rw [ht1_eq]; linarith [hδpos]
  have ht1_lt_Tmax : t1 < Tmax := lt_trans ht1_lt_T0 hT0ltTmax
  have ht1_lt_exit0 : t1 < exitTime g s0 := by simpa [T0] using ht1_lt_T0
  let E2 : ℝ := 2 * δ
  have hE2pos : 0 < E2 := by dsimp [E2]; linarith
  let E : ℝ := τ1 + E2
  have hE_gt : T0 - t0 < E := by dsimp [E, E2]; linarith [hδpos]
  have hE_gt_exit : exitTime g s0 - t0 < E := by simpa [T0] using hE_gt
  have hEpos : 0 < E := by linarith [hτ1_pos, hE2pos]
  have hτ1_le_E : τ1 ≤ E := by dsimp [E]; linarith [hE2pos]
  have hE_minus : E - τ1 = E2 := by dsimp [E]; ring
  have ht0E_eq : t0 + E = T0 + δ := by dsimp [E, E2, τ1, T0]; ring
  have ht0E_le_Tmax : t0 + E ≤ Tmax := by
    rw [ht0E_eq]
    linarith [hδ_Tmax]
  have ht1E2_le_Tmax : t1 + E2 ≤ Tmax := by
    rw [ht1_eq]
    dsimp [E2]
    linarith [hδ_Tmax]
  have hLE2 : Lfield * E2 ≤ a / 2 := by
    have hδL : δ * Lbig ≤ a / 8 := by
      have h1 : δ ≤ a / (8 * Lbig) := hδ_a
      have h2 : 0 < 8 * Lbig := by positivity
      calc
        δ * Lbig ≤ (a / (8 * Lbig)) * Lbig := by gcongr
        _ = a / 8 := by field_simp [ne_of_gt hLbigpos]
    have hE2L : E2 * Lfield ≤ a / 4 := by
      calc
        E2 * Lfield = 2 * (δ * Lfield) := by dsimp [E2]; ring
        _ ≤ 2 * (δ * Lbig) := by
          gcongr
          dsimp [Lbig]
          linarith
        _ ≤ 2 * (a / 8) := by gcongr
        _ = a / 4 := by ring
    calc
      Lfield * E2 = E2 * Lfield := by ring
      _ ≤ a / 4 := hE2L
      _ ≤ a / 2 := by linarith [hapos.le]
  -- 初值在 `t1` 处关于 `s` 连续
  obtain ⟨Z1, hZ1⟩ := exists_realState_hasDerivAt (g := g) (s0 := s0) (t := t1)
    hs0 hg (le_of_lt ht1_pos) ht1_lt_exit0
  have hcont_real1 : ContinuousAt (fun s => realState g s t1) s0 := hZ1.continuousAt
  have hev_exit : ∀ᶠ s in 𝓝 s0, t1 < exitTime g s :=
    (exitTime_hasDerivAt hs0 hg).continuousAt.eventually (Ioi_mem_nhds ht1_lt_exit0)
  have hev_close : ∀ᶠ s in 𝓝 s0,
      dist (realState g s t1) (realState g s0 t1) < a / 2 :=
    hcont_real1.eventually (Metric.ball_mem_nhds (realState g s0 t1) (by linarith [hapos]))
  obtain ⟨δe, hδepos, hδe⟩ := Metric.mem_nhds_iff.mp (hev_exit.and hev_close)
  let δs : ℝ := min (min (s0 - aS) (bS - s0)) δe
  have hδspos : 0 < δs := by
    refine lt_min (lt_min ?_ ?_) hδepos
    · dsimp [aS]; linarith [hs0.1]
    · dsimp [bS]; linarith [hs0.2, hRval]
  have hδs_ab1 : δs ≤ s0 - aS := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδs_ab2 : δs ≤ bS - s0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδs_e : δs ≤ δe := min_le_right _ _
  have hmem_ab : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), s ∈ Ioo aS bS := by
    intro s hs
    refine ⟨?_, ?_⟩ <;> linarith [hs.1, hs.2, hδs_ab1, hδs_ab2]
  have hmem_1R : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), s ∈ Ioo (1 : ℝ) R := by
    intro s hs
    have h := hmem_ab s hs
    exact ⟨lt_trans haS h.1, lt_trans h.2 hbS⟩
  have hdist_lt_δe : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), dist s s0 < δe := by
    intro s hs
    rw [Real.dist_eq]
    have hlt : |s - s0| < δs := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    exact lt_of_lt_of_le hlt hδs_e
  have hmem_exit : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), t1 < exitTime g s := by
    intro s hs
    exact (hδe (hdist_lt_δe s hs)).1
  have hmem_close : ∀ s ∈ Ioo (s0 - δs) (s0 + δs),
      dist (realState g s t1) (realState g s0 t1) < a / 2 := by
    intro s hs
    exact (hδe (hdist_lt_δe s hs)).2
  -- 真实流在严格早于出口时的盒界
  have hreal_mem : ∀ s ∈ Ioo aS bS, ∀ t : ℝ, t ∈ Icc 0 Tmax →
      t < exitTime g s → realState g s t ∈ fourBox C := by
    intro s hs t ht htexit
    have hsIoo1R : s ∈ Ioo (1 : ℝ) R := ⟨lt_trans haS hs.1, lt_trans hs.2 hbS⟩
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo1R.1, le_of_lt hsIoo1R.2⟩
    have hbox := globalState_three_mem_flowBox3K hsIcc hg ⟨ht.1, le_of_lt htexit⟩
    have hmm := hC0bound s hs t ht htexit
    have hη := abs_le.mp hmm.1
    have hB := abs_le.mp hmm.2
    rw [show realState g s t =
      ((globalState g s t).1, (globalState g s t).2, paramEta g s t, paramB g s t) from rfl]
    refine ⟨hbox.1, hbox.2.1, ?_, ?_⟩
    · dsimp [C]
      constructor <;> linarith [hη.1, hη.2]
    · dsimp [C]
      constructor <;> linarith [hB.1, hB.2]
  let xstar1 : Vec4 := realState g s0 t1
  have hxstar1_four : xstar1 ∈ fourBox C :=
    hreal_mem s0 hs0_ab t1 ⟨le_of_lt ht1_pos, le_of_lt ht1_lt_Tmax⟩ ht1_lt_exit0
  have hxstar1_r_ge1 : 1 ≤ xstar1.1 := by
    have h := globalSol_r_ge_one (g := g) hg
      (z := globalState g s0)
      (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
      (globalState_zero hs0Icc hg) hs0Icc t1
      ⟨le_of_lt ht1_pos, le_of_lt ht1_lt_Tmax⟩
    simpa [xstar1, realState] using h
  have hxstar1_r_le_R : xstar1.1 ≤ R := by
    have hmono := globalSol_r_monotone (g := g) hg
      (z := globalState g s0)
      (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
      (globalState_zero hs0Icc hg) hs0Icc
    have h := hmono ⟨le_of_lt ht1_pos, le_of_lt ht1_lt_Tmax⟩
      ⟨le_of_lt hT0pos, le_of_lt hT0ltTmax⟩ (le_of_lt ht1_lt_T0)
    have hR : (globalState g s0 T0).1 = R := by
      have heq := globalState_eq_exitState hs0Icc hg T0 ⟨le_of_lt hT0pos, le_rfl⟩
      rw [heq]
      exact exitState_r_exit hs0Icc hg
    have h' : (globalState g s0 t1).1 ≤ R := by simpa [hR] using h
    simpa [xstar1, realState] using h'
  have hxstar1_J_ge : jUp s0 ≤ xstar1.2.1 := by
    have hmono := globalSol_J_monotone (g := g) hg
      (z := globalState g s0)
      (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
    have h := hmono ⟨le_rfl, le_of_lt Tmax_pos⟩
      ⟨le_of_lt ht1_pos, le_of_lt ht1_lt_Tmax⟩ (le_of_lt ht1_pos)
    have h0 : (globalState g s0 0).2 = jUp s0 := by rw [globalState_zero hs0Icc hg]
    have h' : jUp s0 ≤ (globalState g s0 t1).2 := by simpa [h0] using h
    simpa [xstar1, realState] using h'
  have hxstar1_J_le : xstar1.2.1 ≤ (globalState g s0 T0).2 := by
    have hmono := globalSol_J_monotone (g := g) hg
      (z := globalState g s0)
      (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
    have h := hmono ⟨le_of_lt ht1_pos, le_of_lt ht1_lt_Tmax⟩
      ⟨le_of_lt hT0pos, le_of_lt hT0ltTmax⟩ (le_of_lt ht1_lt_T0)
    simpa [xstar1, realState] using h
  have hxη : |xstar1.2.2.1| ≤ C0 := by
    have h := (hC0bound s0 hs0_ab t1
      ⟨le_of_lt ht1_pos, le_of_lt ht1_lt_Tmax⟩ ht1_lt_exit0).1
    simpa [xstar1, realState] using h
  have hxB : |xstar1.2.2.2| ≤ C0 := by
    have h := (hC0bound s0 hs0_ab t1
      ⟨le_of_lt ht1_pos, le_of_lt ht1_lt_Tmax⟩ ht1_lt_exit0).2
    simpa [xstar1, realState] using h
  have hball_four : ∀ z ∈ Metric.closedBall xstar1 a, z ∈ fourBox C := by
    intro z hz
    have hzn : ‖z - xstar1‖ ≤ a := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hdr : |z.1 - xstar1.1| ≤ a := le_trans (abs_fst_sub_le_norm4 z xstar1) hzn
    have hdJ : |z.2.1 - xstar1.2.1| ≤ a :=
      le_trans (abs_snd_fst_sub_le_norm4 z xstar1) hzn
    have hdη : |z.2.2.1 - xstar1.2.2.1| ≤ a :=
      le_trans (abs_snd_snd_fst_sub_le_norm4 z xstar1) hzn
    have hdB : |z.2.2.2 - xstar1.2.2.2| ≤ a :=
      le_trans (abs_snd_snd_snd_sub_le_norm4 z xstar1) hzn
    have hr1 := abs_le.mp hdr
    have hJ1 := abs_le.mp hdJ
    have hη1 := abs_le.mp hdη
    have hB1 := abs_le.mp hdB
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · linarith [hr1.1, hxstar1_r_ge1, ha_le_q]
      · linarith [hr1.2, hxstar1_r_le_R, ha_le_q, hRval]
    · constructor
      · linarith [hJ1.1, hxstar1_J_ge, ha_le_Jlo, hJ0_gt]
      · linarith [hJ1.2, hxstar1_J_le, ha_le_Jhi, hJ0_lt]
    · have hx := abs_le.mp hxη
      dsimp [C]
      constructor
      · linarith [hη1.1, hη1.2, hx.1, hx.2, ha_le_q]
      · linarith [hη1.1, hη1.2, hx.1, hx.2, ha_le_q]
    · have hx := abs_le.mp hxB
      dsimp [C]
      constructor
      · linarith [hB1.1, hB1.2, hx.1, hx.2, ha_le_q]
      · linarith [hB1.1, hB1.2, hx.1, hx.2, ha_le_q]
  have hdiffOnBox : ∀ t ∈ Icc 0 Tmax, ∀ z ∈ fourBox C,
      DifferentiableAt ℝ (extendedVec g t) z := by
    intro t ht z hz
    exact differentiableAt_extendedVec (g := g) (t := t) (z := z)
      (flowBox3K_subset_flowDomain3 ⟨hz.1, hz.2.1, Hfun_bounds hg ht.1⟩)
  have hAbound : ∀ t ∈ Icc 0 Tmax, ∀ z ∈ fourBox C,
      ‖fderiv ℝ (extendedVec g t) z‖ ≤ M := by
    intro t ht z hz
    exact hMbound t ht z hz
  have hAlip : ∀ t ∈ Icc 0 Tmax, ∀ z ∈ fourBox C, ∀ w ∈ fourBox C,
      ‖fderiv ℝ (extendedVec g t) z - fderiv ℝ (extendedVec g t) w‖ ≤
        L0 * ‖z - w‖ := by
    intro t ht z hz w hw
    exact hLlip t ht z w hz hw
  let MN : ℝ≥0 := ⟨M, hMnonneg⟩
  have hfield_lip_box : ∀ t ∈ Icc 0 Tmax,
      LipschitzOnWith MN (extendedVec g t) (fourBox C) := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := extendedVec g t) (s := fourBox C) (C := M)
      (fun y hy => hdiffOnBox t ht y hy)
      (fun y hy => hAbound t ht y hy)
      (convex_fourBox C) hw hz
    change ‖extendedVec g t z - extendedVec g t w‖ ≤ M * ‖z - w‖
    exact hmean
  have hxstar_bound : ∀ t ∈ Icc 0 Tmax, ‖extendedVec g t xstar1‖ ≤ Lbase := by
    intro t ht
    have hZr : 1 ≤ xstar1.1 := hxstar1_r_ge1
    have hZJlo : jOne ≤ xstar1.2.1 := le_trans (le_of_lt hJ0_gt) hxstar1_J_ge
    have hZJhi : xstar1.2.1 ≤ cSplit := le_trans hxstar1_J_le (le_of_lt hJ0_lt)
    have hbox3 : (xstar1.1, xstar1.2.1, Hfun g t) ∈ flowBox3K :=
      ⟨⟨le_trans (by norm_num) hZr, le_trans hxstar1_r_le_R (by norm_num [R])⟩,
        ⟨hZJlo, hZJhi⟩, Hfun_bounds hg ht.1⟩
    have hdom := flowBox3K_subset_flowDomain3 hbox3
    have hw : ‖odeVec g t (xstar1.1, xstar1.2.1)‖ ≤ 100 :=
      odeVec_norm_le_of_box hZr hZJlo hZJhi (Hfun_bounds hg ht.1)
    have hηBnorm : ‖(xstar1.2.2.1, xstar1.2.2.2)‖ ≤ C0 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le hxη hxB
    have hv : ‖flowJac xstar1.1 xstar1.2.1 (Hfun g t)
        (xstar1.2.2.1, xstar1.2.2.2)‖ ≤ (Mj : ℝ) * C0 := by
      have hp : flowJac xstar1.1 xstar1.2.1 (Hfun g t) =
          partialJac3 (xstar1.1, xstar1.2.1, Hfun g t) :=
        (partialJac3_eq hdom).symm
      rw [hp]
      calc
        ‖partialJac3 (xstar1.1, xstar1.2.1, Hfun g t)
            (xstar1.2.2.1, xstar1.2.2.2)‖
            ≤ ‖partialJac3 (xstar1.1, xstar1.2.1, Hfun g t)‖ *
                ‖(xstar1.2.2.1, xstar1.2.2.2)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (Mj : ℝ) * C0 := by
          exact mul_le_mul (hMjb.1 _ hbox3) hηBnorm (norm_nonneg _)
            (NNReal.coe_nonneg Mj)
    have hw1 : |(odeVec g t (xstar1.1, xstar1.2.1)).1| ≤ 100 :=
      le_trans (by simpa [Real.norm_eq_abs] using
        norm_fst_le (odeVec g t (xstar1.1, xstar1.2.1))) hw
    have hw2 : |(odeVec g t (xstar1.1, xstar1.2.1)).2| ≤ 100 :=
      le_trans (by simpa [Real.norm_eq_abs] using
        norm_snd_le (odeVec g t (xstar1.1, xstar1.2.1))) hw
    have hv1 : |(flowJac xstar1.1 xstar1.2.1 (Hfun g t)
        (xstar1.2.2.1, xstar1.2.2.2)).1| ≤ (Mj : ℝ) * C0 :=
      le_trans (by simpa [Real.norm_eq_abs] using
        norm_fst_le (flowJac xstar1.1 xstar1.2.1 (Hfun g t)
          (xstar1.2.2.1, xstar1.2.2.2))) hv
    have hv2 : |(flowJac xstar1.1 xstar1.2.1 (Hfun g t)
        (xstar1.2.2.1, xstar1.2.2.2)).2| ≤ (Mj : ℝ) * C0 :=
      le_trans (by simpa [Real.norm_eq_abs] using
        norm_snd_le (flowJac xstar1.1 xstar1.2.1 (Hfun g t)
          (xstar1.2.2.1, xstar1.2.2.2))) hv
    have hnorm : ‖extendedVec g t xstar1‖ =
        max |(odeVec g t (xstar1.1, xstar1.2.1)).1|
          (max |(odeVec g t (xstar1.1, xstar1.2.1)).2|
            (max |(flowJac xstar1.1 xstar1.2.1 (Hfun g t)
                (xstar1.2.2.1, xstar1.2.2.2)).1|
              |(flowJac xstar1.1 xstar1.2.1 (Hfun g t)
                (xstar1.2.2.1, xstar1.2.2.2)).2|)) := by
      simp [extendedVec, Prod.norm_def, Real.norm_eq_abs]
    rw [hnorm]
    dsimp [Lbase]
    exact max_le (le_trans hw1 (le_max_left _ _))
      (max_le (le_trans hw2 (le_max_left _ _))
        (max_le (le_trans hv1 (le_max_right _ _))
          (le_trans hv2 (le_max_right _ _))))
  have hpert : ∀ t ∈ Icc 0 Tmax, ∀ z ∈ Metric.closedBall xstar1 a,
      ‖extendedVec g t z - extendedVec g t xstar1‖ ≤ M * a := by
    intro t ht z hz
    have hzn : ‖z - xstar1‖ ≤ a := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := extendedVec g t) (s := Metric.closedBall xstar1 a) (C := M)
      (fun y hy => hdiffOnBox t ht y (hball_four y hy))
      (fun y hy => hAbound t ht y (hball_four y hy))
      (convex_closedBall xstar1 a)
      (Metric.mem_closedBall_self (le_of_lt hapos)) hz
    calc
      ‖extendedVec g t z - extendedVec g t xstar1‖ ≤ M * dist z xstar1 := hmean
      _ = M * ‖z - xstar1‖ := by rw [dist_eq_norm]
      _ ≤ M * a := mul_le_mul_of_nonneg_left hzn hMnonneg
  have hfield_ball_bound : ∀ t ∈ Icc 0 Tmax, ∀ z ∈ Metric.closedBall xstar1 a,
      ‖extendedVec g t z‖ ≤ Lfield := by
    intro t ht z hz
    have h1 := hxstar_bound t ht
    have h2 := hpert t ht z hz
    calc
      ‖extendedVec g t z‖
          = ‖(extendedVec g t z - extendedVec g t xstar1) +
              extendedVec g t xstar1‖ := by rw [sub_add_cancel]
      _ ≤ ‖extendedVec g t z - extendedVec g t xstar1‖ +
            ‖extendedVec g t xstar1‖ := norm_add_le _ _
      _ ≤ M * a + Lbase := add_le_add h2 h1
      _ = Lfield := by dsimp [Lfield]; ring
  let aN : ℝ≥0 := ⟨a, hapos.le⟩
  let rN : ℝ≥0 := ⟨a / 2, by linarith [hapos]⟩
  let LN : ℝ≥0 := ⟨Lfield, hLfield_nonneg⟩
  let f2 : ℝ → Vec4 → Vec4 := fun τ z => extendedVec g (t1 + τ) z
  have hsub_t : Icc t1 (t1 + E2) ⊆ Icc 0 Tmax := by
    intro t ht
    exact ⟨le_trans (le_of_lt ht1_pos) ht.1, le_trans ht.2 ht1E2_le_Tmax⟩
  have hPL : IsPicardLindelof f2 (⟨0, le_rfl, hE2pos.le⟩ : Icc (0 : ℝ) E2)
      xstar1 aN rN LN MN := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      have htmax : t1 + τ ∈ Icc 0 Tmax :=
        hsub_t ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hdiff : ∀ y ∈ Metric.closedBall xstar1 a,
          DifferentiableAt ℝ (f2 τ) y := by
        intro y hy
        exact hdiffOnBox (t1 + τ) htmax y (hball_four y hy)
      have hbound : ∀ y ∈ Metric.closedBall xstar1 a,
          ‖fderiv ℝ (f2 τ) y‖ ≤ M := by
        intro y hy
        exact hAbound (t1 + τ) htmax y (hball_four y hy)
      have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := f2 τ) (s := Metric.closedBall xstar1 a) (C := M)
        hdiff hbound (convex_closedBall xstar1 a) hw hz
      change ‖f2 τ z - f2 τ w‖ ≤ M * ‖z - w‖
      exact hmean
    · intro z hz
      have hzbox := hball_four z hz
      have hcont_t : ContinuousOn (fun t => extendedVec g t z) (Icc t1 (t1 + E2)) :=
        continuousOn_extendedVec_apply hg hzbox.1 hzbox.2.1 hsub_t
      have hshift : ContinuousOn (fun τ : ℝ => t1 + τ) (Icc 0 E2) :=
        continuousOn_const.add continuousOn_id
      have hmaps : MapsTo (fun τ : ℝ => t1 + τ) (Icc 0 E2) (Icc t1 (t1 + E2)) := by
        intro τ hτ
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hcomp := hcont_t.comp hshift hmaps
      simpa [f2, Function.comp_def] using hcomp
    · intro τ hτ z hz
      have htmax : t1 + τ ∈ Icc 0 Tmax :=
        hsub_t ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      change ‖extendedVec g (t1 + τ) z‖ ≤ Lfield
      exact hfield_ball_bound (t1 + τ) htmax z hz
    · have hmax : max (E2 - 0) (0 - 0) = E2 := by
        rw [sub_zero, sub_zero, max_eq_left hE2pos.le]
      rw [hmax]
      have hle : rN ≤ aN := by
        rw [← NNReal.coe_le_coe]
        change a / 2 ≤ a
        linarith [hapos]
      rw [← NNReal.coe_sub hle]
      have hrhs : ((aN - rN : ℝ≥0) : ℝ) = a / 2 := by
        rw [NNReal.coe_sub hle]
        change a - a / 2 = a / 2
        ring
      rw [hrhs]
      change Lfield * E2 ≤ a / 2
      exact hLE2
  have hexist : ∀ s ∈ Ioo (s0 - δs) (s0 + δs),
      ∃ αf : ℝ → Vec4,
        αf 0 = realState g s t1 ∧
        (∀ τ ∈ Icc 0 E2,
          HasDerivWithinAt αf (extendedVec g (t1 + τ) (αf τ)) (Icc 0 E2) τ) ∧
        (∀ τ ∈ Icc 0 E2, αf τ ∈ Metric.closedBall xstar1 a) := by
    intro s hs
    have hz : realState g s t1 ∈ Metric.closedBall xstar1 rN := by
      rw [Metric.mem_closedBall]
      have hlt := hmem_close s hs
      have hrN : (rN : ℝ) = a / 2 := rfl
      rw [hrN]
      exact le_of_lt hlt
    obtain ⟨αf, hα0f, hαodef, hαmemf⟩ :=
      IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt_mem hPL hz
    exact ⟨αf, hα0f, hαodef, hαmemf⟩
  let α : ℝ → ℝ → Vec4 := fun s τ =>
    if hs : s ∈ Ioo (s0 - δs) (s0 + δs) then
      Classical.choose (hexist s hs) τ
    else xstar1
  have hα_eq : ∀ s (hs : s ∈ Ioo (s0 - δs) (s0 + δs)),
      α s = Classical.choose (hexist s hs) := by
    intro s hs
    funext τ
    dsimp [α]
    rw [dif_pos hs]
  have hα0 : ∀ s (hs : s ∈ Ioo (s0 - δs) (s0 + δs)),
      α s 0 = realState g s t1 := by
    intro s hs
    rw [hα_eq s hs]
    exact (Classical.choose_spec (hexist s hs)).1
  have hαode : ∀ s (hs : s ∈ Ioo (s0 - δs) (s0 + δs)), ∀ τ ∈ Icc 0 E2,
      HasDerivWithinAt (α s) (extendedVec g (t1 + τ) (α s τ)) (Icc 0 E2) τ := by
    intro s hs τ hτ
    rw [hα_eq s hs]
    exact (Classical.choose_spec (hexist s hs)).2.1 τ hτ
  have hαmem : ∀ s (hs : s ∈ Ioo (s0 - δs) (s0 + δs)), ∀ τ ∈ Icc 0 E2,
      α s τ ∈ Metric.closedBall xstar1 a := by
    intro s hs τ hτ
    rw [hα_eq s hs]
    exact (Classical.choose_spec (hexist s hs)).2.2 τ hτ
  let Y : ℝ → ℝ → Vec4 := fun s τ =>
    if hs : s ∈ Ioo (s0 - δs) (s0 + δs) then
      if τ ≤ τ1 then realState g s (t0 + τ) else α s (τ - τ1)
    else xstar1
  have hY_eq_left : ∀ s (hs : s ∈ Ioo (s0 - δs) (s0 + δs)), ∀ τ,
      τ ≤ τ1 → Y s τ = realState g s (t0 + τ) := by
    intro s hs τ hτ
    dsimp [Y]
    rw [if_pos hs, if_pos hτ]
  have hY_eq_right : ∀ s (hs : s ∈ Ioo (s0 - δs) (s0 + δs)), ∀ τ,
      τ1 ≤ τ → Y s τ = α s (τ - τ1) := by
    intro s hs τ hτ
    dsimp [Y]
    rw [if_pos hs]
    by_cases h : τ ≤ τ1
    · rw [if_pos h]
      have hτeq : τ = τ1 := le_antisymm h hτ
      subst hτeq
      rw [show τ1 - τ1 = (0 : ℝ) by ring, hα0 s hs]
    · rw [if_neg h]
  have hY0 : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), Y s 0 = realState g s t0 := by
    intro s hs
    simpa using hY_eq_left s hs 0 (by linarith [hτ1_pos])
  have hYcont : ∀ s ∈ Ioo (s0 - δs) (s0 + δs),
      ContinuousOn (Y s) (Icc 0 E) := by
    intro s hs
    have hsIoo := hmem_1R s hs
    have hrealcont : ContinuousOn (fun t => realState g s t) (Icc 0 t1) :=
      continuousOn_realState_of_lt_exit hsIoo hg (hmem_exit s hs)
    have hLcont : ContinuousOn (fun τ => realState g s (t0 + τ)) (Icc 0 τ1) := by
      have hshift : ContinuousOn (fun τ : ℝ => t0 + τ) (Icc 0 τ1) :=
        continuousOn_const.add continuousOn_id
      have hmaps : MapsTo (fun τ : ℝ => t0 + τ) (Icc 0 τ1) (Icc 0 t1) := by
        intro τ hτ
        exact ⟨by linarith [hτ.1, ht0], by linarith [hτ.2]⟩
      have h := hrealcont.comp hshift hmaps
      simpa [Function.comp_def] using h
    have hαcont : ContinuousOn (α s) (Icc 0 E2) :=
      fun τ hτ => (hαode s hs τ hτ).continuousWithinAt
    have hRcont : ContinuousOn (fun τ => α s (τ - τ1)) (Icc τ1 E) := by
      have hshift : ContinuousOn (fun τ : ℝ => τ - τ1) (Icc τ1 E) :=
        continuousOn_id.sub continuousOn_const
      have hmaps : MapsTo (fun τ : ℝ => τ - τ1) (Icc τ1 E) (Icc 0 E2) := by
        intro τ hτ
        constructor
        · linarith [hτ.1]
        · have hm := hE_minus
          linarith [hτ.2, hm]
      have h := hαcont.comp hshift hmaps
      simpa [Function.comp_def] using h
    have hL' : ContinuousOn (Y s) (Icc 0 τ1) :=
      hLcont.congr (fun τ hτ => hY_eq_left s hs τ hτ.2)
    have hR' : ContinuousOn (Y s) (Icc τ1 E) :=
      hRcont.congr (fun τ hτ => hY_eq_right s hs τ hτ.1)
    have hunion := hL'.union_of_isClosed hR' isClosed_Icc isClosed_Icc
    simpa [Icc_union_Icc_eq_Icc (le_of_lt hτ1_pos) hτ1_le_E] using hunion
  have hYode : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), ∀ τ ∈ Icc 0 E,
      HasDerivWithinAt (Y s) (extendedVec g (t0 + τ) (Y s τ)) (Icc 0 E) τ := by
    intro s hs τ hτ
    obtain ⟨hτ0, hτE⟩ := hτ
    have hsIoo := hmem_1R s hs
    by_cases hlt : τ < τ1
    · have htlt : t0 + τ < t1 := by linarith
      have htexit : t0 + τ < exitTime g s := lt_trans htlt (hmem_exit s hs)
      have hreal_at : HasDerivAt (fun t => realState g s t)
          (extendedVec g (t0 + τ) (realState g s (t0 + τ))) (t0 + τ) :=
        realState_hasDerivAt_of_lt_exit hsIoo hg (by linarith [hτ0, ht0]) htexit
      have hshift : HasDerivAt (fun u : ℝ => t0 + u) 1 τ := by
        simpa using (hasDerivAt_id τ).const_add t0
      have hcomp : HasDerivAt (fun u => realState g s (t0 + u))
          (extendedVec g (t0 + τ) (realState g s (t0 + τ))) τ := by
        have h := hreal_at.hasFDerivAt.comp_hasDerivAt τ hshift
        simpa [Function.comp_def] using h
      have hf_full : HasDerivWithinAt (fun u => realState g s (t0 + u))
          (extendedVec g (t0 + τ) (realState g s (t0 + τ))) (Icc 0 E) τ :=
        hcomp.hasDerivWithinAt
      have hev : Y s =ᶠ[𝓝[Icc 0 E] τ] (fun u => realState g s (t0 + u)) := by
        have hneigh : Iio τ1 ∈ 𝓝 τ := Iio_mem_nhds hlt
        filter_upwards [nhdsWithin_le_nhds hneigh] with u hu
        exact hY_eq_left s hs u (le_of_lt hu)
      have hx : Y s τ = realState g s (t0 + τ) := hY_eq_left s hs τ (le_of_lt hlt)
      have hcong := hf_full.congr_of_eventuallyEq hev hx
      refine hcong.congr_deriv ?_
      rw [hx]
    · by_cases hgt : τ1 < τ
      · have hτ'pos : 0 < τ - τ1 := by linarith
        have hτ'le : τ - τ1 ≤ E2 := by have hm := hE_minus; linarith
        have hαd : HasDerivWithinAt (α s)
            (extendedVec g (t1 + (τ - τ1)) (α s (τ - τ1))) (Icc 0 E2) (τ - τ1) :=
          hαode s hs (τ - τ1) ⟨le_of_lt hτ'pos, hτ'le⟩
        have hshift : HasDerivWithinAt (fun u : ℝ => u - τ1) 1 (Icc τ1 E) τ := by
          simpa using ((hasDerivAt_id τ).sub_const τ1).hasDerivWithinAt
        have hmaps : MapsTo (fun u : ℝ => u - τ1) (Icc τ1 E) (Icc 0 E2) := by
          intro u hu
          constructor
          · linarith [hu.1]
          · have hm := hE_minus
            linarith [hu.2, hm]
        have hcomp : HasDerivWithinAt (fun u => α s (u - τ1))
            (extendedVec g (t1 + (τ - τ1)) (α s (τ - τ1))) (Icc τ1 E) τ := by
          have hc := hαd.hasFDerivWithinAt.comp_hasDerivWithinAt τ hshift hmaps
          simpa [Function.comp_def] using hc
        have hf_piece : HasDerivWithinAt (fun u => α s (u - τ1))
            (extendedVec g (t1 + (τ - τ1)) (α s (τ - τ1))) (Icc τ1 E) τ := by
          exact hcomp
        have hmemE : Icc τ1 E ∈ 𝓝[Icc 0 E] τ := by
          have hIoi : Ioi τ1 ∈ 𝓝 τ := Ioi_mem_nhds hgt
          exact mem_of_superset
            (inter_mem (nhdsWithin_le_nhds hIoi) self_mem_nhdsWithin)
            (fun u hu => ⟨le_of_lt hu.1, hu.2.2⟩)
        have hf_full := hf_piece.mono_of_mem_nhdsWithin hmemE
        have hev : Y s =ᶠ[𝓝[Icc 0 E] τ] (fun u => α s (u - τ1)) := by
          have hIoi : Ioi τ1 ∈ 𝓝 τ := Ioi_mem_nhds hgt
          filter_upwards [nhdsWithin_le_nhds hIoi] with u hu
          exact hY_eq_right s hs u (le_of_lt hu)
        have hx : Y s τ = α s (τ - τ1) := hY_eq_right s hs τ (le_of_lt hgt)
        have hcong := hf_full.congr_of_eventuallyEq hev hx
        refine hcong.congr_deriv ?_
        rw [hx]
        have ht_eq : t1 + (τ - τ1) = t0 + τ := by dsimp [t1]; ring
        rw [ht_eq]
      · have hτeq : τ = τ1 := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst hτeq
        have hreal_at : HasDerivAt (fun t => realState g s t)
            (extendedVec g t1 (realState g s t1)) t1 := by
          have h := realState_hasDerivAt_of_lt_exit hsIoo hg ht1_pos (hmem_exit s hs)
          simpa using h
        have hshiftL : HasDerivAt (fun u : ℝ => t0 + u) 1 τ1 := by
          simpa using (hasDerivAt_id τ1).const_add t0
        have hcompL : HasDerivAt (fun u => realState g s (t0 + u))
            (extendedVec g t1 (realState g s t1)) τ1 := by
          have h := hreal_at.hasFDerivAt.comp_hasDerivAt τ1 hshiftL
          simpa [Function.comp_def] using h
        have hL : HasDerivWithinAt (Y s)
            (extendedVec g t1 (realState g s t1)) (Icc 0 τ1) τ1 :=
          (hcompL.hasDerivWithinAt (s := Icc 0 τ1)).congr
            (fun u hu => hY_eq_left s hs u hu.2)
            (hY_eq_left s hs τ1 le_rfl)
        have hαd0 : HasDerivWithinAt (α s)
            (extendedVec g (t1 + 0) (α s 0)) (Icc 0 E2) 0 :=
          hαode s hs 0 ⟨le_rfl, le_of_lt hE2pos⟩
        have hshiftR : HasDerivWithinAt (fun u : ℝ => u - τ1) 1 (Icc τ1 E) τ1 := by
          simpa using ((hasDerivAt_id τ1).sub_const τ1).hasDerivWithinAt
        have hmapsR : MapsTo (fun u : ℝ => u - τ1) (Icc τ1 E) (Icc 0 E2) := by
          intro u hu
          constructor
          · linarith [hu.1]
          · have hm := hE_minus
            linarith [hu.2, hm]
        have hcompR : HasDerivWithinAt (fun u => α s (u - τ1))
            (extendedVec g (t1 + 0) (α s 0)) (Icc τ1 E) τ1 := by
          have hαd_at : HasDerivWithinAt (α s)
              (extendedVec g (t1 + 0) (α s 0)) (Icc 0 E2) (τ1 - τ1) := by
            simpa using hαd0
          have hc := hαd_at.hasFDerivWithinAt.comp_hasDerivWithinAt
            (f := fun u : ℝ => u - τ1) (x := τ1) hshiftR hmapsR
          simpa [Function.comp_def] using hc
        have hfR : HasDerivWithinAt (fun u => α s (u - τ1))
            (extendedVec g (t1 + 0) (α s 0)) (Icc τ1 E) τ1 := by
          exact hcompR
        have hR0 : HasDerivWithinAt (Y s)
            (extendedVec g (t1 + 0) (α s 0)) (Icc τ1 E) τ1 :=
          hfR.congr (fun u hu => hY_eq_right s hs u hu.1)
            (hY_eq_right s hs τ1 le_rfl)
        have hder_eq : extendedVec g (t1 + 0) (α s 0) =
            extendedVec g (t0 + τ1) (Y s τ1) := by
          rw [show t1 + 0 = t0 + τ1 by dsimp [t1]; ring,
            show α s 0 = Y s τ1 by rw [hα0 s hs, hY_eq_left s hs τ1 le_rfl]]
        have hR : HasDerivWithinAt (Y s)
            (extendedVec g (t0 + τ1) (Y s τ1)) (Icc τ1 E) τ1 := by
          rwa [hder_eq] at hR0
        have hYτ1 : Y s τ1 = realState g s t1 := by
          simpa [t1] using hY_eq_left s hs τ1 le_rfl
        have hL' : HasDerivWithinAt (Y s)
            (extendedVec g (t0 + τ1) (Y s τ1)) (Icc 0 τ1) τ1 := by
          rw [hYτ1]
          simpa [t1] using hL
        have hunion := hL'.union hR
        have hset : Icc 0 τ1 ∪ Icc τ1 E = Icc 0 E :=
          Icc_union_Icc_eq_Icc (le_of_lt hτ1_pos) hτ1_le_E
        rw [hset] at hunion
        simpa [t1] using hunion
  have hYmem : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), ∀ τ ∈ Icc 0 E,
      Y s τ ∈ fourBox C := by
    intro s hs τ hτ
    by_cases h : τ ≤ τ1
    · rw [hY_eq_left s hs τ h]
      have htmax : t0 + τ ∈ Icc 0 Tmax := by
        refine ⟨by linarith [hτ.1, ht0], ?_⟩
        have hle : t0 + τ ≤ t1 := by linarith [h]
        exact le_trans hle (le_of_lt ht1_lt_Tmax)
      have htexit : t0 + τ < exitTime g s := by
        have hle : t0 + τ ≤ t1 := by linarith [h]
        exact lt_of_le_of_lt hle (hmem_exit s hs)
      exact hreal_mem s (hmem_ab s hs) (t0 + τ) htmax htexit
    · have hgt : τ1 < τ := lt_of_not_ge h
      rw [hY_eq_right s hs τ (le_of_lt hgt)]
      have hτ' : τ - τ1 ∈ Icc 0 E2 := by
        constructor
        · linarith [hgt]
        · have hm := hE_minus
          linarith [hτ.2, hm]
      exact hball_four _ (hαmem s hs (τ - τ1) hτ')
  have hcmp_lt : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), ∀ τ ∈ Icc 0 E,
      t0 + τ < exitTime g s → Y s τ = realState g s (t0 + τ) := by
    intro s hs τ hτ hlt
    by_cases hle : τ ≤ τ1
    · exact hY_eq_left s hs τ hle
    · have hgtτ : τ1 < τ := lt_of_not_ge hle
      have hsIoo := hmem_1R s hs
      have hτpos : 0 < τ := lt_of_lt_of_le hτ1_pos (le_of_lt hgtτ)
      have hb_lt_exit : t0 + τ < exitTime g s := hlt
      have hb_le_Tmax : t0 + τ ≤ Tmax := by
        have : t0 + τ ≤ t0 + E := by linarith [hτ.2]
        exact le_trans this ht0E_le_Tmax
      have hfieldLip : ∀ u ∈ Ico t1 (t0 + τ),
          LipschitzOnWith MN (extendedVec g u) (fourBox C) := by
        intro u hu
        apply hfield_lip_box u
        constructor
        · linarith [ht1_pos, hu.1]
        · linarith [hu.2, hb_le_Tmax]
      have hfcont : ContinuousOn (fun u : ℝ => Y s (u - t0)) (Icc t1 (t0 + τ)) := by
        have hshift : ContinuousOn (fun u : ℝ => u - t0) (Icc t1 (t0 + τ)) :=
          continuousOn_id.sub continuousOn_const
        have hmaps : MapsTo (fun u : ℝ => u - t0) (Icc t1 (t0 + τ)) (Icc 0 E) := by
          intro u hu
          constructor
          · linarith [ht1_pos, hu.1, ht0]
          · linarith [hu.2, hτ.2]
        have h := (hYcont s hs).comp hshift hmaps
        simpa [Function.comp_def] using h
      have hfode : ∀ u ∈ Ico t1 (t0 + τ),
          HasDerivWithinAt (fun v : ℝ => Y s (v - t0))
            (extendedVec g u (Y s (u - t0))) (Ici u) u := by
        intro u hu
        have hu_pos : 0 < u - t0 := by linarith [ht1_pos, hu.1, ht0]
        have hu_lt_E : u - t0 < E := by
          have : u < t0 + τ := hu.2
          have : u - t0 < τ := by linarith
          exact lt_of_lt_of_le this hτ.2
        have huIcc : u - t0 ∈ Icc 0 E :=
          ⟨le_of_lt hu_pos, le_of_lt hu_lt_E⟩
        have hYd : HasDerivAt (Y s)
            (extendedVec g (t0 + (u - t0)) (Y s (u - t0))) (u - t0) :=
          (hYode s hs (u - t0) huIcc).hasDerivAt (Icc_mem_nhds hu_pos hu_lt_E)
        have hshiftu : HasDerivAt (fun v : ℝ => v - t0) 1 u := by
          simpa using (hasDerivAt_id u).sub_const t0
        have hF1 := hYd.hasFDerivAt
        have hF2 : HasFDerivAt (fun v : ℝ => v - t0)
            (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) u := hshiftu.hasFDerivAt
        have hcomp := hF1.comp u hF2
        have hcomp' : HasDerivAt (fun v : ℝ => Y s (v - t0))
            (extendedVec g u (Y s (u - t0))) u := by
          simpa [ContinuousLinearMap.comp_apply, Function.comp_def,
            show t0 + (u - t0) = u by ring] using hcomp.hasDerivAt
        exact hcomp'.hasDerivWithinAt
      have hfmem : ∀ u ∈ Ico t1 (t0 + τ), Y s (u - t0) ∈ fourBox C := by
        intro u hu
        have huIcc : u - t0 ∈ Icc 0 E := by
          constructor
          · linarith [ht1_pos, hu.1, ht0]
          · have : u < t0 + τ := hu.2
            have : u - t0 < τ := by linarith
            exact le_of_lt (lt_of_lt_of_le this hτ.2)
        exact hYmem s hs (u - t0) huIcc
      have hgcont : ContinuousOn (fun u : ℝ => realState g s u) (Icc t1 (t0 + τ)) := by
        have h := continuousOn_realState_of_lt_exit hsIoo hg hb_lt_exit
        exact h.mono (fun u hu => ⟨by linarith [ht1_pos, hu.1], hu.2⟩)
      have hgode : ∀ u ∈ Ico t1 (t0 + τ),
          HasDerivWithinAt (fun v : ℝ => realState g s v)
            (extendedVec g u (realState g s u)) (Ici u) u := by
        intro u hu
        have hu_pos : 0 < u := by linarith [ht1_pos, hu.1]
        have hu_exit : u < exitTime g s := lt_of_lt_of_le hu.2 (le_of_lt hb_lt_exit)
        exact (realState_hasDerivAt_of_lt_exit hsIoo hg hu_pos hu_exit).hasDerivWithinAt
      have hgmem : ∀ u ∈ Ico t1 (t0 + τ), realState g s u ∈ fourBox C := by
        intro u hu
        have huIcc : u ∈ Icc 0 Tmax := by
          constructor
          · linarith [ht1_pos, hu.1]
          · linarith [hu.2, hb_le_Tmax]
        have hu_exit : u < exitTime g s := lt_of_lt_of_le hu.2 (le_of_lt hb_lt_exit)
        exact hreal_mem s (hmem_ab s hs) u huIcc hu_exit
      have hinit_eq : Y s (t1 - t0) = realState g s t1 := by
        have hτ1_eq : t1 - t0 = τ1 := by dsimp [t1]; ring
        rw [hτ1_eq]
        exact hY_eq_left s hs τ1 le_rfl
      have huniq := ODE_solution_unique_of_mem_Icc_right
        (v := fun u z => extendedVec g u z)
        (s := fun _ : ℝ => fourBox C)
        (K := MN)
        (a := t1) (b := t0 + τ)
        (f := fun u : ℝ => Y s (u - t0))
        (g := fun u : ℝ => realState g s u)
        hfieldLip hfcont hfode hfmem hgcont hgode hgmem hinit_eq
      have hb_mem : t0 + τ ∈ Icc t1 (t0 + τ) := by
        constructor
        · linarith [hgtτ, hτ1_pos, ht0]
        · exact le_rfl
      have hval := huniq hb_mem
      simpa [sub_add_cancel] using hval
  have hcmp_eq_exit : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), ∀ τ ∈ Icc 0 E,
      t0 + τ = exitTime g s →
        Y s τ =
          ((exitState g s (exitTime g s)).1,
            (exitState g s (exitTime g s)).2, exitEta g s, exitB g s) := by
    intro s hs τ hτ heq
    have hsIoo := hmem_1R s hs
    have ht1lt : t1 < exitTime g s := hmem_exit s hs
    have hτpos : 0 < τ := by
      have : τ1 < τ := by linarith [ht1lt, heq]
      exact lt_of_lt_of_le hτ1_pos (le_of_lt this)
    have hYc : ContinuousWithinAt (Y s) (Icc 0 E) τ :=
      (hYcont s hs).continuousWithinAt hτ
    have hmem : Icc (0 : ℝ) E ∈ 𝓝[<] τ := by
      rw [Metric.mem_nhdsWithin_iff]
      refine ⟨τ / 2, by linarith, ?_⟩
      intro u hu
      have hball : u ∈ Metric.ball τ (τ / 2) := hu.1
      rw [Metric.mem_ball, Real.dist_eq] at hball
      have hdist : |u - τ| < τ / 2 := hball
      have hu_lt : u < τ := hu.2
      have hleft := (abs_lt.mp hdist).1
      exact ⟨by linarith, by linarith [hτ.2]⟩
    have hYtend : Tendsto (Y s) (𝓝[<] τ) (𝓝 (Y s τ)) :=
      hYc.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
    have hmap : Tendsto (fun u : ℝ => t0 + u) (𝓝[<] τ)
        (𝓝[Icc 0 (exitTime g s)] (exitTime g s)) := by
      rw [tendsto_nhdsWithin_iff, ← heq]
      constructor
      · exact tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds hτpos)] with u hu hupos
        have hu_lt : u < τ := hu
        have hu_pos : 0 < u := hupos
        constructor
        · linarith [ht0.le, hu_pos.le]
        · linarith [hu_lt]
    have hGcont : ContinuousWithinAt (exitFullState g s)
        (Icc 0 (exitTime g s)) (exitTime g s) :=
      (exitFullState_continuousOn hsIoo hg).continuousWithinAt
        ⟨exitTime_nonneg_of_mem
          ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩ hg, le_rfl⟩
    have hGtend : Tendsto (fun u : ℝ => exitFullState g s (t0 + u))
        (𝓝[<] τ) (𝓝 (exitFullState g s (exitTime g s))) := by
      simpa [Function.comp_def] using hGcont.tendsto.comp hmap
    have hEqY : (fun u : ℝ => Y s u) =ᶠ[𝓝[<] τ]
        (fun u : ℝ => exitFullState g s (t0 + u)) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds hτpos)] with u hu hupos
      have hu_lt : u < τ := hu
      have hu_exit : t0 + u < exitTime g s := by linarith [hu_lt, heq]
      have huIcc : u ∈ Icc 0 E :=
        ⟨le_of_lt hupos, le_of_lt (lt_of_lt_of_le hu_lt hτ.2)⟩
      rw [hcmp_lt s hs u huIcc hu_exit]
      exact (exitFullState_eq_realState_of_ne (ne_of_lt hu_exit)).symm
    have hGtend' : Tendsto (Y s) (𝓝[<] τ)
        (𝓝 (exitFullState g s (exitTime g s))) :=
      hGtend.congr' hEqY.symm
    have hYval : Y s τ = exitFullState g s (exitTime g s) :=
      tendsto_nhds_unique hYtend hGtend'
    have hL : exitFullState g s (exitTime g s) =
        ((exitState g s (exitTime g s)).1,
          (exitState g s (exitTime g s)).2, exitEta g s, exitB g s) := by
      rw [exitFullState_at_exit]
      have hglob := globalState_eq_exitState
        ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩ hg (exitTime g s)
        ⟨exitTime_nonneg_of_mem
          ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩ hg, le_rfl⟩
      rw [hglob]
    exact hYval.trans hL
  have hcmp_le_fst : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), ∀ τ ∈ Icc 0 E,
      t0 + τ ≤ exitTime g s →
        (Y s τ).1 = (realState g s (t0 + τ)).1 ∧
        (Y s τ).2.1 = (realState g s (t0 + τ)).2.1 := by
    intro s hs τ hτ hle
    by_cases hlt : t0 + τ < exitTime g s
    · have hY := hcmp_lt s hs τ hτ hlt
      rw [hY]
      exact ⟨rfl, rfl⟩
    · have heq : t0 + τ = exitTime g s := le_antisymm hle (le_of_not_gt hlt)
      have hY := hcmp_eq_exit s hs τ hτ heq
      have hsIoo := hmem_1R s hs
      have hglob := globalState_eq_exitState
        ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩ hg (exitTime g s)
        ⟨exitTime_nonneg_of_mem
          ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩ hg, le_rfl⟩
      have hreal_exit : realState g s (exitTime g s) =
          ((exitState g s (exitTime g s)).1,
            (exitState g s (exitTime g s)).2,
            paramEta g s (exitTime g s), paramB g s (exitTime g s)) := by
        simp [realState, hglob]
      rw [heq, hY, hreal_exit]
      exact ⟨rfl, rfl⟩
  refine ⟨E, hE_gt_exit, δs, hδspos, C, hCnonneg, Y, hY0, hYcont, hYode, hYmem,
    hcmp_lt, hcmp_eq_exit, hcmp_le_fst⟩

end TransonicReaction
