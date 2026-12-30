import TransonicVerification.Theorems.DepthOneActual

set_option maxHeartbeats 1600000

noncomputable section

namespace TransonicReaction

open Real Set Filter MeasureTheory
open scoped BigOperators Interval Topology

/-- The Riccati ratio varies by at most five times the elapsed time. -/
theorem SensitivityData.beta_sub_initial_abs_le
    {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hT : 0 < T) :
    |B T / η T - B 0 / η 0| ≤ 5 * T := by
  let β : ℝ → ℝ := fun t => B t / η t
  let v : ℝ → ℝ := fun t => uSmall (J t) (Hfun g t) *
    varL (r t) (J t) (Hfun g t) (β t)
  have hcont : ContinuousOn β (Icc 0 T) :=
    h.hB_cont.div h.heta_cont (fun t ht => (h.eta_pos ht).ne')
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt β (v t) t := by
    intro t ht
    exact h.beta_hasDerivAt ht
      (h.eta_pos ⟨le_of_lt ht.1, le_of_lt ht.2⟩).ne'
  have hv : ∀ t ∈ Ioo 0 T, |v t| < 5 := by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hβlo := h.beta_lower ht'
    have hβhi := h.beta_upper ht'
    have hβsq : (β t) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
      dsimp [β]
      nlinarith
    have ha := h.a1_pos ht'
    have ha' := h.a1_lt ht'
    have hlinear : varA1 (r t) (J t) (Hfun g t) * β t <
        (573 / 1000 : ℝ) * (5 / 7) := by
      calc
        _ ≤ varA1 (r t) (J t) (Hfun g t) * (5 / 7) :=
          mul_le_mul_of_nonneg_left hβhi ha.le
        _ < _ := mul_lt_mul_of_pos_right ha' (by norm_num)
    have hd := h.d_lower ht'
    have hdpos := h.d_pos ht'
    have hquad : (β t) ^ 2 / dDisc (J t) (Hfun g t) ≤
        (4 / 5 : ℝ) ^ 2 / (869 / 1000) := by
      rw [div_le_div_iff₀ hdpos (by norm_num : (0 : ℝ) < 869 / 1000)]
      nlinarith
    have hW : 0 ≤ 2 * varW (J t) (Hfun g t) / (r t) ^ 2 := by
      have hw := h.W_gt ht'
      positivity
    have hLhi : varL (r t) (J t) (Hfun g t) (β t) < 2 := by
      unfold varL
      linarith
    have hLlo := h.varL_gt_neg_24_over_5 ht' (β t)
    have hu := h.u_pos ht'
    have huhi := h.u_lt ht'
    apply abs_lt.mpr
    dsimp [v]
    rcases le_total 0 (varL (r t) (J t) (Hfun g t) (β t)) with hnonneg | hnonpos
    · have hp := mul_nonneg hu.le hnonneg
      have hp' := mul_lt_mul_of_pos_left hLhi hu
      constructor <;> nlinarith
    · have hp := mul_nonpos_of_nonneg_of_nonpos hu.le hnonpos
      have hp' := mul_lt_mul_of_pos_left hLlo hu
      constructor <;> nlinarith
  let up : ℝ → ℝ := fun t => β t + 5 * t
  let down : ℝ → ℝ := fun t => β t - 5 * t
  have hup : StrictMonoOn up (Icc 0 T) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
      (hcont.add (continuousOn_const.mul continuousOn_id))
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hderiv t ht).add ((hasDerivAt_id t).const_mul 5)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := abs_lt.mp (hv t ht)
      linarith
  have hdown : StrictAntiOn down (Icc 0 T) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 T)
      (hcont.sub (continuousOn_const.mul continuousOn_id))
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hderiv t ht).sub ((hasDerivAt_id t).const_mul 5)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := abs_lt.mp (hv t ht)
      linarith
  have h1 := hup ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
  have h2 := hdown ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
  change |β T - β 0| ≤ 5 * T
  apply abs_le.mpr
  dsimp [up, down] at h1 h2
  constructor <;> linarith

theorem exitBeta_sub_jUpDeriv_abs_le {g : ℝ → ℝ} (hg : HeatBudget g)
    {s : ℝ} (hs : s ∈ Ioo (1 : ℝ) R) :
    |exitBeta g s - deriv jUp s| ≤ 5 * exitTime g s := by
  have h := (sensitivityData_at_exit hs hg).beta_sub_initial_abs_le
    (exitTime_pos_of_mem_Ioo hs hg)
  simpa [exitBeta, exitParamEta_at_exit, exitParamB_at_exit,
    exitParamEta_zero hs hg, exitParamB_zero hs hg] using h

/-- The interior exit sensitivity approaches the upstream one-sided derivative. -/
theorem exitBeta_tendsto_R {g : ℝ → ℝ} (hg : HeatBudget g) :
    Tendsto (exitBeta g) (𝓝[Ioo (1 : ℝ) R] R) (𝓝 (jUpDerivFormula R)) := by
  have hR : R ∈ Icc (1 : ℝ) R := ⟨one_lt_R.le, le_rfl⟩
  have hfilter : 𝓝[Ioo (1 : ℝ) R] R ≤ 𝓝[Icc (1 : ℝ) R] R :=
    nhdsWithin_mono R Ioo_subset_Icc_self
  have htime : Tendsto (exitTime g) (𝓝[Ioo (1 : ℝ) R] R) (𝓝 0) := by
    rw [← exitTime_at_R hg]
    exact (exitTime_continuousOn hg R hR).tendsto.mono_left hfilter
  have hU : ContinuousWithinAt Uup (Ioo (1 : ℝ) R) R :=
    (Uup_continuousOn R hR).mono Ioo_subset_Icc_self
  have hden : gamma * R * Uup R ≠ 0 := by
    rw [Uup_at_R]
    have hs : Real.sqrt 5 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero (by norm_num [gamma]) (by norm_num [R])) hs
  have hformula : ContinuousWithinAt jUpDerivFormula (Ioo (1 : ℝ) R) R := by
    unfold jUpDerivFormula
    exact (continuousWithinAt_const.mul
      ((continuousWithinAt_const.sub (hU.pow 2)).div_const 5)).div
        ((continuousWithinAt_const.mul continuousWithinAt_id).mul hU) hden
  have hj : Tendsto (fun s => deriv jUp s) (𝓝[Ioo (1 : ℝ) R] R)
      (𝓝 (jUpDerivFormula R)) := by
    have heq : jUpDerivFormula =ᶠ[𝓝[Ioo (1 : ℝ) R] R]
        (fun s => deriv jUp s) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (jUp_hasDerivAt_formula hs).deriv.symm
    exact hformula.tendsto.congr' heq
  have habs : Tendsto (fun s => |exitBeta g s - deriv jUp s|)
      (𝓝[Ioo (1 : ℝ) R] R) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact exitBeta_sub_jUpDeriv_abs_le hg hs
    · simpa using (tendsto_const_nhds.mul htime : Tendsto
        (fun s => (5 : ℝ) * exitTime g s) (𝓝[Ioo (1 : ℝ) R] R) (𝓝 (5 * 0)))
  have hdiff : Tendsto (fun s => exitBeta g s - deriv jUp s)
      (𝓝[Ioo (1 : ℝ) R] R) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  simpa using hdiff.add hj

lemma jUpDerivFormula_at_R :
    jUpDerivFormula R = 32 * Real.sqrt 5 / 175 := by
  unfold jUpDerivFormula
  rw [Uup_at_R]
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt 5 ≠ 0 := by positivity
  unfold gamma R
  field_simp
  nlinarith

lemma outletU_at_R {g : ℝ → ℝ} (hg : HeatBudget g) :
    outletU g R = 3 * Real.sqrt 5 / 10 := by
  change uSmall (outletJ g R) (outletH g R) = _
  rw [outletJ_at_R hg, outletH_at_R hg]
  unfold uSmall
  rw [dDisc_jUp_R, jUp_at_R]
  unfold A
  ring

/-- The physical interior threshold has the paper's initial value as a left limit. -/
theorem exitGamma_tendsto_R {g : ℝ → ℝ} (hg : HeatBudget g) :
    Tendsto (exitGamma g) (𝓝[Ioo (1 : ℝ) R] R) (𝓝 Gamma0) := by
  have hR : R ∈ Icc (1 : ℝ) R := ⟨one_lt_R.le, le_rfl⟩
  have hfilter : 𝓝[Ioo (1 : ℝ) R] R ≤ 𝓝[Icc (1 : ℝ) R] R :=
    nhdsWithin_mono R Ioo_subset_Icc_self
  have hJ := ((outletJ_continuousOn hg R hR).tendsto.mono_left hfilter)
  have hH := ((outletH_continuousOn hg R hR).tendsto.mono_left hfilter)
  have hU := ((outletU_continuousOn hg R hR).tendsto.mono_left hfilter)
  have hβ := exitBeta_tendsto_R hg
  have hlimit := (hH.add ((hU.pow 2).div_const 2)).mul
    (((hJ.sub hU).const_mul 2 |>.div_const R).sub hβ)
  have hvalue :
      (outletH g R + (outletU g R) ^ 2 / 2) *
        (2 * (outletJ g R - outletU g R) / R - jUpDerivFormula R) = Gamma0 := by
    rw [outletH_at_R hg, outletJ_at_R hg, outletU_at_R hg,
      jUp_at_R, jUpDerivFormula_at_R]
    have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs3 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
      calc
        _ = Real.sqrt 5 * (Real.sqrt 5) ^ 2 := by ring
        _ = 5 * Real.sqrt 5 := by rw [hs]; ring
    unfold Gamma0 R
    nlinarith [hs3]
  change Tendsto (fun s =>
    (outletH g s + (outletU g s) ^ 2 / 2) *
      (2 * (outletJ g s - outletU g s) / R - exitBeta g s))
    (𝓝[Ioo (1 : ℝ) R] R) (𝓝 Gamma0)
  rw [← hvalue]
  exact hlimit

/-- The interior inverse shock map approaches the physical exit from inside. -/
theorem shockFromTime_tendsto_zero {g : ℝ → ℝ} (hg : HeatBudget g) :
    Tendsto (shockFromTime g) (𝓝[Ioo 0 (exitTime g 1)] 0)
      (𝓝[Ioo (1 : ℝ) R] R) := by
  have hT : 0 < exitTime g 1 := by
    have h := exitTime_one_ge_of_heatBudget hg
    norm_num at h ⊢
    linarith
  have hshock : Tendsto (shockFromTime g) (𝓝[Ioo 0 (exitTime g 1)] 0) (𝓝 R) := by
    have h := ((shockFromTime_continuousOn hg) 0 ⟨le_rfl, hT.le⟩).tendsto.mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    simpa [shockFromTime_zero hg] using h
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hshock, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact shockFromTime_mem_Ioo hg ht

/-- The same initial threshold limit in the physical time parametrization. -/
theorem physicalGamma_tendsto_zero {g : ℝ → ℝ} (hg : HeatBudget g) :
    Tendsto (physicalGamma g) (𝓝[Ioo 0 (exitTime g 1)] 0) (𝓝 Gamma0) :=
  (exitGamma_tendsto_R hg).comp (shockFromTime_tendsto_zero hg)

end TransonicReaction
