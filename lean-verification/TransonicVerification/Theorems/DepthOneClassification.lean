import TransonicVerification.Theorems.DepthOneEndpoint

set_option maxHeartbeats 1600000

noncomputable section

namespace TransonicReaction

open Real Set Filter MeasureTheory
open scoped BigOperators Interval Topology

/-- The outlet velocity derivative without assuming that heat and threshold coincide. -/
theorem ExitGammaData.hasDerivAt_outletU_shock_general
    {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) :
    HasDerivAt (fun t => outletU g (shockFromTime g t))
      (-(uSmall (J T) (Hfun g T) / dDisc (J T) (Hfun g T)) *
          (uSmall (J T) (Hfun g T) * lambdaVal (exitF g s0) (exitBeta g s0)) +
        (b / dDisc (J T) (Hfun g T)) * g T) T := by
  have hS := hD.hsecond.toSensitivityData
  have hTmem := hD.T_mem_Ioo
  have hH := Hfun_hasDerivAt hS.hg hD.T_pos
  have hJ := hD.hasDerivAt_outletJ_shock
  have hJeT : outletJ g (shockFromTime g T) = J T := by
    rw [hD.shockFromTime_T]
    exact hD.hJeq
  have hdpos : 0 < dDisc (J T) (Hfun g T) :=
    hS.d_pos ⟨hD.T_pos.le, le_rfl⟩
  have hrad : 0 < (outletJ g (shockFromTime g T)) ^ 2 -
      4 * A * b * Hfun g T := by
    rw [hJeT]
    exact Real.sqrt_pos.mp hdpos
  have hu := hasDerivAt_uSmall_comp_exit hJ hH hrad
  have heq : (fun t => uSmall (outletJ g (shockFromTime g t)) (Hfun g t))
      =ᶠ[𝓝 T] fun t => outletU g (shockFromTime g t) := by
    filter_upwards [Ioo_mem_nhds hTmem.1 hTmem.2] with t ht
    have htime := exitTime_shockFromTime hS.hg ⟨ht.1.le, ht.2.le⟩
    change uSmall (outletJ g (shockFromTime g t)) (Hfun g t) =
      uSmall (outletJ g (shockFromTime g t)) (Hfun g (exitTime g (shockFromTime g t)))
    rw [htime]
  have hu' := hu.congr_of_eventuallyEq heq.symm
  simpa only [hJeT] using hu'

/-- Away from an intersection, the threshold derivative has one correction term. -/
theorem ExitGammaData.hasDerivAt_exitGamma_comp_general
    {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) :
    HasDerivAt (fun t => exitGamma g (shockFromTime g t))
      (gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
          (exitF g s0) (exitBeta g s0)
          (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T) +
        (g T - exitGamma g s0) *
          ((1 + uSmall (J T) (Hfun g T) * b / dDisc (J T) (Hfun g T)) *
              lambdaVal (exitF g s0) (exitBeta g s0) -
            psiVal (Hfun g T) (uSmall (J T) (Hfun g T)) *
              (2 / R) * (b / dDisc (J T) (Hfun g T)))) T := by
  let u := uSmall (J T) (Hfun g T)
  let H := Hfun g T
  let δ := dDisc (J T) H
  let F := exitF g s0
  let β := exitBeta g s0
  let L := varL (r T) (J T) H (B T / η T)
  let Λ := lambdaVal F β
  let Ψ := psiVal H u
  let Δ := g T - Ψ * Λ
  have hS := hD.hsecond.toSensitivityData
  have hdpos : 0 < δ := hS.d_pos ⟨hD.T_pos.le, le_rfl⟩
  have hrad : 0 < (J T) ^ 2 - 4 * A * b * H := Real.sqrt_pos.mp hdpos
  have hu_pos : 0 < u := hD.u_pos
  have hquad : A * u ^ 2 - J T * u + b * H = 0 :=
    smallRoot_satisfies_quadratic (J T) H hrad.le
  have hrel : J T = A * u + b * H / u := by
    field_simp [hu_pos.ne']
    nlinarith [hquad]
  have hddef : δ = J T - 2 * A * u :=
    (d_eq_J_sub_two_mul_A_u (J T) H).symm
  have hkey : u * (δ + u) = b * Ψ := by
    simpa [Ψ, psiVal] using
      u_mul_d_add_u_of_J u H (J T) δ hu_pos.ne' hrel hddef
  have hGamma : exitGamma g s0 = Ψ * Λ := by
    simpa [H, u, F, β, Ψ, Λ, gammaVal, hD.outletU_eq] using hD.exitGamma_eq
  have hUdot :
      -(u / δ) * (u * Λ) + (b / δ) * g T = u * Λ + (b / δ) * Δ := by
    calc
      _ = (-(u / δ) * (u * Λ) + (b / δ) * (Ψ * Λ)) + (b / δ) * Δ := by
        dsimp [Δ]
        ring
      _ = _ := by rw [outletU_rate_eq hdpos.ne' hkey]
  have hU : HasDerivAt (fun t => outletU g (shockFromTime g t))
      (u * Λ + (b / δ) * Δ) T := by
    have h := hD.hasDerivAt_outletU_shock_general
    change HasDerivAt _ (-(u / δ) * (u * Λ) + (b / δ) * g T) T at h
    exact h.congr_deriv hUdot
  have hJ : HasDerivAt (fun t => outletJ g (shockFromTime g t)) (u * Λ) T :=
    hD.hasDerivAt_outletJ_shock
  have hF : HasDerivAt (fun t => exitF g (shockFromTime g t))
      ((2 / R) * (-(b / δ) * Δ)) T := by
    have h := ((hJ.sub hU).const_mul 2).div_const R
    change HasDerivAt (fun t => 2 * (outletJ g (shockFromTime g t) -
      outletU g (shockFromTime g t)) / R) _ T at h
    have h' : HasDerivAt (fun t => exitF g (shockFromTime g t))
        (2 * (u * Λ - (u * Λ + b / δ * Δ)) / R) T := by
      simpa only [exitF, outletW] using h
    exact h'.congr_deriv (by ring)
  have hβ : HasDerivAt (fun t => exitBeta g (shockFromTime g t))
      (u * (L - E T)) T := hD.hasDerivAt_exitBeta_shock
  have hH := Hfun_hasDerivAt hS.hg hD.T_pos
  have h := hasDerivAt_gammaVal hH hU hF hβ
  have hUT : outletU g (shockFromTime g T) = u := by
    rw [hD.shockFromTime_T]
    exact hD.outletU_eq
  have hFT : exitF g (shockFromTime g T) = F := by rw [hD.shockFromTime_T]
  have hβT : exitBeta g (shockFromTime g T) = β := by rw [hD.shockFromTime_T]
  have hcorrected : HasDerivAt (exitGammaProfile g)
      (gammaRate H u F β L (E T) + Δ * ((1 + u * b / δ) * Λ -
        Ψ * (2 / R) * (b / δ))) T := by
    change HasDerivAt (exitGammaProfile g) _ T at h
    apply h.congr_deriv
    rw [hUT, hFT, hβT]
    dsimp [Δ, Ψ, Λ, gammaRate, psiVal, lambdaVal]
    ring
  have heq : exitGammaProfile g =ᶠ[𝓝 T]
      fun t => exitGamma g (shockFromTime g t) := by
    have hTmem := hD.T_mem_Ioo
    filter_upwards [Ioo_mem_nhds hTmem.1 hTmem.2] with t ht
    exact exitGammaProfile_eq_exitGamma hS.hg ⟨ht.1.le, ht.2.le⟩
  have hout := hcorrected.congr_of_eventuallyEq heq.symm
  simpa [H, u, F, β, L, Ψ, Λ, Δ, δ, hGamma] using hout

/-- A uniform positive margin in the short-time threshold derivative estimate. -/
lemma shortTime_gammaRate_gt_ten {H u F β L E : ℝ}
    (hHlo : (9 / 2 : ℝ) ≤ H) (hHhi : H ≤ 49 / 10)
    (hulo : (62 / 100 : ℝ) < u) (huhi : u < 77 / 100)
    (hΛlo : (9 / 4 : ℝ) < lambdaVal F β)
    (hLhi : L < 0) (hE : |E| < 3) :
    (10 : ℝ) < gammaRate H u F β L E := by
  set Ψ := psiVal H u
  set Λ := lambdaVal F β
  have hu : 0 < u := by linarith
  have hΨlo : (9 / 2 : ℝ) < Ψ := by
    dsimp [Ψ, psiVal]
    nlinarith [sq_pos_of_pos hu]
  have hΨhi : Ψ < 26 / 5 := by
    dsimp [Ψ, psiVal]
    nlinarith
  have hΨpos : 0 < Ψ := by linarith
  have hΛpos : 0 < Λ := by linarith
  have hΛsq : (9 / 4 : ℝ) ^ 2 ≤ Λ ^ 2 := by nlinarith
  have hΨu_pos : 0 < Ψ * u := mul_pos hΨpos hu
  have hΨu_hi : Ψ * u < (26 / 5 : ℝ) * (77 / 100) := by
    nlinarith
  have hterm1 : (9 / 2 : ℝ) * (9 / 4) ^ 2 ≤ (Ψ + u ^ 2) * Λ ^ 2 := by
    have hpa : (9 / 2 : ℝ) ≤ Ψ + u ^ 2 := by nlinarith [sq_nonneg u]
    nlinarith
  have hEL : (-3 : ℝ) < E - L := by
    have := abs_lt.mp hE
    linarith
  have h1 : Ψ * u * (-3) < Ψ * u * (E - L) :=
    mul_lt_mul_of_pos_left hEL hΨu_pos
  have h2 : -((26 / 5 : ℝ) * (77 / 100) * 3) < Ψ * u * (-3) := by
    nlinarith
  have hnum : (10 : ℝ) <
      (9 / 2) * (9 / 4) ^ 2 - (26 / 5) * (77 / 100) * 3 := by norm_num
  change (10 : ℝ) < (Ψ + u ^ 2) * Λ ^ 2 - Ψ * u * (L - E)
  nlinarith

/-- Coefficient of the off-intersection correction in the threshold derivative. -/
def exitGammaCorrection (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 + outletU g s * b / dDisc (outletJ g s) (outletH g s)) *
      (exitF g s - exitBeta g s) -
    (outletH g s + (outletU g s) ^ 2 / 2) * (2 / R) *
      (b / dDisc (outletJ g s) (outletH g s))

/-- The correction coefficient has a finite interior limit at the exit. -/
theorem exitGammaCorrection_tendsto_R {g : ℝ → ℝ} (hg : HeatBudget g) :
    ∃ c : ℝ, Tendsto (exitGammaCorrection g) (𝓝[Ioo (1 : ℝ) R] R) (𝓝 c) := by
  have hR : R ∈ Icc (1 : ℝ) R := ⟨one_lt_R.le, le_rfl⟩
  have hfilter : 𝓝[Ioo (1 : ℝ) R] R ≤ 𝓝[Icc (1 : ℝ) R] R :=
    nhdsWithin_mono R Ioo_subset_Icc_self
  have hJ := ((outletJ_continuousOn hg R hR).tendsto.mono_left hfilter)
  have hH := ((outletH_continuousOn hg R hR).tendsto.mono_left hfilter)
  have hU := ((outletU_continuousOn hg R hR).tendsto.mono_left hfilter)
  have hβ := exitBeta_tendsto_R hg
  have hd : Tendsto (fun s => dDisc (outletJ g s) (outletH g s))
      (𝓝[Ioo (1 : ℝ) R] R) (𝓝 (dDisc (outletJ g R) (outletH g R))) := by
    simpa [dDisc] using
      ((hJ.pow 2).sub (hH.const_mul (4 * A * b))).sqrt
  have hdne : dDisc (outletJ g R) (outletH g R) ≠ 0 := by
    have h := (outlet_bounds hR hg).2.2.1
    linarith
  have hΛ := (((hJ.sub hU).const_mul 2).div_const R).sub hβ
  have hΨ := hH.add ((hU.pow 2).div_const 2)
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[Ioo (1 : ℝ) R] R) (𝓝 1) :=
    tendsto_const_nhds
  have hb : Tendsto (fun _ : ℝ => b) (𝓝[Ioo (1 : ℝ) R] R) (𝓝 b) :=
    tendsto_const_nhds
  have hfirst := (hone.add ((hU.mul_const b).div hd hdne)).mul hΛ
  have hsecond := (hΨ.mul_const (2 / R)).mul (hb.div hd hdne)
  refine ⟨(1 + outletU g R * b / dDisc (outletJ g R) (outletH g R)) *
      (2 * (outletJ g R - outletU g R) / R - jUpDerivFormula R) -
        (outletH g R + outletU g R ^ 2 / 2) * (2 / R) *
          (b / dDisc (outletJ g R) (outletH g R)), ?_⟩
  change Tendsto (fun s =>
    (1 + outletU g s * b / dDisc (outletJ g s) (outletH g s)) *
      (2 * (outletJ g s - outletU g s) / R - exitBeta g s) -
    (outletH g s + (outletU g s) ^ 2 / 2) * (2 / R) *
      (b / dDisc (outletJ g s) (outletH g s))) _ _
  exact hfirst.sub hsecond

theorem physicalGammaCorrection_tendsto_at_zero {g : ℝ → ℝ} (hg : HeatBudget g) :
    ∃ c : ℝ, Tendsto (fun t => exitGammaCorrection g (shockFromTime g t))
      (𝓝[Ioo 0 (exitTime g 1)] 0) (𝓝 c) := by
  obtain ⟨c, hc⟩ := exitGammaCorrection_tendsto_R hg
  exact ⟨c, hc.comp (shockFromTime_tendsto_zero hg)⟩

/-- At an initial equality, the off-intersection correction vanishes at time zero. -/
theorem physicalGamma_correction_tendsto_zero {g : ℝ → ℝ} (hg : HeatBudget g)
    (h0 : g 0 = Gamma0) :
    Tendsto (fun t => (g t - physicalGamma g t) *
      exitGammaCorrection g (shockFromTime g t))
      (𝓝[Ioo 0 (exitTime g 1)] 0) (𝓝 0) := by
  have hg0 : Tendsto g (𝓝[Ioo 0 (exitTime g 1)] 0) (𝓝 (g 0)) :=
    (hg.1 0 (by simp)).tendsto.mono_left
      (nhdsWithin_mono 0 (fun _ ht => ht.1.le))
  have hdiff : Tendsto (fun t => g t - physicalGamma g t)
      (𝓝[Ioo 0 (exitTime g 1)] 0) (𝓝 0) := by
    simpa [h0] using hg0.sub (physicalGamma_tendsto_zero hg)
  obtain ⟨c, hc⟩ := physicalGammaCorrection_tendsto_at_zero hg
  simpa using hdiff.mul hc

theorem physicalGamma_deriv_pos_of_small_correction {g : ℝ → ℝ}
    (hg : HeatBudget g) {t : ℝ} (ht : t ∈ Ioo 0 (exitTime g 1))
    (hshort : t ≤ 1 / 50)
    (herr : |(g t - physicalGamma g t) *
      exitGammaCorrection g (shockFromTime g t)| < 1) :
    HasDerivAt (physicalGamma g) (deriv (physicalGamma g) t) t ∧
      0 < deriv (physicalGamma g) t := by
  let s := shockFromTime g t
  let T := exitTime g s
  have hs : s ∈ Ioo (1 : ℝ) R := shockFromTime_mem_Ioo hg ht
  have hT : T = t := exitTime_shockFromTime hg ⟨ht.1.le, ht.2.le⟩
  have hshort' : T ≤ 1 / 50 := by rwa [hT]
  have hD : ExitGammaData g s T (exitR g s) (exitJ g s)
      (exitParamEta g s) (exitParamB g s) (secondVariationE g s) :=
    actual_exitGammaData hs hg
  have hS := hD.hsecond.toSensitivityData
  have hH := Hfun_bounds hg hS.hT
  have hu := hS.shortTime_u_bounds hshort' hD.hrT
  have hΛ := hS.Lambda_short_bounds hshort' hD.hrT
  have hL := hS.shortTime_varL_bounds hshort' hD.hrT
  have hE : |secondVariationE g s T| < 3 :=
    shortTime_secondVariationE_abs_lt_three hg hs hshort'
  let rate := gammaRate (Hfun g T) (uSmall (exitJ g s T) (Hfun g T))
    (exitF g s) (exitBeta g s)
    (varL (exitR g s T) (exitJ g s T) (Hfun g T)
      (exitParamB g s T / exitParamEta g s T)) (secondVariationE g s T)
  have hrate : (10 : ℝ) < rate := by
    dsimp [rate]
    rw [hD.exitF_eq, hD.exitBeta_eq]
    exact shortTime_gammaRate_gt_ten hH.1 hH.2 hu.1 hu.2
      (by simpa [lambdaVal] using hΛ.1) hL.2 hE
  have hcorr :
      (1 + uSmall (exitJ g s T) (Hfun g T) * b /
          dDisc (exitJ g s T) (Hfun g T)) *
          lambdaVal (exitF g s) (exitBeta g s) -
        psiVal (Hfun g T) (uSmall (exitJ g s T) (Hfun g T)) *
          (2 / R) * (b / dDisc (exitJ g s T) (Hfun g T)) =
        exitGammaCorrection g s := by
    unfold exitGammaCorrection
    rw [hD.outletU_eq, hD.hJeq, hD.outletH_eq]
    rfl
  have hder := hD.hasDerivAt_exitGamma_comp_general
  change HasDerivAt (physicalGamma g) (rate + (g T - exitGamma g s) * _) T at hder
  rw [hcorr, hT] at hder
  have hpos : 0 < rate + (g t - physicalGamma g t) *
      exitGammaCorrection g (shockFromTime g t) := by
    have hb := abs_lt.mp herr
    linarith
  have hder' : HasDerivAt (physicalGamma g)
      (rate + (g t - physicalGamma g t) *
        exitGammaCorrection g (shockFromTime g t)) t := hder
  rw [hder'.deriv]
  exact ⟨hder', hpos⟩

/-- In the equality case the threshold immediately increases above its initial limit. -/
theorem physicalGamma_gt_initial_near_zero {g : ℝ → ℝ} (hg : HeatBudget g)
    (h0 : g 0 = Gamma0) :
    ∃ ε > 0, ε ≤ exitTime g 1 ∧
      ∀ t ∈ Ioo 0 ε, Gamma0 < physicalGamma g t := by
  have hT : 0 < exitTime g 1 := by
    have h := exitTime_one_ge_of_heatBudget hg
    norm_num at h ⊢
    linarith
  have herror : ∀ᶠ t in 𝓝[Ioo 0 (exitTime g 1)] 0,
      |(g t - physicalGamma g t) * exitGammaCorrection g (shockFromTime g t)| < 1 := by
    have h := (physicalGamma_correction_tendsto_zero hg h0).abs.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    simpa using h
  rw [nhdsWithin_Ioo_eq_nhdsGT hT] at herror
  obtain ⟨δ, hδ, hδbound⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp herror
  let ε := min δ (min (exitTime g 1) (1 / 50))
  have hε : 0 < ε := lt_min hδ (lt_min hT (by norm_num))
  have hεT : ε ≤ exitTime g 1 :=
    (min_le_right δ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεshort : ε ≤ (1 / 50 : ℝ) :=
    (min_le_right δ _).trans (min_le_right _ _)
  have hder : ∀ t ∈ Ioo 0 ε,
      HasDerivAt (physicalGamma g) (deriv (physicalGamma g) t) t ∧
        0 < deriv (physicalGamma g) t := by
    intro t ht
    exact physicalGamma_deriv_pos_of_small_correction hg
      ⟨ht.1, lt_of_lt_of_le ht.2 hεT⟩
      (le_trans ht.2.le hεshort) (hδbound ⟨ht.1, lt_of_lt_of_le ht.2 hεδ⟩)
  have hcont : ContinuousOn (physicalGamma g) (Ioo 0 ε) :=
    (physicalGamma_continuousOn hg).mono
      (fun _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 hεT⟩)
  have hmono : StrictMonoOn (physicalGamma g) (Ioo 0 ε) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 ε) hcont
    · intro t ht
      rw [interior_Ioo] at ht
      exact (hder t ht).1.hasDerivWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      exact (hder t ht).2
  have hlim : Tendsto (physicalGamma g) (𝓝[>] (0 : ℝ)) (𝓝 Gamma0) := by
    simpa [nhdsWithin_Ioo_eq_nhdsGT hT] using physicalGamma_tendsto_zero hg
  refine ⟨ε, hε, hεT, ?_⟩
  intro t ht
  have hv : t / 2 ∈ Ioo 0 ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hΓv : Gamma0 ≤ physicalGamma g (t / 2) := by
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hv.1] with x hx
    exact (hmono ⟨hx.1, lt_trans hx.2 hv.2⟩ hv hx.2).le
  exact lt_of_le_of_lt hΓv (hmono hv ht (by linarith [ht.1]))

/-- The unique interior crossing changes from heat-dominated to threshold-dominated. -/
theorem unique_crossing_signs_on_Ioo {g Γ : ℝ → ℝ} {a b z : ℝ}
    (hg : Continuous g) (hanti : Antitone g) (hΓ : ContinuousOn Γ (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, g x = Γ x →
      HasDerivAt Γ (deriv Γ x) x ∧ 0 < deriv Γ x)
    (hz : z ∈ Ioo a b) (hroot : g z = Γ z) :
    (∀ x ∈ Ioo a z, Γ x < g x) ∧ (∀ x ∈ Ioo z b, g x < Γ x) := by
  have hcont : ContinuousOn (fun x => g x - Γ x) (Ioo a b) :=
    hg.continuousOn.sub hΓ
  obtain ⟨δl, hδl, hleft⟩ :=
    exists_left_lt_of_hasDerivAt_pos (hderiv z hz hroot).1 (hderiv z hz hroot).2
  obtain ⟨δr, hδr, hright⟩ :=
    exists_right_lt_of_hasDerivAt_pos (hderiv z hz hroot).1 (hderiv z hz hroot).2
  constructor
  · intro x hx
    by_contra hn
    have hxle : g x - Γ x ≤ 0 := by linarith [le_of_not_gt hn]
    let y := (max x (z - δl) + z) / 2
    have hmax : max x (z - δl) < z := max_lt hx.2 (by linarith)
    have hxy : x < y := by
      have h := le_max_left x (z - δl)
      dsimp [y]
      linarith
    have hyz : y < z := by dsimp [y]; linarith
    have hywin : y ∈ Ioo (z - δl) z := by
      have h := le_max_right x (z - δl)
      exact ⟨by dsimp [y]; linarith, hyz⟩
    have hypos : 0 < g y - Γ y := by
      have hh := hleft y hywin
      have ha := hanti hyz.le
      linarith
    have hsub : Icc x y ⊆ Ioo a b := by
      intro t ht
      exact ⟨lt_of_lt_of_le hx.1 ht.1,
        lt_trans (lt_of_le_of_lt ht.2 hyz) hz.2⟩
    obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc hxy.le (hcont.mono hsub)
      ⟨hxle, hypos.le⟩
    have hcroot : g c = Γ c := by linarith
    have hceq := unique_crossing_on_Ioo hg hanti hΓ hderiv (hsub hc) hz hcroot hroot
    linarith [hc.2, hyz]
  · intro x hx
    by_contra hn
    have hxge : 0 ≤ g x - Γ x := by linarith [le_of_not_gt hn]
    let y := (z + min x (z + δr)) / 2
    have hmin : z < min x (z + δr) := lt_min hx.1 (by linarith)
    have hzy : z < y := by dsimp [y]; linarith
    have hyx : y < x := by
      have h := min_le_left x (z + δr)
      dsimp [y]
      linarith
    have hywin : y ∈ Ioo z (z + δr) := by
      have h := min_le_right x (z + δr)
      exact ⟨hzy, by dsimp [y]; linarith⟩
    have hyneg : g y - Γ y < 0 := by
      have hh := hright y hywin
      have ha := hanti hzy.le
      linarith
    have hsub : Icc y x ⊆ Ioo a b := by
      intro t ht
      exact ⟨lt_trans hz.1 (lt_of_lt_of_le hzy ht.1),
        lt_of_le_of_lt ht.2 hx.2⟩
    obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc hyx.le (hcont.mono hsub)
      ⟨hyneg.le, hxge⟩
    have hcroot : g c = Γ c := by linarith
    have hceq := unique_crossing_on_Ioo hg hanti hΓ hderiv (hsub hc) hz hcroot hroot
    linarith [hc.1, hzy]

theorem depthOne_physical_root_signs {N : ℕ} (D : DepthOneMixture N)
    {z : ℝ} (hz : z ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (hroot : depthOneHeat D z = physicalGamma (depthOneHeat D) z) :
    (∀ x ∈ Ioo 0 z, physicalGamma (depthOneHeat D) x < depthOneHeat D x) ∧
      (∀ x ∈ Ioo z (exitTime (depthOneHeat D) 1),
        depthOneHeat D x < physicalGamma (depthOneHeat D) x) :=
  unique_crossing_signs_on_Ioo (depthOneHeat_continuous D) (depthOneHeat_antitone D)
    (physicalGamma_continuousOn (depthOneHeat_heatBudget D))
    (fun _ hx hroot => ⟨(depthOne_physical_root_deriv D hx hroot).1,
      (depthOne_physical_root_deriv D hx hroot).2.1⟩) hz hroot

/-- Including equality at the inlet threshold, heat remains below the interior threshold. -/
theorem depthOne_heat_lt_physicalGamma_of_initial_le {N : ℕ} (D : DepthOneMixture N)
    (h0 : depthOneHeat D 0 ≤ Gamma0) {t : ℝ}
    (ht : t ∈ Ioo 0 (exitTime (depthOneHeat D) 1)) :
    depthOneHeat D t < physicalGamma (depthOneHeat D) t := by
  let g := depthOneHeat D
  let T := exitTime g 1
  have hg := depthOneHeat_heatBudget D
  have hanti := depthOneHeat_antitone D
  have hT : 0 < T := by
    have h := exitTime_one_ge_of_heatBudget hg
    dsimp [T]
    norm_num at h ⊢
    linarith
  have hnear : ∃ ε > 0, ε ≤ T ∧
      ∀ x ∈ Ioo 0 ε, g x < physicalGamma g x := by
    rcases lt_or_eq_of_le h0 with hlt | heq
    · let c := (g 0 + Gamma0) / 2
      have hgc : g 0 < c := by dsimp [c]; linarith
      have hcΓ : c < Gamma0 := by dsimp [c]; linarith
      have hev : ∀ᶠ x in 𝓝[Ioo 0 T] 0, c < physicalGamma g x :=
        (physicalGamma_tendsto_zero hg).eventually (Ioi_mem_nhds hcΓ)
      rw [nhdsWithin_Ioo_eq_nhdsGT hT] at hev
      obtain ⟨δ, hδ, hδbound⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
      let ε := min δ T
      have hε : 0 < ε := lt_min hδ hT
      refine ⟨ε, hε, min_le_right _ _, ?_⟩
      intro x hx
      have hΓ := hδbound ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
      have hle : g x ≤ g 0 := hanti hx.1.le
      linarith
    · obtain ⟨ε, hε, hεT, hΓ⟩ := physicalGamma_gt_initial_near_zero hg heq
      refine ⟨ε, hε, hεT, ?_⟩
      intro x hx
      have hle : g x ≤ g 0 := hanti hx.1.le
      linarith [hΓ x hx]
  obtain ⟨ε, hε, hεT, hnear⟩ := hnear
  have hnoroot : ∀ z ∈ Ioo 0 T, g z ≠ physicalGamma g z := by
    intro z hz hroot
    have hsigns := depthOne_physical_root_signs D hz hroot
    let x := min ε z / 2
    have hmin : 0 < min ε z := lt_min hε hz.1
    have hx0 : 0 < x := by dsimp [x]; linarith
    have hxε : x < ε := by
      have h := min_le_left ε z
      dsimp [x]
      linarith
    have hxz : x < z := by
      have h := min_le_right ε z
      dsimp [x]
      linarith
    exact (lt_asymm (hnear x ⟨hx0, hxε⟩)) (hsigns.1 x ⟨hx0, hxz⟩)
  let x := min ε t / 2
  have hmin : 0 < min ε t := lt_min hε ht.1
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hxε : x < ε := by
    have h := min_le_left ε t
    dsimp [x]
    linarith
  have hxt : x < t := by
    have h := min_le_right ε t
    dsimp [x]
    linarith
  have hxval : g x - physicalGamma g x < 0 := by linarith [hnear x ⟨hx0, hxε⟩]
  by_contra hn
  have htval : 0 ≤ g t - physicalGamma g t := by linarith [le_of_not_gt hn]
  have hsub : Icc x t ⊆ Ioo 0 T := by
    intro y hy
    exact ⟨lt_of_lt_of_le hx0 hy.1, lt_of_le_of_lt hy.2 ht.2⟩
  have hcont : ContinuousOn (fun y => g y - physicalGamma g y) (Icc x t) :=
    ((depthOneHeat_continuous D).continuousOn.sub (physicalGamma_continuousOn hg)).mono hsub
  obtain ⟨z, hz, hzval⟩ := intermediate_value_Icc hxt.le hcont ⟨hxval.le, htval⟩
  exact hnoroot z (hsub hz) (by linarith [hzval])

/-- A strict initial excess produces the unique short-time critical point. -/
theorem depthOne_physical_exists_root_of_initial_gt {N : ℕ} (D : DepthOneMixture N)
    (h0 : Gamma0 < depthOneHeat D 0) :
    ∃ z ∈ Ioo 0 (1 / 50 : ℝ),
      depthOneHeat D z = physicalGamma (depthOneHeat D) z ∧
        ∀ x ∈ Ioo 0 (exitTime (depthOneHeat D) 1),
          depthOneHeat D x = physicalGamma (depthOneHeat D) x → x = z := by
  let g := depthOneHeat D
  let T := exitTime g 1
  have hg := depthOneHeat_heatBudget D
  have hT : (1 / 50 : ℝ) < T := by
    have h := exitTime_one_ge_of_heatBudget hg
    dsimp [T]
    norm_num at h ⊢
    linarith
  have hlim : Tendsto (fun x => g x - physicalGamma g x)
      (𝓝[Ioo 0 T] 0) (𝓝 (g 0 - Gamma0)) :=
    ((depthOneHeat_continuous D).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
      (physicalGamma_tendsto_zero hg)
  have hev : ∀ᶠ x in 𝓝[Ioo 0 T] 0, 0 < g x - physicalGamma g x :=
    hlim.eventually (Ioi_mem_nhds (sub_pos.mpr h0))
  rw [nhdsWithin_Ioo_eq_nhdsGT (lt_trans (by norm_num) hT)] at hev
  obtain ⟨δ, hδ, hδbound⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  let x := min δ (1 / 50) / 2
  have hmin : 0 < min δ (1 / 50 : ℝ) := lt_min hδ (by norm_num)
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hxδ : x < δ := by
    have h := min_le_left δ (1 / 50 : ℝ)
    dsimp [x]
    linarith
  have hxshort : x < (1 / 50 : ℝ) := by
    have h := min_le_right δ (1 / 50 : ℝ)
    dsimp [x]
    linarith
  have hxpos : 0 < g x - physicalGamma g x := hδbound ⟨hx0, hxδ⟩
  have hshortneg : g (1 / 50) - physicalGamma g (1 / 50) < 0 := by
    have h := depthOne_heat_lt_physicalGamma_of_ge_short D
      ⟨by norm_num, hT⟩ (le_refl (1 / 50 : ℝ))
    linarith
  have hsub : Icc x (1 / 50 : ℝ) ⊆ Ioo 0 T := by
    intro y hy
    exact ⟨lt_of_lt_of_le hx0 hy.1, lt_of_le_of_lt hy.2 hT⟩
  have hcont : ContinuousOn (fun y => g y - physicalGamma g y) (Icc x (1 / 50)) :=
    ((depthOneHeat_continuous D).continuousOn.sub (physicalGamma_continuousOn hg)).mono hsub
  obtain ⟨z, hz, hzval⟩ := intermediate_value_Icc' hxshort.le hcont
    ⟨hshortneg.le, hxpos.le⟩
  have hz0 : 0 < z := lt_of_lt_of_le hx0 hz.1
  have hzshort : z < (1 / 50 : ℝ) := by
    by_contra hn
    have heq : z = 1 / 50 := le_antisymm hz.2 (le_of_not_gt hn)
    rw [heq] at hzval
    linarith
  have hzroot : g z = physicalGamma g z := by linarith
  refine ⟨z, ⟨hz0, hzshort⟩, hzroot, ?_⟩
  intro y hy hyroot
  exact depthOne_physical_root_unique D hy ⟨hz0, lt_trans hzshort hT⟩ hyroot hzroot

theorem depthOne_pressure_strictMono_of_initial_le {N : ℕ} (D : DepthOneMixture N)
    (h0 : depthOneHeat D 0 ≤ Gamma0) :
    StrictMonoOn (pressureProfile (depthOneHeat D))
      (Icc 0 (exitTime (depthOneHeat D) 1)) := by
  have hg := depthOneHeat_heatBudget D
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (pressureProfile_continuousOn hg)
  intro t ht
  rw [interior_Icc] at ht
  rw [(pressureProfile_hasDerivAt_physical hg ht).deriv]
  exact mul_pos (physicalPressureCoeff_pos hg ⟨ht.1.le, ht.2.le⟩)
    (sub_pos.mpr (depthOne_heat_lt_physicalGamma_of_initial_le D h0 ht))

theorem depthOne_pressure_branches {N : ℕ} (D : DepthOneMixture N)
    {z : ℝ} (hz : z ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (hroot : depthOneHeat D z = physicalGamma (depthOneHeat D) z) :
    StrictAntiOn (pressureProfile (depthOneHeat D)) (Icc 0 z) ∧
      StrictMonoOn (pressureProfile (depthOneHeat D))
        (Icc z (exitTime (depthOneHeat D) 1)) := by
  have hg := depthOneHeat_heatBudget D
  have hsigns := depthOne_physical_root_signs D hz hroot
  have hcontL : ContinuousOn (pressureProfile (depthOneHeat D)) (Icc 0 z) :=
    (pressureProfile_continuousOn hg).mono
      (fun _ hx => ⟨hx.1, le_trans hx.2 hz.2.le⟩)
  have hcontR : ContinuousOn (pressureProfile (depthOneHeat D))
      (Icc z (exitTime (depthOneHeat D) 1)) :=
    (pressureProfile_continuousOn hg).mono
      (fun _ hx => ⟨le_trans hz.1.le hx.1, hx.2⟩)
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcontL
    intro t ht
    rw [interior_Icc] at ht
    have htT : t ∈ Ioo 0 (exitTime (depthOneHeat D) 1) :=
      ⟨ht.1, lt_trans ht.2 hz.2⟩
    rw [(pressureProfile_hasDerivAt_physical hg htT).deriv]
    exact mul_neg_of_pos_of_neg (physicalPressureCoeff_pos hg ⟨htT.1.le, htT.2.le⟩)
      (sub_neg.mpr (hsigns.1 t ht))
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcontR
    intro t ht
    rw [interior_Icc] at ht
    have htT : t ∈ Ioo 0 (exitTime (depthOneHeat D) 1) :=
      ⟨lt_trans hz.1 ht.1, ht.2⟩
    rw [(pressureProfile_hasDerivAt_physical hg htT).deriv]
    exact mul_pos (physicalPressureCoeff_pos hg ⟨htT.1.le, htT.2.le⟩)
      (sub_pos.mpr (hsigns.2 t ht))

/-- Exact shock count when the inlet heat rate is at or below the threshold. -/
theorem depthOne_shockCount_of_initial_le {N : ℕ} (D : DepthOneMixture N)
    (h0 : depthOneHeat D 0 ≤ Gamma0) (p : ℝ) :
    (depthOneShockLevelSet D p).ncard =
      (if P_f < p ∧ p < outletPressure (depthOneHeat D) 1 then 1 else 0) := by
  have hg := depthOneHeat_heatBudget D
  have hT : 0 < exitTime (depthOneHeat D) 1 := by
    have h := exitTime_one_ge_of_heatBudget hg
    linarith
  have hb := finite_ncard_roots_strictMonoOn_Ioo
    (f := pressureProfile (depthOneHeat D)) (a := 0)
    (b := exitTime (depthOneHeat D) 1) (p := p) hT
    (pressureProfile_continuousOn hg) (depthOne_pressure_strictMono_of_initial_le D h0)
  rw [depthOne_shockLevelSet_ncard]
  simpa only [depthOnePhysicalLevelSet, pressureProfile_zero hg, pressureProfile_tstar hg]
    using hb.2

/-- Exact branch-count formula at a critical point of the real pressure curve. -/
theorem depthOne_shockCount_of_root {N : ℕ} (D : DepthOneMixture N)
    {z : ℝ} (hz : z ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (hroot : depthOneHeat D z = physicalGamma (depthOneHeat D) z) (p : ℝ) :
    (depthOneShockLevelSet D p).ncard =
      (if pressureProfile (depthOneHeat D) z < p ∧ p < P_f then 1 else 0) +
        (if pressureProfile (depthOneHeat D) z < p ∧
          p < outletPressure (depthOneHeat D) 1 then 1 else 0) +
        (if pressureProfile (depthOneHeat D) z = p then 1 else 0) := by
  have hg := depthOneHeat_heatBudget D
  have hbranches := depthOne_pressure_branches D hz hroot
  have hcontL := (pressureProfile_continuousOn hg).mono
    (show Icc 0 z ⊆ Icc 0 (exitTime (depthOneHeat D) 1) from
      fun _ hx => ⟨hx.1, le_trans hx.2 hz.2.le⟩)
  have hcontR := (pressureProfile_continuousOn hg).mono
    (show Icc z (exitTime (depthOneHeat D) 1) ⊆
        Icc 0 (exitTime (depthOneHeat D) 1) from
      fun _ hx => ⟨le_trans hz.1.le hx.1, hx.2⟩)
  have hL := finite_ncard_roots_strictAntiOn_Ioo
    (f := pressureProfile (depthOneHeat D)) (a := 0) (b := z) (p := p)
    hz.1 hcontL hbranches.1
  have hR := finite_ncard_roots_strictMonoOn_Ioo
    (f := pressureProfile (depthOneHeat D)) (a := z)
    (b := exitTime (depthOneHeat D) 1) (p := p) hz.2 hcontR hbranches.2
  have hs := ncard_roots_Ioo_split_point (pressureProfile (depthOneHeat D))
    0 z (exitTime (depthOneHeat D) 1) p hz.1 hz.2 hL.1 hR.1
  rw [depthOne_shockLevelSet_ncard]
  change Set.ncard {t : ℝ | t ∈ Ioo 0 (exitTime (depthOneHeat D) 1) ∧
    pressureProfile (depthOneHeat D) t = p} = _
  rw [hs.2, hL.2, hR.2, pressureProfile_zero hg, pressureProfile_tstar hg]
  omega

/-- The strict-excess case has a unique minimum and the complete 0/1/2 classification. -/
theorem depthOne_shockCount_classification_of_initial_gt {N : ℕ} (D : DepthOneMixture N)
    (h0 : Gamma0 < depthOneHeat D 0) :
    ∃ z ∈ Ioo 0 (1 / 50 : ℝ),
      depthOneHeat D z = physicalGamma (depthOneHeat D) z ∧
      (∀ x ∈ Ioo 0 (exitTime (depthOneHeat D) 1),
        depthOneHeat D x = physicalGamma (depthOneHeat D) x → x = z) ∧
      ∀ p : ℝ, (depthOneShockLevelSet D p).ncard =
        (if p < pressureProfile (depthOneHeat D) z then 0
         else if p = pressureProfile (depthOneHeat D) z then 1
         else if p < P_f then 2
         else if p < outletPressure (depthOneHeat D) 1 then 1
         else 0) := by
  obtain ⟨z, hz, hroot, hunique⟩ := depthOne_physical_exists_root_of_initial_gt D h0
  have hg := depthOneHeat_heatBudget D
  have hT : (1 / 50 : ℝ) < exitTime (depthOneHeat D) 1 := by
    have h := exitTime_one_ge_of_heatBudget hg
    linarith
  have hzT : z ∈ Ioo 0 (exitTime (depthOneHeat D) 1) :=
    ⟨hz.1, lt_trans hz.2 hT⟩
  have hbranches := depthOne_pressure_branches D hzT hroot
  have hminPf : pressureProfile (depthOneHeat D) z < P_f := by
    have h := hbranches.1 ⟨le_rfl, hz.1.le⟩ ⟨hz.1.le, le_rfl⟩ hz.1
    simpa only [pressureProfile_zero hg] using h
  have hminIn : pressureProfile (depthOneHeat D) z < outletPressure (depthOneHeat D) 1 := by
    have h := hbranches.2 ⟨le_rfl, hzT.2.le⟩ ⟨hzT.2.le, le_rfl⟩ hzT.2
    simpa only [pressureProfile_tstar hg] using h
  have hPfIn : P_f < outletPressure (depthOneHeat D) 1 := by
    have hPf := P_f_lt
    have hIn := outletPressure_one_gt_of_heatBudget hg
    linarith
  refine ⟨z, hz, hroot, hunique, ?_⟩
  intro p
  rw [depthOne_shockCount_of_root D hzT hroot p]
  by_cases h1 : p < pressureProfile (depthOneHeat D) z
  · have hlt : ¬ pressureProfile (depthOneHeat D) z < p := not_lt.mpr h1.le
    have hne : pressureProfile (depthOneHeat D) z ≠ p := ne_of_gt h1
    simp [h1, hlt, hne]
  · have hle : pressureProfile (depthOneHeat D) z ≤ p := le_of_not_gt h1
    by_cases h2 : p = pressureProfile (depthOneHeat D) z
    · rw [h2]
      simp
    · have hlt : pressureProfile (depthOneHeat D) z < p :=
        lt_of_le_of_ne hle (Ne.symm h2)
      have hne : pressureProfile (depthOneHeat D) z ≠ p := Ne.symm h2
      by_cases h3 : p < P_f
      · have h4 : p < outletPressure (depthOneHeat D) 1 := lt_trans h3 hPfIn
        simp [h1, h2, h3, h4, hlt, hne]
      · by_cases h4 : p < outletPressure (depthOneHeat D) 1
        · simp [h1, h2, h3, h4, hlt, hne]
        · simp [h1, h2, h3, h4, hlt, hne]

/-- Complete count for an inlet-depth-one finite network below the initial threshold. -/
theorem inletDepthOne_network_shockCount_of_initial_le {N : ℕ}
    (net : LinearNetwork N) (hdepth : IsInletDepthOneNetwork net)
    (hbudget : networkTotalHeat net ≤ 2 / 5) (h0 : networkG net 0 ≤ Gamma0) (p : ℝ) :
    Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p} =
      (if P_f < p ∧ p < outletPressure (networkG net) 1 then 1 else 0) := by
  let D := inletDepthOneMixtureOfNetwork net hdepth hbudget
  have h0' : depthOneHeat D 0 ≤ Gamma0 := by
    simpa only [D, inletDepthOneMixtureOfNetwork_heat] using h0
  have h := depthOne_shockCount_of_initial_le D h0' p
  simpa only [D, depthOneShockLevelSet, inletDepthOneMixtureOfNetwork_heat] using h

/-- Complete count for an inlet-depth-one finite network above the initial threshold. -/
theorem inletDepthOne_network_shockCount_of_initial_gt {N : ℕ}
    (net : LinearNetwork N) (hdepth : IsInletDepthOneNetwork net)
    (hbudget : networkTotalHeat net ≤ 2 / 5) (h0 : Gamma0 < networkG net 0) :
    ∃ z ∈ Ioo 0 (1 / 50 : ℝ),
      networkG net z = physicalGamma (networkG net) z ∧
      (∀ x ∈ Ioo 0 (exitTime (networkG net) 1),
        networkG net x = physicalGamma (networkG net) x → x = z) ∧
      ∀ p : ℝ,
        Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p} =
          (if p < pressureProfile (networkG net) z then 0
           else if p = pressureProfile (networkG net) z then 1
           else if p < P_f then 2
           else if p < outletPressure (networkG net) 1 then 1
           else 0) := by
  let D := inletDepthOneMixtureOfNetwork net hdepth hbudget
  have h0' : Gamma0 < depthOneHeat D 0 := by
    simpa only [D, inletDepthOneMixtureOfNetwork_heat] using h0
  have h := depthOne_shockCount_classification_of_initial_gt D h0'
  simpa only [D, depthOneShockLevelSet, inletDepthOneMixtureOfNetwork_heat] using h

end TransonicReaction
