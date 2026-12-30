import TransonicVerification.Theorems.GammaContinuity
import TransonicVerification.Analysis.DepthOneHeat
import TransonicVerification.Model.NetworkBudget
import TransonicVerification.Model.SingleStep
import TransonicVerification.Model.DepthOneNetwork

set_option maxHeartbeats 1600000

/-!
# 深度一网络的真实出口压力

这里使用真实出口压力 `pressureProfile`，而不是把截断阈值积分得到的辅助
压力当作真实压力。所有阈值估计只在物理时间开区间内使用，因此不假定
出口阈值在端点的延拓连续。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter MeasureTheory
open scoped BigOperators Interval Topology

/-- 真实出口阈值以停留时间为参数的表达式。 -/
def physicalGamma (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  exitGamma g (shockFromTime g t)

/-- 真实压力导数公式中的正系数。 -/
def physicalPressureCoeff (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  m * b /
    (R ^ 2 * dDisc (outletJ g (shockFromTime g t))
      (outletH g (shockFromTime g t)))

theorem physicalGamma_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (physicalGamma g) (Ioo 0 (exitTime g 1)) := by
  intro t ht
  have hshock : ContinuousAt (shockFromTime g) t :=
    (shockFromTime_continuousOn hg).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hs : shockFromTime g t ∈ Ioo (1 : ℝ) R := shockFromTime_mem_Ioo hg ht
  exact ((exitGamma_continuousAt_of_mem_Ioo hg hs).comp hshock).continuousWithinAt

theorem physicalGamma_gt {g : ℝ → ℝ} (hg : HeatBudget g) {t : ℝ}
    (ht : t ∈ Ioo 0 (exitTime g 1)) :
    (15 / 2 : ℝ) < physicalGamma g t :=
  exitGamma_gt_fifteen_halves hg (shockFromTime_mem_Ioo hg ht)

theorem physicalGamma_short_bounds {g : ℝ → ℝ} (hg : HeatBudget g) {t : ℝ}
    (ht : t ∈ Ioo 0 (exitTime g 1)) (hshort : t ≤ 1 / 50) :
    (10 : ℝ) < physicalGamma g t ∧ physicalGamma g t < 153 / 10 := by
  have hs := shockFromTime_mem_Ioo hg ht
  have htime := exitTime_shockFromTime hg ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  exact exitGamma_short_bounds hg hs (by rw [htime]; exact hshort)

theorem physicalPressureCoeff_pos {g : ℝ → ℝ} (hg : HeatBudget g) {t : ℝ}
    (ht : t ∈ Icc 0 (exitTime g 1)) :
    0 < physicalPressureCoeff g t := by
  have hs := shockFromTime_mem hg ht
  have hdpos : 0 < dDisc (outletJ g (shockFromTime g t))
      (outletH g (shockFromTime g t)) := by
    unfold dDisc
    exact Real.sqrt_pos.mpr
      (radicand_pos_of_mem_Jbox (outletJ_mem_Jbox hs hg) (outletH_mem_Hbox hs hg))
  exact div_pos (by norm_num [m, b]) (mul_pos (by norm_num [R]) hdpos)

theorem physicalOutletPressure_pos {g : ℝ → ℝ} (hg : HeatBudget g) {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) : 0 < outletPressure g s := by
  have hW := (outlet_bounds hs hg).2.2.2.2.2
  unfold outletPressure
  exact mul_pos (by norm_num [m, R]) (by linarith)

theorem pressureProfile_hasDerivAt_physical {g : ℝ → ℝ} (hg : HeatBudget g)
    {t : ℝ} (ht : t ∈ Ioo 0 (exitTime g 1)) :
    HasDerivAt (pressureProfile g)
      (physicalPressureCoeff g t * (physicalGamma g t - g t)) t :=
  pressureProfile_hasDerivAt hg ht

theorem physicalGamma_deriv_at_short_root {g : ℝ → ℝ} (hg : HeatBudget g)
    {t : ℝ} (ht : t ∈ Ioo 0 (exitTime g 1))
    (hshort : t ≤ 1 / 50) (hroot : g t = physicalGamma g t) :
    HasDerivAt (physicalGamma g) (deriv (physicalGamma g) t) t ∧
      0 < deriv (physicalGamma g) t ∧ deriv (physicalGamma g) t < 90 := by
  let s : ℝ := shockFromTime g t
  have hs : s ∈ Ioo (1 : ℝ) R := shockFromTime_mem_Ioo hg ht
  have htime : exitTime g s = t :=
    exitTime_shockFromTime hg ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hD : ExitGammaData g s (exitTime g s)
      (exitR g s) (exitJ g s) (exitParamEta g s) (exitParamB g s)
      (secondVariationE g s) := actual_exitGammaData hs hg
  have hroot' : g (exitTime g s) = exitGamma g s := by
    rw [htime]
    exact hroot
  have hE : |secondVariationE g s (exitTime g s)| < 3 :=
    shortTime_secondVariationE_abs_lt_three hg hs (by rw [htime]; exact hshort)
  have hb := ExitGammaData.shortTime_exitGamma_bounds hD
    (by rw [htime]; exact hshort) hE hroot'
  rw [htime] at hb
  have hd : HasDerivAt (physicalGamma g) _ t := hb.1
  rw [hd.deriv]
  exact ⟨hd, hb.2.1, hb.2.2⟩

/-- 短时区间之后，指数混合严格低于真实阈值。 -/
theorem depthOne_heat_lt_physicalGamma_of_ge_short {N : ℕ} (D : DepthOneMixture N)
    {t : ℝ} (ht : t ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (hge : (1 / 50 : ℝ) ≤ t) :
    depthOneHeat D t < physicalGamma (depthOneHeat D) t := by
  have hg := depthOneHeat_bound D ht.1
  have hden : (2 / 5 : ℝ) / (Real.exp 1 * t) ≤
      (2 / 5 : ℝ) / (Real.exp 1 * (1 / 50)) := by
    refine div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (Real.exp_pos 1) (by norm_num)) ?_
    exact mul_le_mul_of_nonneg_left hge (Real.exp_pos 1).le
  have h20 : (2 / 5 : ℝ) / (Real.exp 1 * (1 / 50)) = 20 / Real.exp 1 := by
    field_simp
    norm_num
  have hlt : (20 : ℝ) / Real.exp 1 < 15 / 2 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have hΓ := physicalGamma_gt (depthOneHeat_heatBudget D) ht
  linarith

/-- 指数混合与真实阈值的任何内点交点都处于短时区间。 -/
theorem depthOne_physical_root_lt_short {N : ℕ} (D : DepthOneMixture N)
    {t : ℝ} (ht : t ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (hroot : depthOneHeat D t = physicalGamma (depthOneHeat D) t) :
    t < 1 / 50 := by
  by_contra hnot
  exact (depthOne_heat_lt_physicalGamma_of_ge_short D ht (le_of_not_gt hnot)).ne hroot

theorem depthOne_physical_root_deriv {N : ℕ} (D : DepthOneMixture N)
    {t : ℝ} (ht : t ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (hroot : depthOneHeat D t = physicalGamma (depthOneHeat D) t) :
    HasDerivAt (physicalGamma (depthOneHeat D))
      (deriv (physicalGamma (depthOneHeat D)) t) t ∧
      0 < deriv (physicalGamma (depthOneHeat D)) t ∧
      deriv (physicalGamma (depthOneHeat D)) t < 90 :=
  physicalGamma_deriv_at_short_root (depthOneHeat_heatBudget D) ht
    (le_of_lt (depthOne_physical_root_lt_short D ht hroot)) hroot

/-- 区间内的单交点原理；不要求阈值在区间端点连续或有定义。 -/
theorem unique_crossing_on_Ioo {g Γ : ℝ → ℝ} {A B : ℝ}
    (hg : Continuous g) (hanti : Antitone g)
    (hΓ : ContinuousOn Γ (Ioo A B))
    (hderiv : ∀ x ∈ Ioo A B, g x = Γ x →
      HasDerivAt Γ (deriv Γ x) x ∧ 0 < deriv Γ x)
    {s t : ℝ} (hs : s ∈ Ioo A B) (ht : t ∈ Ioo A B)
    (hroots : g s = Γ s) (hroott : g t = Γ t) : s = t := by
  have key : ∀ {s t : ℝ}, s ∈ Ioo A B → t ∈ Ioo A B →
      g s = Γ s → g t = Γ t → s < t → False := by
    intro s t hs ht hroots hroott hst
    obtain ⟨δs, hδs, hleft⟩ :=
      exists_left_lt_of_hasDerivAt_pos (hderiv s hs hroots).1 (hderiv s hs hroots).2
    obtain ⟨δt, hδt, hright⟩ :=
      exists_right_lt_of_hasDerivAt_pos (hderiv t ht hroott).1 (hderiv t ht hroott).2
    let a : ℝ := s - min δs (s - A) / 2
    let b : ℝ := t + min δt (B - t) / 2
    have hda : 0 < min δs (s - A) := lt_min hδs (by linarith [hs.1])
    have hdb : 0 < min δt (B - t) := lt_min hδt (by linarith [ht.2])
    have has : a < s := by dsimp [a]; linarith
    have htb : t < b := by dsimp [b]; linarith
    have hAa : A < a := by
      have h := min_le_right δs (s - A)
      dsimp [a]
      linarith
    have hbB : b < B := by
      have h := min_le_right δt (B - t)
      dsimp [b]
      linarith
    have hab : a < b := lt_trans (lt_trans has hst) htb
    have hlefta : a ∈ Ioo (s - δs) s := by
      have h := min_le_left δs (s - A)
      constructor
      · dsimp [a]; linarith
      · exact has
    have hrightb : b ∈ Ioo t (t + δt) := by
      have h := min_le_left δt (B - t)
      constructor
      · exact htb
      · dsimp [b]; linarith
    have hga : Γ a < g a := by
      have hΓa := hleft a hlefta
      have hga' := hanti has.le
      linarith
    have hgb : g b < Γ b := by
      have hΓb := hright b hrightb
      have hgb' := hanti htb.le
      linarith
    let clamp : ℝ → ℝ := fun x => max a (min x b)
    have hclamp_mem (x : ℝ) : clamp x ∈ Ioo A B := by
      have hlow : a ≤ clamp x := le_max_left _ _
      have hhigh : clamp x ≤ b := max_le hab.le (min_le_right _ _)
      exact ⟨lt_of_lt_of_le hAa hlow, lt_of_le_of_lt hhigh hbB⟩
    have hclamp_id {x : ℝ} (hx : x ∈ Icc a b) : clamp x = x := by
      dsimp [clamp]
      rw [min_eq_left hx.2, max_eq_right hx.1]
    have hclamp_left {x : ℝ} (hx : x ≤ a) : clamp x = a := by
      dsimp [clamp]
      rw [min_eq_left (le_trans hx hab.le), max_eq_left hx]
    have hclamp_right {x : ℝ} (hx : b ≤ x) : clamp x = b := by
      dsimp [clamp]
      rw [min_eq_right hx, max_eq_right hab.le]
    have hclamp_cont : Continuous clamp := by
      dsimp [clamp]
      fun_prop
    let Γext : ℝ → ℝ := fun x => Γ (clamp x)
    have hΓext : Continuous Γext := by
      have hmap : MapsTo clamp univ (Ioo A B) := fun x _ => hclamp_mem x
      exact continuousOn_univ.mp (hΓ.comp hclamp_cont.continuousOn hmap)
    have hΓext_deriv : ∀ x, g x = Γext x →
        HasDerivAt Γext (deriv Γext x) x ∧ 0 < deriv Γext x := by
      intro x hxroot
      have hax : a < x := by
        by_contra hn
        have hxle : x ≤ a := le_of_not_gt hn
        have hle := hanti hxle
        have hEq : Γext x = Γ a := by simp [Γext, hclamp_left hxle]
        linarith
      have hxb : x < b := by
        by_contra hn
        have hle : b ≤ x := le_of_not_gt hn
        have hgx := hanti hle
        have hEq : Γext x = Γ b := by simp [Γext, hclamp_right hle]
        linarith
      have hxmem : x ∈ Ioo A B :=
        ⟨lt_trans hAa hax, lt_trans hxb hbB⟩
      have hEq : Γext =ᶠ[𝓝 x] Γ := by
        filter_upwards [Ioo_mem_nhds hax hxb] with y hy
        simp only [Γext, hclamp_id ⟨hy.1.le, hy.2.le⟩]
      have hxroot' : g x = Γ x := by
        simpa [Γext, hclamp_id ⟨hax.le, hxb.le⟩] using hxroot
      have hdx := hderiv x hxmem hxroot'
      have hdext : HasDerivAt Γext (deriv Γ x) x :=
        hdx.1.congr_of_eventuallyEq hEq
      rw [hdext.deriv]
      exact ⟨hdext, hdx.2⟩
    have hsroot : g s = Γext s := by
      simpa [Γext, hclamp_id ⟨has.le, le_of_lt (lt_trans hst htb)⟩] using hroots
    have htroot : g t = Γext t := by
      simpa [Γext, hclamp_id ⟨le_of_lt (lt_trans has hst), htb.le⟩] using hroott
    have heq := unique_crossing_of_antitone hg hΓext hanti hΓext_deriv hsroot htroot
    linarith
  rcases lt_trichotomy s t with hst | heq | hts
  · exact (key hs ht hroots hroott hst).elim
  · exact heq
  · exact (key ht hs hroott hroots hts).elim

/-- 任意有限深度一指数混合的真实内点阈值至多相交一次。 -/
theorem depthOne_physical_root_unique {N : ℕ} (D : DepthOneMixture N)
    {s t : ℝ} (hs : s ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (ht : t ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (hroots : depthOneHeat D s = physicalGamma (depthOneHeat D) s)
    (hroott : depthOneHeat D t = physicalGamma (depthOneHeat D) t) :
    s = t :=
  unique_crossing_on_Ioo (depthOneHeat_continuous D) (depthOneHeat_antitone D)
    (physicalGamma_continuousOn (depthOneHeat_heatBudget D))
    (fun _ hx hroot => ⟨(depthOne_physical_root_deriv D hx hroot).1,
      (depthOne_physical_root_deriv D hx hroot).2.1⟩)
    hs ht hroots hroott

/-- 三个严格排序的真实内点不可能具有相同出口压力。 -/
theorem depthOne_physical_no_three_ordered {N : ℕ} (D : DepthOneMixture N)
    {a b c p : ℝ}
    (ha : a ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (hb : b ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (hc : c ∈ Ioo 0 (exitTime (depthOneHeat D) 1))
    (hab : a < b) (hbc : b < c)
    (hpa : pressureProfile (depthOneHeat D) a = p)
    (hpb : pressureProfile (depthOneHeat D) b = p)
    (hpc : pressureProfile (depthOneHeat D) c = p) : False := by
  have hg := depthOneHeat_heatBudget D
  have hcontAB : ContinuousOn (pressureProfile (depthOneHeat D)) (Icc a b) :=
    (pressureProfile_continuousOn hg).mono
      (fun x hx => ⟨le_of_lt (lt_of_lt_of_le ha.1 hx.1),
        le_of_lt (lt_of_le_of_lt hx.2 hb.2)⟩)
  have hcontBC : ContinuousOn (pressureProfile (depthOneHeat D)) (Icc b c) :=
    (pressureProfile_continuousOn hg).mono
      (fun x hx => ⟨le_of_lt (lt_of_lt_of_le hb.1 hx.1),
        le_of_lt (lt_of_le_of_lt hx.2 hc.2)⟩)
  obtain ⟨u, hu, hudz⟩ :=
    exists_deriv_eq_zero hab hcontAB (hpa.trans hpb.symm)
  obtain ⟨v, hv, hvdz⟩ :=
    exists_deriv_eq_zero hbc hcontBC (hpb.trans hpc.symm)
  have huI : u ∈ Ioo 0 (exitTime (depthOneHeat D) 1) :=
    ⟨lt_trans ha.1 hu.1, lt_trans hu.2 hb.2⟩
  have hvI : v ∈ Ioo 0 (exitTime (depthOneHeat D) 1) :=
    ⟨lt_trans hb.1 hv.1, lt_trans hv.2 hc.2⟩
  have huroot : depthOneHeat D u = physicalGamma (depthOneHeat D) u := by
    rw [(pressureProfile_hasDerivAt_physical hg huI).deriv] at hudz
    have hpos := physicalPressureCoeff_pos hg ⟨huI.1.le, huI.2.le⟩
    rcases mul_eq_zero.mp hudz with hzero | hzero
    · exact (ne_of_gt hpos hzero).elim
    · linarith
  have hvroot : depthOneHeat D v = physicalGamma (depthOneHeat D) v := by
    rw [(pressureProfile_hasDerivAt_physical hg hvI).deriv] at hvdz
    have hpos := physicalPressureCoeff_pos hg ⟨hvI.1.le, hvI.2.le⟩
    rcases mul_eq_zero.mp hvdz with hzero | hzero
    · exact (ne_of_gt hpos hzero).elim
    · linarith
  have heq := depthOne_physical_root_unique D huI hvI huroot hvroot
  linarith [hu.2, hv.1]

/-- 真实出口压力在物理开区间上的水平集。 -/
def depthOnePhysicalLevelSet {N : ℕ} (D : DepthOneMixture N) (p : ℝ) : Set ℝ :=
  {t | t ∈ Ioo 0 (exitTime (depthOneHeat D) 1) ∧
    pressureProfile (depthOneHeat D) t = p}

theorem depthOne_physical_levelSet_subset_pair {N : ℕ} (D : DepthOneMixture N)
    (p : ℝ) : ∃ a b : ℝ, depthOnePhysicalLevelSet D p ⊆ {a, b} := by
  let S := depthOnePhysicalLevelSet D p
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    by_cases hsecond : ∃ b ∈ S, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hsecond
      refine ⟨a, b, ?_⟩
      intro c hc
      by_cases hca : c = a
      · simp [hca]
      by_cases hcb : c = b
      · simp [hcb]
      have ha' : a ∈ Ioo 0 (exitTime (depthOneHeat D) 1) ∧
          pressureProfile (depthOneHeat D) a = p := ha
      have hb' : b ∈ Ioo 0 (exitTime (depthOneHeat D) 1) ∧
          pressureProfile (depthOneHeat D) b = p := hb
      have hc' : c ∈ Ioo 0 (exitTime (depthOneHeat D) 1) ∧
          pressureProfile (depthOneHeat D) c = p := hc
      rcases lt_or_gt_of_ne hba with hba' | hab'
      · rcases lt_or_gt_of_ne hca with hca' | hac'
        · rcases lt_or_gt_of_ne hcb with hcb' | hbc'
          · exact (depthOne_physical_no_three_ordered D hc'.1 hb'.1 ha'.1
              hcb' hba' hc'.2 hb'.2 ha'.2).elim
          · exact (depthOne_physical_no_three_ordered D hb'.1 hc'.1 ha'.1
              hbc' hca' hb'.2 hc'.2 ha'.2).elim
        · exact (depthOne_physical_no_three_ordered D hb'.1 ha'.1 hc'.1
            hba' hac' hb'.2 ha'.2 hc'.2).elim
      · rcases lt_or_gt_of_ne hcb with hcb' | hbc'
        · rcases lt_or_gt_of_ne hca with hca' | hac'
          · exact (depthOne_physical_no_three_ordered D hc'.1 ha'.1 hb'.1
              hca' hab' hc'.2 ha'.2 hb'.2).elim
          · exact (depthOne_physical_no_three_ordered D ha'.1 hc'.1 hb'.1
              hac' hcb' ha'.2 hc'.2 hb'.2).elim
        · exact (depthOne_physical_no_three_ordered D ha'.1 hb'.1 hc'.1
            hab' hbc' ha'.2 hb'.2 hc'.2).elim
    · refine ⟨a, a, ?_⟩
      intro b hb
      have hba : b = a := by
        by_contra hne
        exact hsecond ⟨b, hb, hne⟩
      simp [hba]
  · refine ⟨0, 0, ?_⟩
    intro x hx
    exact (hS ⟨x, hx⟩).elim

theorem depthOne_physical_levelSet_finite {N : ℕ} (D : DepthOneMixture N)
    (p : ℝ) : (depthOnePhysicalLevelSet D p).Finite := by
  obtain ⟨a, b, hsub⟩ := depthOne_physical_levelSet_subset_pair D p
  exact ((Set.finite_singleton b).insert a).subset hsub

/-- 任意深度一指数混合，真实压力水平集至多含两个内点。 -/
theorem depthOne_physical_solutionCount_le_two {N : ℕ} (D : DepthOneMixture N)
    (p : ℝ) : (depthOnePhysicalLevelSet D p).ncard ≤ 2 := by
  obtain ⟨a, b, hsub⟩ := depthOne_physical_levelSet_subset_pair D p
  have hcard := Set.ncard_le_ncard hsub ((Set.finite_singleton b).insert a)
  have hpair : ({a, b} : Set ℝ).ncard ≤ 2 := by
    calc
      ({a, b} : Set ℝ).ncard ≤ ({b} : Set ℝ).ncard + 1 := Set.ncard_insert_le a {b}
      _ = 2 := by simp
  exact le_trans hcard hpair

/-- 区间两端导数异号时，存在同一水平上的两个不同内点。 -/
theorem exists_two_level_points_of_opposite_derivatives {P : ℝ → ℝ}
    {a b da db : ℝ} (hab : a < b) (hcont : ContinuousOn P (Icc a b))
    (hda : HasDerivAt P da a) (hda_neg : da < 0)
    (hdb : HasDerivAt P db b) (hdb_pos : 0 < db) :
    ∃ p x y : ℝ, x ∈ Ioo a b ∧ y ∈ Ioo a b ∧ x < y ∧ P x = p ∧ P y = p := by
  obtain ⟨δa, hδa, hleft⟩ :=
    exists_right_lt_of_hasDerivAt_pos hda.neg (neg_pos.mpr hda_neg)
  obtain ⟨δb, hδb, hright⟩ :=
    exists_left_lt_of_hasDerivAt_pos hdb hdb_pos
  let xa : ℝ := a + min δa (b - a) / 2
  let xb : ℝ := b - min δb (b - a) / 2
  have hma : 0 < min δa (b - a) := lt_min hδa (by linarith)
  have hmb : 0 < min δb (b - a) := lt_min hδb (by linarith)
  have hxa : xa ∈ Ioo a b := by
    have h := min_le_right δa (b - a)
    constructor <;> dsimp [xa] <;> linarith
  have hxb : xb ∈ Ioo a b := by
    have h := min_le_right δb (b - a)
    constructor <;> dsimp [xb] <;> linarith
  have hxa' : xa ∈ Ioo a (a + δa) := by
    have h := min_le_left δa (b - a)
    constructor
    · exact hxa.1
    · dsimp [xa]; linarith
  have hxb' : xb ∈ Ioo (b - δb) b := by
    have h := min_le_left δb (b - a)
    constructor
    · dsimp [xb]; linarith
    · exact hxb.2
  have hPa : P xa < P a := by
    have h : -P a < -P xa := hleft xa hxa'
    linarith
  have hPb : P xb < P b := hright xb hxb'
  obtain ⟨z, hz, hzmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hcont
  have hza : P z < P a :=
    lt_of_le_of_lt (hzmin ⟨hxa.1.le, hxa.2.le⟩) hPa
  have hzb : P z < P b :=
    lt_of_le_of_lt (hzmin ⟨hxb.1.le, hxb.2.le⟩) hPb
  have haz : a < z := by
    by_contra hn
    have heq : z = a := le_antisymm (le_of_not_gt hn) hz.1
    rw [heq] at hza
    exact (lt_irrefl _ hza)
  have hzb' : z < b := by
    by_contra hn
    have heq : z = b := le_antisymm hz.2 (le_of_not_gt hn)
    rw [heq] at hzb
    exact (lt_irrefl _ hzb)
  let p : ℝ := (P z + min (P a) (P b)) / 2
  have hpm : P z < min (P a) (P b) := lt_min hza hzb
  have hpz : P z < p := by dsimp [p]; linarith
  have hpa : p < P a := by
    have h := min_le_left (P a) (P b)
    dsimp [p]
    linarith
  have hpb : p < P b := by
    have h := min_le_right (P a) (P b)
    dsimp [p]
    linarith
  have hcontaz : ContinuousOn P (Icc a z) :=
    hcont.mono (fun _ hx => ⟨hx.1, le_trans hx.2 hz.2⟩)
  have hcontzb : ContinuousOn P (Icc z b) :=
    hcont.mono (fun _ hx => ⟨le_trans hz.1 hx.1, hx.2⟩)
  obtain ⟨x, hx, hxval⟩ :=
    intermediate_value_Icc' haz.le hcontaz ⟨hpz.le, hpa.le⟩
  obtain ⟨y, hy, hyval⟩ :=
    intermediate_value_Icc hzb'.le hcontzb ⟨hpz.le, hpb.le⟩
  have hax : a < x := by
    by_contra hn
    have heq : x = a := le_antisymm (le_of_not_gt hn) hx.1
    rw [heq] at hxval
    linarith
  have hxz : x < z := by
    by_contra hn
    have heq : x = z := le_antisymm hx.2 (le_of_not_gt hn)
    rw [heq] at hxval
    linarith
  have hzy : z < y := by
    by_contra hn
    have heq : y = z := le_antisymm (le_of_not_gt hn) hy.1
    rw [heq] at hyval
    linarith
  have hyb : y < b := by
    by_contra hn
    have heq : y = b := le_antisymm hy.2 (le_of_not_gt hn)
    rw [heq] at hyval
    linarith
  exact ⟨p, x, y, ⟨hax, lt_trans hxz hzb'⟩,
    ⟨lt_trans haz hzy, hyb⟩, lt_trans hxz hzy, hxval, hyval⟩

/-- 如果初始放热率超过短时阈值上界，则真实压力确实可取两次同一水平。 -/
theorem depthOne_physical_exists_two_of_initial_gt {N : ℕ} (D : DepthOneMixture N)
    (h0 : (153 / 10 : ℝ) < depthOneHeat D 0) :
    ∃ p : ℝ, (depthOnePhysicalLevelSet D p).ncard = 2 := by
  have hg := depthOneHeat_heatBudget D
  have hT : (1 / 50 : ℝ) < exitTime (depthOneHeat D) 1 := by
    have h := exitTime_one_ge_of_heatBudget hg
    norm_num at h ⊢
    linarith
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (153 / 10 : ℝ) < depthOneHeat D t :=
    (depthOneHeat_continuous D).continuousAt.eventually (Ioi_mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδbound⟩ := hev
  let a : ℝ := min δ (1 / 50) / 2
  let b : ℝ := 1 / 50
  have hmin : 0 < min δ (1 / 50 : ℝ) := lt_min hδ (by norm_num)
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by
    have h := min_le_right δ (1 / 50 : ℝ)
    dsimp [a, b]
    linarith
  have haδ : dist a 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha0]
    have h := min_le_left δ (1 / 50 : ℝ)
    dsimp [a]
    linarith
  have hga : (153 / 10 : ℝ) < depthOneHeat D a := hδbound haδ
  have haI : a ∈ Ioo 0 (exitTime (depthOneHeat D) 1) :=
    ⟨ha0, lt_trans hab hT⟩
  have hbI : b ∈ Ioo 0 (exitTime (depthOneHeat D) 1) :=
    ⟨by dsimp [b]; norm_num, hT⟩
  have hΓa : physicalGamma (depthOneHeat D) a < depthOneHeat D a :=
    lt_trans ((physicalGamma_short_bounds hg haI (le_of_lt hab)).2) hga
  have hΓb : depthOneHeat D b < physicalGamma (depthOneHeat D) b :=
    depthOne_heat_lt_physicalGamma_of_ge_short D hbI le_rfl
  let P := pressureProfile (depthOneHeat D)
  let f' : ℝ → ℝ := fun t => physicalPressureCoeff (depthOneHeat D) t *
    (physicalGamma (depthOneHeat D) t - depthOneHeat D t)
  have hda : HasDerivAt P (f' a) a := pressureProfile_hasDerivAt_physical hg haI
  have hdb : HasDerivAt P (f' b) b := pressureProfile_hasDerivAt_physical hg hbI
  have hdaneg : f' a < 0 :=
    mul_neg_of_pos_of_neg (physicalPressureCoeff_pos hg ⟨haI.1.le, haI.2.le⟩)
      (sub_neg.mpr hΓa)
  have hdbpos : 0 < f' b :=
    mul_pos (physicalPressureCoeff_pos hg ⟨hbI.1.le, hbI.2.le⟩)
      (sub_pos.mpr hΓb)
  have hcont : ContinuousOn P (Icc a b) :=
    (pressureProfile_continuousOn hg).mono
      (fun _ hx => ⟨le_trans haI.1.le hx.1, le_trans hx.2 hbI.2.le⟩)
  obtain ⟨p, x, y, hx, hy, hxy, hpx, hpy⟩ :=
    exists_two_level_points_of_opposite_derivatives hab hcont hda hdaneg hdb hdbpos
  have hxS : x ∈ depthOnePhysicalLevelSet D p :=
    ⟨⟨lt_trans ha0 hx.1, lt_trans hx.2 hbI.2⟩, hpx⟩
  have hyS : y ∈ depthOnePhysicalLevelSet D p :=
    ⟨⟨lt_trans ha0 hy.1, lt_trans hy.2 hbI.2⟩, hpy⟩
  have hsub : ({x, y} : Set ℝ) ⊆ depthOnePhysicalLevelSet D p := by
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hxS
    · exact hyS
  have hlo := Set.ncard_le_ncard hsub (depthOne_physical_levelSet_finite D p)
  rw [Set.ncard_pair (ne_of_lt hxy)] at hlo
  exact ⟨p, le_antisymm (depthOne_physical_solutionCount_le_two D p) hlo⟩

/-- 论文中的指数放热例子确实有两个真实出口压力解。 -/
theorem exampleDepthOne_physical_two_solutions :
    ∃ p : ℝ, (depthOnePhysicalLevelSet exampleDepthOneMixture p).ncard = 2 := by
  apply depthOne_physical_exists_two_of_initial_gt
  rw [exampleDepthOneMixture_heat]
  norm_num

/-- 以激波位置而非停留时间计数的真实出口压力水平集。 -/
def depthOneShockLevelSet {N : ℕ} (D : DepthOneMixture N) (p : ℝ) : Set ℝ :=
  {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (depthOneHeat D) s = p}

theorem depthOne_shockLevelSet_eq_image {N : ℕ} (D : DepthOneMixture N)
    (p : ℝ) :
    shockFromTime (depthOneHeat D) '' depthOnePhysicalLevelSet D p =
      depthOneShockLevelSet D p := by
  have hg := depthOneHeat_heatBudget D
  ext s
  constructor
  · rintro ⟨t, ⟨ht, hp⟩, rfl⟩
    exact ⟨shockFromTime_mem_Ioo hg ht, hp⟩
  · rintro ⟨hs, hp⟩
    have hscc : s ∈ Icc (1 : ℝ) R := ⟨hs.1.le, hs.2.le⟩
    have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, le_of_lt one_lt_R⟩
    have ht : exitTime (depthOneHeat D) s ∈
        Ioo 0 (exitTime (depthOneHeat D) 1) :=
      ⟨exitTime_pos_of_mem_Ioo hs hg, (exitTime_strictAntiOn hg) h1 hscc hs.1⟩
    refine ⟨exitTime (depthOneHeat D) s, ⟨ht, ?_⟩,
      shockFromTime_exitTime hg hscc⟩
    change outletPressure (depthOneHeat D)
      (shockFromTime (depthOneHeat D) (exitTime (depthOneHeat D) s)) = p
    rw [shockFromTime_exitTime hg hscc]
    exact hp

theorem depthOne_shockLevelSet_ncard {N : ℕ} (D : DepthOneMixture N) (p : ℝ) :
    (depthOneShockLevelSet D p).ncard = (depthOnePhysicalLevelSet D p).ncard := by
  have hg := depthOneHeat_heatBudget D
  have hinj : InjOn (shockFromTime (depthOneHeat D)) (depthOnePhysicalLevelSet D p) := by
    intro x hx y hy hxy
    have hx' := exitTime_shockFromTime hg ⟨hx.1.1.le, hx.1.2.le⟩
    have hy' := exitTime_shockFromTime hg ⟨hy.1.1.le, hy.1.2.le⟩
    rw [← hx', ← hy', hxy]
  rw [← depthOne_shockLevelSet_eq_image D p, hinj.ncard_image]

theorem depthOne_shockLevelSet_finite {N : ℕ} (D : DepthOneMixture N) (p : ℝ) :
    (depthOneShockLevelSet D p).Finite := by
  rw [← depthOne_shockLevelSet_eq_image D p]
  exact (depthOne_physical_levelSet_finite D p).image _

/-- 深度一实际激波位置的解数至多为二。 -/
theorem depthOne_shock_solutionCount_le_two {N : ℕ} (D : DepthOneMixture N) (p : ℝ) :
    (depthOneShockLevelSet D p).ncard ≤ 2 := by
  rw [depthOne_shockLevelSet_ncard]
  exact depthOne_physical_solutionCount_le_two D p

/-- 指数放热例子在某个背压下恰有两个真实激波位置。 -/
theorem exampleDepthOne_shock_two_solutions :
    ∃ p : ℝ, (depthOneShockLevelSet exampleDepthOneMixture p).ncard = 2 := by
  obtain ⟨p, hp⟩ := exampleDepthOne_physical_two_solutions
  exact ⟨p, (depthOne_shockLevelSet_ncard exampleDepthOneMixture p).trans hp⟩

/-- 具体两组分反应网络在某个背压下恰有两个真实激波位置。 -/
theorem singleStep_network_two_shocks :
    ∃ p : ℝ, Set.ncard
      {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG singleStepNetwork) s = p} = 2 := by
  obtain ⟨p, hp⟩ := exampleDepthOne_shock_two_solutions
  refine ⟨p, ?_⟩
  rw [singleStep_networkG_eq_depthOne]
  exact hp

/-- 入口可达深度一网络的真实激波水平集有限。 -/
theorem inletDepthOne_network_shockLevelSet_finite {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) (hbudget : networkTotalHeat net ≤ 2 / 5)
    (p : ℝ) :
    {s : ℝ | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p}.Finite := by
  have h := depthOne_shockLevelSet_finite (inletDepthOneMixtureOfNetwork net hdepth hbudget) p
  simpa only [depthOneShockLevelSet, inletDepthOneMixtureOfNetwork_heat] using h

/-- 入口可达深度一网络在任意背压下至多有两个真实激波位置。 -/
theorem inletDepthOne_network_shockCount_le_two {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) (hbudget : networkTotalHeat net ≤ 2 / 5)
    (p : ℝ) :
    Set.ncard
      {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p} ≤ 2 := by
  have h := depthOne_shock_solutionCount_le_two
    (inletDepthOneMixtureOfNetwork net hdepth hbudget) p
  simpa only [depthOneShockLevelSet, inletDepthOneMixtureOfNetwork_heat] using h

/-- 一般深度一反应图的真实激波水平集有限。 -/
theorem depthOne_network_shockLevelSet_finite {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) (hbudget : networkTotalHeat net ≤ 2 / 5)
    (p : ℝ) :
    {s : ℝ | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p}.Finite := by
  have h := depthOne_shockLevelSet_finite (depthOneMixtureOfNetwork net hdepth hbudget) p
  simpa only [depthOneShockLevelSet, depthOneMixtureOfNetwork_heat] using h

/-- 一般深度一反应图在任意背压下至多有两个真实激波位置。 -/
theorem depthOne_network_shockCount_le_two {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) (hbudget : networkTotalHeat net ≤ 2 / 5)
    (p : ℝ) :
    Set.ncard
      {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p} ≤ 2 := by
  have h := depthOne_shock_solutionCount_le_two
    (depthOneMixtureOfNetwork net hdepth hbudget) p
  simpa only [depthOneShockLevelSet, depthOneMixtureOfNetwork_heat] using h

theorem singleStepNetwork_depthOne : IsDepthOneNetwork singleStepNetwork := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [singleStepNetwork]

theorem singleStepNetwork_totalHeat_le :
    networkTotalHeat singleStepNetwork ≤ 2 / 5 := by
  apply (networkG_heatBudget_iff singleStepNetwork).1
  rw [singleStep_networkG_eq_depthOne]
  exact depthOneHeat_heatBudget exampleDepthOneMixture

/-- 两解例子的背压严格为正。 -/
theorem singleStep_network_two_positive_shocks :
    ∃ p : ℝ, 0 < p ∧ Set.ncard
      {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG singleStepNetwork) s = p} = 2 := by
  obtain ⟨p, hp⟩ := singleStep_network_two_shocks
  obtain ⟨s, t, _, hset⟩ := Set.ncard_eq_two.mp hp
  have hs : s ∈ {s : ℝ | s ∈ Ioo (1 : ℝ) R ∧
      outletPressure (networkG singleStepNetwork) s = p} := by
    rw [hset]
    simp
  have hg : HeatBudget (networkG singleStepNetwork) :=
    (networkG_heatBudget_iff singleStepNetwork).2 singleStepNetwork_totalHeat_le
  have hpos := physicalOutletPressure_pos hg ⟨hs.1.1.le, hs.1.2.le⟩
  rw [hs.2] at hpos
  exact ⟨p, hpos, hp⟩

/-- 对满足预算的一般深度一网络，两解上界可由实际单步网络达到。 -/
theorem depthOne_network_two_is_sharp :
    (∀ (N : ℕ) (net : LinearNetwork N), IsDepthOneNetwork net →
      networkTotalHeat net ≤ 2 / 5 → ∀ p : ℝ,
        Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p} ≤ 2) ∧
    ∃ (net : LinearNetwork 2) (p : ℝ),
      0 < p ∧ IsDepthOneNetwork net ∧ networkTotalHeat net ≤ 2 / 5 ∧
        Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p} = 2 := by
  constructor
  · intro N net hdepth hbudget p
    exact depthOne_network_shockCount_le_two net hdepth hbudget p
  · obtain ⟨p, hpos, hp⟩ := singleStep_network_two_positive_shocks
    exact ⟨singleStepNetwork, p, hpos, singleStepNetwork_depthOne,
      singleStepNetwork_totalHeat_le, hp⟩

/-- 按论文的入口可达深度计，深度至多一的两解上界可达到。 -/
theorem inletDepthOne_network_two_is_sharp :
    (∀ (N : ℕ) (net : LinearNetwork N), IsInletDepthOneNetwork net →
      networkTotalHeat net ≤ 2 / 5 → ∀ p : ℝ,
        Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p} ≤ 2) ∧
    ∃ (net : LinearNetwork 2) (p : ℝ),
      0 < p ∧ IsInletDepthOneNetwork net ∧ networkTotalHeat net ≤ 2 / 5 ∧
        Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p} = 2 := by
  constructor
  · intro N net hdepth hbudget p
    exact inletDepthOne_network_shockCount_le_two net hdepth hbudget p
  · obtain ⟨p, hpos, hp⟩ := singleStep_network_two_positive_shocks
    exact ⟨singleStepNetwork, p, hpos, singleStepNetwork_depthOne.inlet,
      singleStepNetwork_totalHeat_le, hp⟩

end TransonicReaction
