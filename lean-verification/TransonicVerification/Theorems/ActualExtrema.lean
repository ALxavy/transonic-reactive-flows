import TransonicVerification.Theorems.InteriorInstantiation
import TransonicVerification.Theorems.DepthOneActual
import TransonicVerification.Theorems.CountRealization
import TransonicVerification.Model.NetworkDepth

set_option maxHeartbeats 1600000

/-!
# 两步链网络的真实压力临界点

截断阈值只用于定位交点；本文件把这些交点重新识别为真实出口压力的
临界点，并在完整物理时间区间上证明压力的分段单调性。
-/

noncomputable section

open Real Set Filter MeasureTheory
open scoped Interval Topology BigOperators Classical

namespace TransonicReaction

lemma chain_heat_lt_actualGamma_before_start {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Ioo 0 (exitTime (gChain n) 1)) (hstart : t ≤ interiorStart n) :
    gChain n t < actualGammaFun n t := by
  have hg := gChain_lt_ten_before_first hn ht.1.le
    (hstart.trans (interiorStart_le_one_tenth n hn))
  have hshort : t ≤ (1 / 50 : ℝ) :=
    le_trans hstart (interiorStart_le_one_fifty n hn)
  have hΓ := actualGammaFun_short_interior hn ht.1 hshort ht.2
  linarith

lemma chain_heat_lt_actualGamma_after_last {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Ioo 0 (exitTime (gChain n) 1))
    (hlast : 4 * twoStepTime n (n - 1) ≤ t) :
    gChain n t < actualGammaFun n t := by
  have hg := gChain_lt_seven_point_five_after_last hn hlast
  have hΓ := actualGammaFun_gt_interior hn ht.1 ht.2
  linarith

/-- 在整个物理开区间内，截断阈值与真实阈值给出相同的符号。 -/
lemma gammaExt_comparison_actual {n : ℕ} (hn : 0 < n) {T t : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1)
    (ht : t ∈ Ioo 0 (exitTime (gChain n) 1)) :
    (gChain n t < gammaExt n T t ↔ gChain n t < actualGammaFun n t) ∧
      (gammaExt n T t < gChain n t ↔ actualGammaFun n t < gChain n t) ∧
      (gChain n t = gammaExt n T t ↔ gChain n t = actualGammaFun n t) := by
  have hstartT : interiorStart n ≤ T :=
    le_trans (interiorStart_le_four_last n hn) hT4.le
  by_cases hstart : t ≤ interiorStart n
  · have hga := chain_heat_lt_actualGamma_before_start hn ht hstart
    have hge : gChain n t < gammaExt n T t := by
      have hshort : t ∈ Icc (0 : ℝ) (1 / 50) :=
        ⟨ht.1.le, le_trans hstart (interiorStart_le_one_fifty n hn)⟩
      have hΓ := (gammaExt_short_bounds n hn T hshort).1
      have hg := gChain_lt_ten_before_first hn ht.1.le
        (hstart.trans (interiorStart_le_one_tenth n hn))
      linarith
    constructor
    · exact ⟨fun _ => hga, fun _ => hge⟩
    constructor
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  · by_cases htail : T ≤ t
    · have hlast : 4 * twoStepTime n (n - 1) ≤ t := le_trans hT4.le htail
      have hga := chain_heat_lt_actualGamma_after_last hn ht hlast
      have hge : gChain n t < gammaExt n T t := by
        have hg := gChain_lt_seven_point_five_after_last hn hlast
        have hΓ := gammaExt_gt n hn hstartT hTT t
        linarith
      constructor
      · exact ⟨fun _ => hga, fun _ => hge⟩
      constructor
      · constructor <;> intro h <;> linarith
      · constructor <;> intro h <;> linarith
    · have hEq : gammaExt n T t = actualGammaFun n t :=
        gammaExt_eq_actualGammaFun_of_mem n (le_of_not_ge hstart) (le_of_not_ge htail)
      simp [hEq]

lemma chain_pressure_deriv_zero_iff {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Ioo 0 (exitTime (gChain n) 1)) :
    deriv (pressureProfile (gChain n)) t = 0 ↔
      gChain n t = actualGammaFun n t := by
  have hd := pressureProfile_hasDerivAt_actualA n hn ht
  have ha := actualA_pos n hn ⟨ht.1.le, ht.2.le⟩
  rw [hd.deriv]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  · intro h
    rw [h]
    ring

/-- 真实压力在完整物理开区间中的临界点恰是构造出的 `2n` 个峰谷。 -/
theorem chain_actual_criticalPoints_iff {n : ℕ} (hn : 0 < n) {T t : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1)
    (ht : t ∈ Ioo 0 (exitTime (gChain n) 1)) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    deriv (pressureProfile (gChain n)) t = 0 ↔
      (∃ i, i < n ∧ t = upperCritical D i) ∨
        (∃ i, i < n ∧ t = lowerCritical D i) := by
  dsimp only
  let D := extremumDataNoFamily n hn T hT4 hTT
  have hcmp := (gammaExt_comparison_actual hn hT4 hTT ht).2.2
  rw [chain_pressure_deriv_zero_iff hn ht, ← hcmp]
  change gChain n t = D.Gamma t ↔ _
  constructor
  · exact root_eq_upper_or_lower D ht.1.le
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact (upperCritical_mem D hi).2
    · exact (lowerCritical_mem D hi).2

/-- 完整物理时间开区间中真实压力恰有 `2n` 个临界点。 -/
theorem chain_actual_criticalPoints_ncard {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    Set.ncard {t : ℝ | t ∈ Ioo 0 (exitTime (gChain n) 1) ∧
      deriv (pressureProfile (gChain n)) t = 0} = 2 * n := by
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamily n hn T hT4 hTT
  have hset :
      {t : ℝ | t ∈ Ioo 0 (exitTime (gChain n) 1) ∧
          deriv (pressureProfile (gChain n)) t = 0} =
        {t : ℝ | t ∈ Icc 0 T ∧ deriv Q.P t = 0} := by
    ext t
    constructor
    · rintro ⟨ht, hz⟩
      have hrootA := (chain_pressure_deriv_zero_iff hn ht).mp hz
      have hroot : gChain n t = gammaExt n T t :=
        (gammaExt_comparison_actual hn hT4 hTT ht).2.2.mpr hrootA
      have hmem := gammaExt_root_mem_Ioo n hn hT4 hTT hroot
      have ht0 : 0 ≤ t := le_trans (interiorStart_pos n hn).le hmem.1.le
      have htT : t ≤ T := hmem.2.le
      refine ⟨⟨ht0, htT⟩, ?_⟩
      apply (pressure_deriv_eq_zero_iff D Q ⟨ht0, htT⟩).mpr
      exact hroot
    · rintro ⟨ht, hz⟩
      have hroot : gChain n t = gammaExt n T t :=
        (pressure_deriv_eq_zero_iff D Q ht).mp hz
      have hmem := gammaExt_root_mem_Ioo n hn hT4 hTT hroot
      have htE : t ∈ Ioo 0 (exitTime (gChain n) 1) :=
        ⟨lt_trans (interiorStart_pos n hn) hmem.1, lt_trans hmem.2 hTT⟩
      refine ⟨htE, ?_⟩
      apply (chain_pressure_deriv_zero_iff hn htE).mpr
      exact (gammaExt_comparison_actual hn hT4 hTT htE).2.2.mp hroot
  rw [hset]
  exact criticalPoints_ncard D Q

private lemma hasDerivAt_mul_of_continuousAt_zero
    {f g : ℝ → ℝ} {x g' : ℝ}
    (hf : ContinuousAt f x) (hg : HasDerivAt g g' x) (hg0 : g x = 0) :
    HasDerivAt (fun y => f y * g y) (f x * g') x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hlim : Tendsto (fun y => f y * slope g x y) (𝓝[≠] x) (𝓝 (f x * g')) :=
    (hf.tendsto.mono_left nhdsWithin_le_nhds).mul hg.tendsto_slope
  have heq : slope (fun y => f y * g y) x = fun y => f y * slope g x y := by
    funext y
    simp only [slope_def_field, hg0, mul_zero, sub_zero]
    ring
  rw [heq]
  exact hlim

private lemma chain_actual_pressure_second_at_root {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Ioo 0 (exitTime (gChain n) 1)) (hshort : t < (1 / 50 : ℝ))
    (hroot : gChain n t = actualGammaFun n t) :
    HasDerivAt (deriv (pressureProfile (gChain n)))
      (actualA n t * (deriv (actualGammaFun n) t - deriv (gChain n) t)) t := by
  have hΓ := actualGammaFun_deriv_at_root_of_short n hn ht.1 hshort ht.2 hroot
  have hg : HasDerivAt (gChain n) (deriv (gChain n) t) t :=
    (gChain_hasDerivAt n hn t).differentiableAt.hasDerivAt
  have ha : ContinuousAt (actualA n) t :=
    (actualA_continuousOn n hn t ⟨ht.1.le, ht.2.le⟩).continuousAt
      (Icc_mem_nhds ht.1 ht.2)
  have hzero : actualGammaFun n t - gChain n t = 0 := sub_eq_zero.mpr hroot.symm
  have hderiv := hasDerivAt_mul_of_continuousAt_zero ha (hΓ.1.sub hg) hzero
  have heq : deriv (pressureProfile (gChain n)) =ᶠ[𝓝 t]
      (fun u => actualA n u * (actualGammaFun n u - gChain n u)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (pressureProfile_hasDerivAt_actualA n hn hu).deriv
  exact hderiv.congr_of_eventuallyEq heq

/-- 真实压力的各极大点二阶导数为负，各极小点二阶导数为正。 -/
theorem chain_actual_extrema_nondegenerate {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    ∀ i, i < n →
      (∃ K : ℝ, K < 0 ∧
        HasDerivAt (deriv (pressureProfile (gChain n))) K (upperCritical D i)) ∧
      (∃ K : ℝ, 0 < K ∧
        HasDerivAt (deriv (pressureProfile (gChain n))) K (lowerCritical D i)) := by
  dsimp only
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamily n hn T hT4 hTT
  intro i hi
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have htiShort := twoStepTime_lt_one_twohundred hn hi
  have hfourShort := four_mul_twoStepTime_lt_one_fifty hn hi
  have huwin := (upperCritical_mem D hi).1
  have hlwin := (lowerCritical_mem D hi).1
  have huIoo : upperCritical D i ∈ Ioo 0 (exitTime (gChain n) 1) :=
    ⟨upperCritical_pos D hi, (upperCritical_lt_T D Q hi).trans hTT⟩
  have hlIoo : lowerCritical D i ∈ Ioo 0 (exitTime (gChain n) 1) :=
    ⟨lowerCritical_pos D hi, (lowerCritical_lt_T D Q hi).trans hTT⟩
  have huShort : upperCritical D i < (1 / 50 : ℝ) := by
    nlinarith [huwin.2]
  have hlShort : lowerCritical D i < (1 / 50 : ℝ) :=
    hlwin.2.trans hfourShort
  have huRoot : gChain n (upperCritical D i) = actualGammaFun n (upperCritical D i) :=
    (gammaExt_comparison_actual hn hT4 hTT huIoo).2.2.mp (upperCritical_mem D hi).2
  have hlRoot : gChain n (lowerCritical D i) = actualGammaFun n (lowerCritical D i) :=
    (gammaExt_comparison_actual hn hT4 hTT hlIoo).2.2.mp (lowerCritical_mem D hi).2
  have huΓ := actualGammaFun_deriv_at_root_of_short n hn huIoo.1 huShort huIoo.2 huRoot
  have hlΓ := actualGammaFun_deriv_at_root_of_short n hn hlIoo.1 hlShort hlIoo.2 hlRoot
  have hug := gChain_deriv_first_interval hn hi huwin.1.le huwin.2.le
  have hlg := gChain_deriv_neg_second_interval hn hi hlwin.1.le hlwin.2.le
  have huΓmul := mul_lt_mul_of_pos_left huΓ.2.2 hti
  have huorder : deriv (actualGammaFun n) (upperCritical D i) <
      deriv (gChain n) (upperCritical D i) := by
    have hscaled : twoStepTime n i * deriv (actualGammaFun n) (upperCritical D i) <
        twoStepTime n i * deriv (gChain n) (upperCritical D i) := by
      nlinarith [huΓmul, hug, htiShort]
    exact lt_of_mul_lt_mul_left hscaled hti.le
  have huSign : deriv (actualGammaFun n) (upperCritical D i) -
      deriv (gChain n) (upperCritical D i) < 0 := sub_neg.mpr huorder
  have hlSign : 0 < deriv (actualGammaFun n) (lowerCritical D i) -
      deriv (gChain n) (lowerCritical D i) := by linarith [hlΓ.2.1, hlg]
  constructor
  · refine ⟨_, mul_neg_of_pos_of_neg (actualA_pos n hn ⟨huIoo.1.le, huIoo.2.le⟩) huSign, ?_⟩
    exact chain_actual_pressure_second_at_root hn huIoo huShort huRoot
  · refine ⟨_, mul_pos (actualA_pos n hn ⟨hlIoo.1.le, hlIoo.2.le⟩) hlSign, ?_⟩
    exact chain_actual_pressure_second_at_root hn hlIoo hlShort hlRoot

private lemma chain_interior_subset {n : ℕ} {a b t : ℝ}
    (hsub : Icc a b ⊆ Icc (0 : ℝ) (exitTime (gChain n) 1))
    (ht : t ∈ Ioo a b) : t ∈ Ioo 0 (exitTime (gChain n) 1) := by
  have hab : a ≤ b := le_trans ht.1.le ht.2.le
  have ha := (hsub ⟨le_rfl, hab⟩).1
  have hb := (hsub ⟨hab, le_rfl⟩).2
  exact ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩

private lemma chain_strictMonoOn_of_heat_lt_gamma {n : ℕ} (hn : 0 < n)
    {a b : ℝ} (hsub : Icc a b ⊆ Icc (0 : ℝ) (exitTime (gChain n) 1))
    (hsign : ∀ t ∈ Ioo a b, gChain n t < actualGammaFun n t) :
    StrictMonoOn (pressureProfile (gChain n)) (Icc a b) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
  · exact (pressureProfile_continuousOn (gChain_heatBudget n hn)).mono hsub
  · intro t ht
    rw [interior_Icc] at ht
    exact (pressureProfile_hasDerivAt_actualA n hn
      (chain_interior_subset hsub ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htE := chain_interior_subset hsub ht
    have ha := actualA_pos n hn ⟨htE.1.le, htE.2.le⟩
    exact mul_pos ha (sub_pos.mpr (hsign t ht))

private lemma chain_strictAntiOn_of_gamma_lt_heat {n : ℕ} (hn : 0 < n)
    {a b : ℝ} (hsub : Icc a b ⊆ Icc (0 : ℝ) (exitTime (gChain n) 1))
    (hsign : ∀ t ∈ Ioo a b, actualGammaFun n t < gChain n t) :
    StrictAntiOn (pressureProfile (gChain n)) (Icc a b) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
  · exact (pressureProfile_continuousOn (gChain_heatBudget n hn)).mono hsub
  · intro t ht
    rw [interior_Icc] at ht
    exact (pressureProfile_hasDerivAt_actualA n hn
      (chain_interior_subset hsub ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htE := chain_interior_subset hsub ht
    have ha := actualA_pos n hn ⟨htE.1.le, htE.2.le⟩
    exact mul_neg_of_pos_of_neg ha (sub_neg.mpr (hsign t ht))

/-- 真实压力在全部峰谷之间交替严格单调，包括两个物理端点附近。 -/
theorem chain_actual_pressure_monotonicity {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    StrictMonoOn (pressureProfile (gChain n)) (Icc 0 (upperCritical D 0)) ∧
      (∀ i, i < n →
        StrictAntiOn (pressureProfile (gChain n))
          (Icc (upperCritical D i) (lowerCritical D i))) ∧
      (∀ i, i + 1 < n →
        StrictMonoOn (pressureProfile (gChain n))
          (Icc (lowerCritical D i) (upperCritical D (i + 1)))) ∧
      StrictMonoOn (pressureProfile (gChain n))
        (Icc (lowerCritical D (n - 1)) (exitTime (gChain n) 1)) := by
  dsimp only
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamily n hn T hT4 hTT
  have hupE : ∀ i, i < n → upperCritical D i < exitTime (gChain n) 1 :=
    fun _ hi => lt_trans (upperCritical_lt_T D Q hi) hTT
  have hloE : ∀ i, i < n → lowerCritical D i < exitTime (gChain n) 1 :=
    fun _ hi => lt_trans (lowerCritical_lt_T D Q hi) hTT
  have hlast : n - 1 < n := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply chain_strictMonoOn_of_heat_lt_gamma hn
    · intro t ht
      exact ⟨ht.1, le_trans ht.2 (hupE 0 hn).le⟩
    · intro t ht
      have htE : t ∈ Ioo 0 (exitTime (gChain n) 1) := ⟨ht.1, lt_trans ht.2 (hupE 0 hn)⟩
      exact (gammaExt_comparison_actual hn hT4 hTT htE).1.mp
        (g_lt_Gamma_on_zero_upper D t ht)
  · intro i hi
    apply chain_strictAntiOn_of_gamma_lt_heat hn
    · intro t ht
      exact ⟨le_trans (upperCritical_pos D hi).le ht.1,
        le_trans ht.2 (hloE i hi).le⟩
    · intro t ht
      have htE : t ∈ Ioo 0 (exitTime (gChain n) 1) :=
        ⟨lt_trans (upperCritical_pos D hi) ht.1, lt_trans ht.2 (hloE i hi)⟩
      exact (gammaExt_comparison_actual hn hT4 hTT htE).2.1.mp
        (g_gt_Gamma_on_upper_lower D hi t ht)
  · intro i hi
    have hi' : i < n := by omega
    apply chain_strictMonoOn_of_heat_lt_gamma hn
    · intro t ht
      exact ⟨le_trans (lowerCritical_pos D hi').le ht.1,
        le_trans ht.2 (hupE (i + 1) hi).le⟩
    · intro t ht
      have htE : t ∈ Ioo 0 (exitTime (gChain n) 1) :=
        ⟨lt_trans (lowerCritical_pos D hi') ht.1, lt_trans ht.2 (hupE (i + 1) hi)⟩
      exact (gammaExt_comparison_actual hn hT4 hTT htE).1.mp
        (g_lt_Gamma_on_lower_next D hi t ht)
  · apply chain_strictMonoOn_of_heat_lt_gamma hn
    · intro t ht
      exact ⟨le_trans (lowerCritical_pos D hlast).le ht.1, ht.2⟩
    · intro t ht
      have htE : t ∈ Ioo 0 (exitTime (gChain n) 1) :=
        ⟨lt_trans (lowerCritical_pos D hlast) ht.1, ht.2⟩
      by_cases htT : t < T
      · exact (gammaExt_comparison_actual hn hT4 hTT htE).1.mp
          (g_lt_Gamma_on_lower_last D Q t ⟨ht.1, htT⟩)
      · exact chain_heat_lt_actualGamma_after_last hn htE (by linarith)

/-- 在截断区间内，辅助压力与真实压力之差为常数。 -/
lemma pressureExt_sub_profile_eq_of_mem {n : ℕ} (hn : 0 < n) {T a c : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1)
    (ha : a ∈ Icc (interiorStart n) T)
    (hc : c ∈ Icc (interiorStart n) T) :
    pressureExt n T a - pressureProfile (gChain n) a =
      pressureExt n T c - pressureProfile (gChain n) c := by
  have hstartT : interiorStart n ≤ T :=
    le_trans (interiorStart_le_four_last n hn) hT4.le
  have hspos := interiorStart_pos n hn
  let f : ℝ → ℝ := fun x => pressureExt n T x - pressureProfile (gChain n) x
  suffices h : ∀ {a c : ℝ}, a ∈ Icc (interiorStart n) T →
      c ∈ Icc (interiorStart n) T → a ≤ c → f a = f c by
    rcases le_total a c with hac | hca
    · exact h ha hc hac
    · exact (h hc ha hca).symm
  intro a c ha hc hac
  rcases eq_or_lt_of_le hac with rfl | hac
  · rfl
  · have hcont : ContinuousOn f (Icc a c) := by
      have hprof : ContinuousOn (pressureProfile (gChain n)) (Icc a c) :=
        (pressureProfile_continuousOn (gChain_heatBudget n hn)).mono
          (fun x hx => ⟨le_trans hspos.le (le_trans ha.1 hx.1),
            le_trans hx.2 (le_trans hc.2 hTT.le)⟩)
      exact (pressureExt_continuous n hn hstartT hTT).continuousOn.sub hprof
    have hderiv : ∀ x ∈ Ioo a c, HasDerivAt f (0 : ℝ) x := by
      intro x hx
      have hxE : x ∈ Ioo 0 (exitTime (gChain n) 1) :=
        ⟨lt_of_le_of_lt (le_trans hspos.le ha.1) hx.1,
          lt_of_lt_of_le hx.2 (le_trans hc.2 hTT.le)⟩
      have hPE := pressureExt_hasDerivAt_of_mem n hn hstartT hTT
        ⟨hxE.1.le, le_trans hx.2.le hc.2⟩
      have hprof := pressureProfile_hasDerivAt_actualA n hn hxE
      refine (hPE.sub hprof).congr_deriv ?_
      rw [gammaExt_eq_actualGammaFun_of_mem n
        (le_trans ha.1 hx.1.le) (le_trans hx.2.le hc.2)]
      ring
    obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_slope f (fun _ : ℝ => 0)
      hac hcont hderiv
    have hne : c - a ≠ 0 := by linarith
    have hslope : (f c - f a) / (c - a) = 0 := hx.symm
    field_simp [hne] at hslope
    linarith

/-- 从零时刻到截断起点的真实压力增量小于首个时间尺度的一半。 -/
lemma chain_pressure_start_sub_zero_lt {n : ℕ} (hn : 0 < n) :
    pressureProfile (gChain n) (interiorStart n) -
        pressureProfile (gChain n) 0 < (1 / 2 : ℝ) * twoStepTime n 0 := by
  let s := interiorStart n
  let P := pressureProfile (gChain n)
  let f' : ℝ → ℝ := fun x => actualA n x * (actualGammaFun n x - gChain n x)
  have hs : 0 < s := interiorStart_pos n hn
  have hsE : s < exitTime (gChain n) 1 := interiorStart_lt_exitTime n hn
  have hsShort : s ≤ (1 / 50 : ℝ) := interiorStart_le_one_fifty n hn
  have hcont : ContinuousOn P (Icc 0 s) :=
    (pressureProfile_continuousOn (gChain_heatBudget n hn)).mono
      (fun _ hx => ⟨hx.1, le_trans hx.2 hsE.le⟩)
  have hderiv : ∀ x ∈ Ioo 0 s, HasDerivAt P (f' x) x := by
    intro x hx
    exact pressureProfile_hasDerivAt_actualA n hn ⟨hx.1, lt_trans hx.2 hsE⟩
  obtain ⟨x, hx, hdx⟩ := exists_hasDerivAt_eq_slope P f' hs hcont hderiv
  have hxshort : x ∈ Icc (0 : ℝ) (1 / 50) :=
    ⟨hx.1.le, le_trans hx.2.le hsShort⟩
  have ha := actualA_short_bounds n hn hxshort
  have hΓ := actualGammaFun_short_interior hn hx.1 hxshort.2 (lt_trans hx.2 hsE)
  have hg := gChain_nonneg n hn hx.1.le
  have ha0 : 0 < actualA n x := by linarith [ha.1]
  have hΓg : actualGammaFun n x - gChain n x < (152 / 10 : ℝ) := by linarith
  have hmult := mul_lt_mul_of_pos_left hΓg ha0
  have hmult' := mul_lt_mul_of_pos_right ha.2 (show (0 : ℝ) < 152 / 10 by norm_num)
  have hdx5 : f' x < 5 := by dsimp [f']; nlinarith
  have hprod := mul_lt_mul_of_pos_right hdx5 hs
  have heq : P s - P 0 = f' x * s := by
    rw [hdx]
    field_simp [ne_of_gt hs]
    ring
  rw [heq]
  dsimp [s, interiorStart] at hprod ⊢
  nlinarith

private lemma pressureCurve_height_slack {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    {i : ℕ} (hi : i < n) :
    (0.063 : ℝ) * twoStepTime n i < Q.P (upperCritical D i) - Q.P 0 ∧
      Q.P (upperCritical D i) - Q.P 0 < (1.455 : ℝ) * twoStepTime n i ∧
      (1.51 : ℝ) * twoStepTime n i < Q.P 0 - Q.P (lowerCritical D i) ∧
      Q.P 0 - Q.P (lowerCritical D i) < (25.9 : ℝ) * twoStepTime n i := by
  have hn := D.hn
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have hpeaklo : (0.063 : ℝ) * twoStepTime n i <
      Q.P (upperCritical D i) - Q.P 0 := by
    have hp := pressure_sub_lower D Q ha_lo ha_hi hi (y := (1 / 10 : ℝ))
      (by norm_num) (by norm_num)
    have hB : 80 * Sfun ((1 / 10 : ℝ)) + 80 / 499 +
        40 * ((1 / 10 : ℝ)) ^ 2 / 499 + (1 / 10 : ℝ) * (1 / 10 : ℝ) < 0.546 := by
      nlinarith [Sfun_one_tenth_lt]
    have hcoef : (0.063 : ℝ) <
        (((237 / 1000 : ℝ) * 10 * (1 / 10 : ℝ)) - (316 / 1000 : ℝ) *
          (80 * Sfun ((1 / 10 : ℝ)) + 80 / 499 +
            40 * ((1 / 10 : ℝ)) ^ 2 / 499 + (1 / 10 : ℝ) * (1 / 10 : ℝ))) := by
      nlinarith [hB]
    have hm := mul_lt_mul_of_pos_right hcoef hti
    have hmono := pressure_one_tenth_lt_upperCritical D Q hi
    linarith
  have hpeakhi : Q.P (upperCritical D i) - Q.P 0 <
      (1.455 : ℝ) * twoStepTime n i := by
    let y : ℝ := upperCritical D i / twoStepTime n i
    have hu := (upperCritical_mem D hi).1
    have hy0 : 0 ≤ y := div_nonneg (upperCritical_pos D hi).le hti.le
    have hylt : y < (3 / 10 : ℝ) := by
      rw [div_lt_iff₀ hti]
      nlinarith [hu.2]
    have hy4 : y ≤ 4 := by linarith
    have hp := pressure_sub_upper D Q ha_lo ha_hi hi hy0 hy4
    have hymul : y * twoStepTime n i = upperCritical D i := by
      dsimp [y]
      field_simp [hti.ne']
    have hp' : Q.P (upperCritical D i) - Q.P 0 ≤
        (((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * y -
          (237 / 1000 : ℝ) * (80 * Sfun y)) * twoStepTime n i := by
      simpa only [hymul] using hp
    have hS : 0 ≤ Sfun y := Sfun_nonneg hy0
    have hcoef : ((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * y -
        (237 / 1000 : ℝ) * (80 * Sfun y) < 1.455 := by
      nlinarith
    have hm := mul_lt_mul_of_pos_right hcoef hti
    linarith
  have hvalleylo : (1.51 : ℝ) * twoStepTime n i <
      Q.P 0 - Q.P (lowerCritical D i) := by
    have hp := pressure_sub_upper D Q ha_lo ha_hi hi (y := (2 : ℝ))
      (by norm_num) (by norm_num)
    have hcoef : ((316 / 1000 : ℝ) * (153 / 10 : ℝ) * 2) -
        (237 / 1000 : ℝ) * (80 * Sfun 2) < -(1.51 : ℝ) := by
      nlinarith [Sfun_two_gt]
    have hm := mul_lt_mul_of_pos_right hcoef hti
    have hmono := pressure_lowerCritical_lt_two D Q hi
    linarith
  have hvalleyhi : Q.P 0 - Q.P (lowerCritical D i) <
      (25.9 : ℝ) * twoStepTime n i := by
    let y : ℝ := lowerCritical D i / twoStepTime n i
    have hl := (lowerCritical_mem D hi).1
    have hy0 : 0 ≤ y := div_nonneg (lowerCritical_pos D hi).le hti.le
    have hylt : y < 4 := by
      rw [div_lt_iff₀ hti]
      nlinarith [hl.2]
    have hp := pressure_sub_lower D Q ha_lo ha_hi hi hy0 hylt.le
    have hymul : y * twoStepTime n i = lowerCritical D i := by
      dsimp [y]
      field_simp [hti.ne']
    have hp' : ((((237 / 1000 : ℝ) * 10 * y) - (316 / 1000 : ℝ) *
        (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y)) *
          twoStepTime n i) ≤ Q.P (lowerCritical D i) - Q.P 0 := by
      simpa only [hymul] using hp
    have hCy : 0 ≤ (((237 / 1000 : ℝ) * 10 * y) * twoStepTime n i) := by
      positivity
    have hB : 80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y <
        80 + 720 / 499 + 0.4 := by
      have hS := Sfun_le_one hy0
      have hy2 : y ^ 2 < 16 := by nlinarith [hylt, hy0]
      nlinarith [hS, hy2, hylt, hy0]
    have hcoef : (316 / 1000 : ℝ) *
        (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y) < 25.9 := by
      nlinarith [hB]
    have hm := mul_lt_mul_of_pos_right hcoef hti
    nlinarith [hp', hCy]
  exact ⟨hpeaklo, hpeakhi, hvalleylo, hvalleyhi⟩

/-- 引理 3.2 的四个定量高度界对真实出口压力成立。 -/
theorem chain_actual_extrema_height_bounds {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    let P := pressureProfile (gChain n)
    ∀ i, i < n →
      (0.06 : ℝ) * twoStepTime n i < P (upperCritical D i) - P 0 ∧
        P (upperCritical D i) - P 0 < (1.46 : ℝ) * twoStepTime n i ∧
        (1.5 : ℝ) * twoStepTime n i < P 0 - P (lowerCritical D i) ∧
        P 0 - P (lowerCritical D i) < 26 * twoStepTime n i := by
  dsimp only
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamily n hn T hT4 hTT
  let P := pressureProfile (gChain n)
  let s := interiorStart n
  have hg := gChain_heatBudget n hn
  have hsT : s ≤ T := (interiorStart_le_four_last n hn).trans hT4.le
  have ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t :=
    fun _ ht => (actualA_short_bounds n hn ht).1
  have ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ) :=
    fun _ ht => (actualA_short_bounds n hn ht).2
  have hQzero : Q.P 0 = P 0 := by
    change pressureExt n T 0 = pressureProfile (gChain n) 0
    rw [pressureExt_zero, pressureProfile_zero hg]
  intro i hi
  have hti := twoStepTime_pos hn hi
  have hfirst : twoStepTime n 0 ≤ twoStepTime n i := by
    have hratio := twoStepTime_ratio_le hn (i := i) (j := 0) (Nat.zero_le i)
    have hpow : (1 : ℝ) ≤ (500 : ℝ) ^ (i - 0) := one_le_pow₀ (by norm_num)
    have hdiv : (1 : ℝ) ≤ twoStepTime n i / twoStepTime n 0 := by
      rw [hratio]
      exact hpow
    exact (one_le_div (twoStepTime_pos hn hn)).mp hdiv
  have hscale : (17 / 10 : ℝ) * s ≤ (1 / 1000 : ℝ) * twoStepTime n i := by
    dsimp [s, interiorStart]
    nlinarith
  have herr : |Q.P s - P s| ≤ (1 / 1000 : ℝ) * twoStepTime n i := by
    have h := pressureExt_sub_pressureProfile_start_abs_le n hn hT4 hTT
    change |Q.P s - P s| ≤ (17 / 10 : ℝ) * s at h
    exact h.trans hscale
  have hUmem : upperCritical D i ∈ Icc s T := by
    have h := gammaExt_root_mem_Ioo n hn hT4 hTT (upperCritical_mem D hi).2
    exact ⟨h.1.le, h.2.le⟩
  have hLmem : lowerCritical D i ∈ Icc s T := by
    have h := gammaExt_root_mem_Ioo n hn hT4 hTT (lowerCritical_mem D hi).2
    exact ⟨h.1.le, h.2.le⟩
  have hUdiff : Q.P (upperCritical D i) - P (upperCritical D i) = Q.P s - P s :=
    pressureExt_sub_profile_eq_of_mem hn hT4 hTT hUmem ⟨le_rfl, hsT⟩
  have hLdiff : Q.P (lowerCritical D i) - P (lowerCritical D i) = Q.P s - P s :=
    pressureExt_sub_profile_eq_of_mem hn hT4 hTT hLmem ⟨le_rfl, hsT⟩
  obtain ⟨hpeaklo, hpeakhi, hvalleylo, hvalleyhi⟩ :=
    pressureCurve_height_slack D Q ha_lo ha_hi hi
  have herrlo := (abs_le.mp herr).1
  have herrhi := (abs_le.mp herr).2
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [hUdiff, hLdiff, hQzero, herrlo, herrhi,
      hpeaklo, hpeakhi, hvalleylo, hvalleyhi]

/-- 真实压力的峰谷严格嵌套，谷值为正，且首末端点位于相应的峰谷之间。 -/
theorem chain_actual_extrema_height_order {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    let P := pressureProfile (gChain n)
    (∀ i, i < n → P (lowerCritical D i) < P 0 ∧ P 0 < P (upperCritical D i)) ∧
      (∀ i j, i < j → j < n →
        P (upperCritical D i) < P (upperCritical D j) ∧
          P (lowerCritical D j) < P (lowerCritical D i)) ∧
      (∀ i, i < n → 0 < P (lowerCritical D i) ∧
        P (upperCritical D i) < P (exitTime (gChain n) 1)) := by
  dsimp only
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamily n hn T hT4 hTT
  let P := pressureProfile (gChain n)
  let s := interiorStart n
  let E := exitTime (gChain n) 1
  have hg := gChain_heatBudget n hn
  have hspos : 0 < s := interiorStart_pos n hn
  have hsT : s ≤ T := le_trans (interiorStart_le_four_last n hn) hT4.le
  have hsU : s < upperCritical D 0 :=
    lt_of_le_of_lt (interiorStart_le_one_tenth n hn) (upperCritical_mem D hn).1.1
  have hlast : n - 1 < n := by omega
  have ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t :=
    fun _ ht => (actualA_short_bounds n hn ht).1
  have ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ) :=
    fun _ ht => (actualA_short_bounds n hn ht).2
  have h32 := lemma_3_2 D Q ha_lo ha_hi
  have hUmem : ∀ i, i < n → upperCritical D i ∈ Icc s T := by
    intro i hi
    have h := gammaExt_root_mem_Ioo n hn hT4 hTT (upperCritical_mem D hi).2
    exact ⟨h.1.le, h.2.le⟩
  have hLmem : ∀ i, i < n → lowerCritical D i ∈ Icc s T := by
    intro i hi
    have h := gammaExt_root_mem_Ioo n hn hT4 hTT (lowerCritical_mem D hi).2
    exact ⟨h.1.le, h.2.le⟩
  have hUdiff : ∀ i, i < n →
      Q.P (upperCritical D i) - P (upperCritical D i) = Q.P s - P s := by
    intro i hi
    exact pressureExt_sub_profile_eq_of_mem hn hT4 hTT
      (hUmem i hi) ⟨le_rfl, hsT⟩
  have hLdiff : ∀ i, i < n →
      Q.P (lowerCritical D i) - P (lowerCritical D i) = Q.P s - P s := by
    intro i hi
    exact pressureExt_sub_profile_eq_of_mem hn hT4 hTT
      (hLmem i hi) ⟨le_rfl, hsT⟩
  have hQzero : Q.P 0 = P 0 := by
    change pressureExt n T 0 = pressureProfile (gChain n) 0
    rw [pressureExt_zero, pressureProfile_zero hg]
  have hQstart : Q.P 0 < Q.P s :=
    pressure_strictMonoOn_zero_upper D Q
      ⟨le_rfl, (upperCritical_pos D hn).le⟩ ⟨hspos.le, hsU.le⟩ hspos
  have hPstart := chain_pressure_start_sub_zero_lt hn
  have hPpeak0 : P 0 < P (upperCritical D 0) := by
    have hm := (chain_actual_pressure_monotonicity hn hT4 hTT).1
    exact hm ⟨le_rfl, (upperCritical_pos D hn).le⟩
      ⟨(upperCritical_pos D hn).le, le_rfl⟩ (upperCritical_pos D hn)
  have hPvalley0 : P (lowerCritical D 0) < P 0 := by
    have hval := height_lowerCritical_upper D Q ha_lo ha_hi hn
    have hdiff := hLdiff 0 hn
    have hti := twoStepTime_pos hn hn
    change P s - P 0 < (1 / 2 : ℝ) * twoStepTime n 0 at hPstart
    linarith
  have hrelative : ∀ i j, i < j → j < n →
      P (upperCritical D i) < P (upperCritical D j) ∧
        P (lowerCritical D j) < P (lowerCritical D i) := by
    intro i j hij hj
    have hi : i < n := lt_trans hij hj
    have horder := h32.2.2 i j hij hj
    have hUi := hUdiff i hi
    have hUj := hUdiff j hj
    have hLi := hLdiff i hi
    have hLj := hLdiff j hj
    constructor <;> linarith
  have hvalley : ∀ i, i < n → P (lowerCritical D i) < P 0 := by
    intro i hi
    by_cases h0 : i = 0
    · simpa [h0] using hPvalley0
    · exact lt_trans (hrelative 0 i (by omega) hi).2 hPvalley0
  have hpeak : ∀ i, i < n → P 0 < P (upperCritical D i) := by
    intro i hi
    by_cases h0 : i = 0
    · simpa [h0] using hPpeak0
    · exact lt_trans hPpeak0 (hrelative 0 i (by omega) hi).1
  have hP0 : P 0 = P_f := pressureProfile_zero hg
  have hPE : (248 / 100 : ℝ) < P E := by
    change (248 / 100 : ℝ) < pressureProfile (gChain n) (exitTime (gChain n) 1)
    rw [pressureProfile_tstar hg]
    exact outletPressure_one_gt_248 n hn
  have hPupper : ∀ i, i < n → P (upperCritical D i) < P E := by
    intro i hi
    have hbound := pressure_upperCritical_upper D Q ha_lo ha_hi hi
    have hdiff := hUdiff i hi
    have hti := twoStepTime_le_last hn hi
    have hlastSmall := twoStepTime_lt_one_twohundred hn hlast
    have hPf := P_f_lt
    change P s - P 0 < (1 / 2 : ℝ) * twoStepTime n 0 at hPstart
    have hfirst := twoStepTime_le_last hn hn
    nlinarith
  refine ⟨fun i hi => ⟨hvalley i hi, hpeak i hi⟩, hrelative, ?_⟩
  intro i hi
  constructor
  · have ht : lowerCritical D i ∈ Icc (0 : ℝ) E :=
      ⟨(lowerCritical_pos D hi).le, (lt_trans (lowerCritical_lt_T D Q hi) hTT).le⟩
    have hs := shockFromTime_mem hg ht
    change 0 < outletPressure (gChain n) (shockFromTime (gChain n) (lowerCritical D i))
    exact physicalOutletPressure_pos hg hs
  · exact hPupper i hi

/-- 将辅助曲线延长到完整出口时间，仅用于沿用共同的断点序列。 -/
noncomputable def pressureCurveNoFamilyFull (n : ℕ) (hn : 0 < n) (T : ℝ)
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    PressureCurve (extremumDataNoFamily n hn T hT4 hTT) (exitTime (gChain n) 1) where
  P := pressureExt n T
  a := actualA n
  T_gt := lt_trans hT4 hTT
  a_pos := fun _ ht => actualA_pos n hn ht
  a_continuous := actualA_continuousOn n hn
  P_deriv := by
    intro t ht
    have hstartT : interiorStart n ≤ T :=
      le_trans (interiorStart_le_four_last n hn) hT4.le
    have h := pressureExt_hasDerivAt n hn hstartT hTT t
    have hA : actualAHorizon n t = actualA n t := by
      unfold actualAHorizon
      rw [exitClamp_eq_of_mem ht]
    refine h.congr_deriv ?_
    simp only [pressureExtIntegrand, hA]
    rfl

/-- 真实压力按完整物理停留时间归一化。 -/
def chainActualNormalized (n : ℕ) (x : ℝ) : ℝ :=
  pressureProfile (gChain n) (x * exitTime (gChain n) 1)

lemma chainActualNormalized_continuousOn {n : ℕ} (hn : 0 < n) :
    ContinuousOn (chainActualNormalized n) (Icc 0 1) := by
  have hE : 0 < exitTime (gChain n) 1 := by
    have h := one_fifty_lt_exitTime_one n hn
    linarith
  have hscale : ContinuousOn (fun x : ℝ => x * exitTime (gChain n) 1) (Icc 0 1) := by
    fun_prop
  have hmap : MapsTo (fun x : ℝ => x * exitTime (gChain n) 1)
      (Icc 0 1) (Icc 0 (exitTime (gChain n) 1)) := by
    intro x hx
    exact ⟨mul_nonneg hx.1 hE.le, by nlinarith [hx.2, hE]⟩
  exact (pressureProfile_continuousOn (gChain_heatBudget n hn)).comp hscale hmap

lemma chainActualNormalized_break_odd {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) {i : ℕ} (hi : i < n) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    chainActualNormalized n (normalizedBreakTime D (exitTime (gChain n) 1) (2*i+1)) =
      pressureProfile (gChain n) (upperCritical D i) := by
  dsimp only
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamilyFull n hn T hT4 hTT
  have hE := pressureCurve_T_pos D Q
  unfold chainActualNormalized normalizedBreakTime
  rw [breakTime_odd D _ hi]
  field_simp [ne_of_gt hE]
  rfl

lemma chainActualNormalized_break_even {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) {i : ℕ} (hi : i < n) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    chainActualNormalized n (normalizedBreakTime D (exitTime (gChain n) 1) (2*i+2)) =
      pressureProfile (gChain n) (lowerCritical D i) := by
  dsimp only
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamilyFull n hn T hT4 hTT
  have hE := pressureCurve_T_pos D Q
  unfold chainActualNormalized normalizedBreakTime
  rw [breakTime_even D _ hi]
  field_simp [ne_of_gt hE]
  rfl

lemma chainActualNormalized_monotonicity {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    let breaks := normalizedBreakTime D (exitTime (gChain n) 1)
    (∀ k < 2*n+1, Even k →
      StrictMonoOn (chainActualNormalized n) (Icc (breaks k) (breaks (k+1)))) ∧
      (∀ k < 2*n+1, Odd k →
        StrictAntiOn (chainActualNormalized n) (Icc (breaks k) (breaks (k+1)))) := by
  dsimp only
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamilyFull n hn T hT4 hTT
  let E := exitTime (gChain n) 1
  have hE : 0 < E := pressureCurve_T_pos D Q
  have ⟨hmono0, hanti, hmonoNext, hmonoLast⟩ :=
    chain_actual_pressure_monotonicity hn hT4 hTT
  have hlast : n - 1 < n := by omega
  constructor
  · intro k hk heven
    by_cases hk0 : k = 0
    · subst k
      have h1 : normalizedBreakTime D E 1 = upperCritical D 0 / E := by
        unfold normalizedBreakTime
        rw [show (1 : ℕ) = 2*0+1 by norm_num, breakTime_odd D E hn]
      rw [normalizedBreakTime_zero D Q, h1]
      have hcomp := strictMonoOn_comp_mul (f := pressureProfile (gChain n)) hE hmono0
      change StrictMonoOn (fun x : ℝ => pressureProfile (gChain n) (x * E))
        (Icc 0 (upperCritical D 0 / E))
      simpa using hcomp
    · by_cases hk2n : k = 2*n
      · subst k
        have h1 : normalizedBreakTime D E (2*n) = lowerCritical D (n-1) / E := by
          unfold normalizedBreakTime
          rw [show 2*n = 2*(n-1)+2 by omega, breakTime_even D E hlast]
        rw [h1, normalizedBreakTime_last D Q]
        have hcomp := strictMonoOn_comp_mul (f := pressureProfile (gChain n)) hE hmonoLast
        change StrictMonoOn (fun x : ℝ => pressureProfile (gChain n) (x * E))
          (Icc (lowerCritical D (n-1) / E) (E / E)) at hcomp
        change StrictMonoOn (fun x : ℝ => pressureProfile (gChain n) (x * E))
          (Icc (lowerCritical D (n-1) / E) 1)
        simpa [div_self (ne_of_gt hE)] using hcomp
      · have hklt : k < 2*n := by omega
        have hmod : k % 2 = 0 := Nat.even_iff.mp heven
        let i := k/2 - 1
        have hk_eq : k = 2*i+2 := by dsimp [i]; omega
        have hkp1 : k+1 = 2*(i+1)+1 := by dsimp [i]; omega
        have hi : i < n := by dsimp [i]; omega
        have hi' : i+1 < n := by dsimp [i]; omega
        have h1 : normalizedBreakTime D E k = lowerCritical D i / E := by
          unfold normalizedBreakTime
          rw [hk_eq, breakTime_even D E hi]
        have h2 : normalizedBreakTime D E (k+1) = upperCritical D (i+1) / E := by
          unfold normalizedBreakTime
          rw [hkp1, breakTime_odd D E hi']
        rw [h1, h2]
        exact strictMonoOn_comp_mul hE (hmonoNext i hi')
  · intro k hk hodd
    have hmod : k % 2 = 1 := Nat.odd_iff.mp hodd
    let i := k/2
    have hk_eq : k = 2*i+1 := by dsimp [i]; omega
    have hkp1 : k+1 = 2*i+2 := by dsimp [i]; omega
    have hi : i < n := by dsimp [i]; omega
    have h1 : normalizedBreakTime D E k = upperCritical D i / E := by
      unfold normalizedBreakTime
      rw [hk_eq, breakTime_odd D E hi]
    have h2 : normalizedBreakTime D E (k+1) = lowerCritical D i / E := by
      unfold normalizedBreakTime
      rw [hkp1, breakTime_even D E hi]
    rw [h1, h2]
    exact strictAntiOn_comp_mul hE (hanti i hi)

theorem chainActualNormalized_extremumOrder {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    ExtremumOrder n (chainActualNormalized n)
      (normalizedBreakTime D (exitTime (gChain n) 1)) := by
  dsimp only
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamilyFull n hn T hT4 hTT
  let E := exitTime (gChain n) 1
  let P := pressureProfile (gChain n)
  let breaks := normalizedBreakTime D E
  have hE : 0 < E := pressureCurve_T_pos D Q
  have hlast : n - 1 < n := by omega
  have hheight := chain_actual_extrema_height_order hn hT4 hTT
  have hzero : chainActualNormalized n (breaks 0) = P 0 := by
    change chainActualNormalized n (normalizedBreakTime D E 0) = P 0
    rw [normalizedBreakTime_zero D Q]
    simp [chainActualNormalized, P]
  have hend : chainActualNormalized n (breaks (2*n+1)) = P E := by
    change chainActualNormalized n (normalizedBreakTime D E (2*n+1)) = P E
    rw [normalizedBreakTime_last D Q]
    simp [chainActualNormalized, P, E]
  have hpeak : ∀ i, i < n →
      peakValue (chainActualNormalized n) breaks i = P (upperCritical D i) := by
    intro i hi
    exact chainActualNormalized_break_odd hn hT4 hTT hi
  have hvalley : ∀ i, i < n →
      valleyValue (chainActualNormalized n) breaks i = P (lowerCritical D i) := by
    intro i hi
    exact chainActualNormalized_break_even hn hT4 hTT hi
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hzero, hend]
    exact lt_trans (hheight.1 0 hn).2 (hheight.2.2 0 hn).2
  · intro i hi
    rw [hvalley i (Finset.mem_range.mp hi), hzero]
    exact (hheight.1 i (Finset.mem_range.mp hi)).1
  · intro i hi
    rw [hpeak i (Finset.mem_range.mp hi), hzero]
    exact (hheight.1 i (Finset.mem_range.mp hi)).2
  · rw [show 2*n = 2*(n-1)+2 by omega]
    change 0 < valleyValue (chainActualNormalized n) breaks (n-1)
    rw [hvalley (n-1) hlast]
    exact (hheight.2.2 (n-1) hlast).1
  · intro i j hi hj hij
    rw [hvalley j (Finset.mem_range.mp hj), hvalley i (Finset.mem_range.mp hi)]
    exact (hheight.2.1 i j hij (Finset.mem_range.mp hj)).2
  · intro i j hi hj hij
    rw [hpeak i (Finset.mem_range.mp hi), hpeak j (Finset.mem_range.mp hj)]
    exact (hheight.2.1 i j hij (Finset.mem_range.mp hj)).1
  · intro i hi
    rw [hpeak i (Finset.mem_range.mp hi), hend]
    exact (hheight.2.2 i (Finset.mem_range.mp hi)).2

/-- 定理 3.3 的真实出口压力版本，计数整个物理停留时间开区间。 -/
theorem chain_actual_pressure_rootCount_formula {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) (p : ℝ) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    let P := pressureProfile (gChain n)
    Set.ncard {x ∈ Ioo (0 : ℝ) 1 | chainActualNormalized n x = p} =
      indicator (P 0 < p ∧ p < P (exitTime (gChain n) 1)) +
        ∑ i ∈ Finset.range n,
          (indicator (P (lowerCritical D i) < p ∧ p < P (upperCritical D i)) +
            indicator (P (lowerCritical D i) ≤ p ∧ p ≤ P (upperCritical D i))) := by
  dsimp only
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamilyFull n hn T hT4 hTT
  let E := exitTime (gChain n) 1
  have h := theorem_3_3_abstract n (chainActualNormalized n) (normalizedBreakTime D E) p
    (normalizedBreakTime_strictMono D Q)
    (normalizedBreakTime_zero D Q)
    (normalizedBreakTime_last D Q)
    (chainActualNormalized_continuousOn hn)
    (chainActualNormalized_monotonicity hn hT4 hTT).1
    (chainActualNormalized_monotonicity hn hT4 hTT).2
    (chainActualNormalized_extremumOrder hn hT4 hTT)
  rw [h, normalizedBreakTime_zero D Q, normalizedBreakTime_last D Q]
  simp only [chainActualNormalized, zero_mul, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show valleyValue (chainActualNormalized n) (normalizedBreakTime D E) i =
      pressureProfile (gChain n) (lowerCritical D i) from
      chainActualNormalized_break_even hn hT4 hTT hi']
  rw [show peakValue (chainActualNormalized n) (normalizedBreakTime D E) i =
      pressureProfile (gChain n) (upperCritical D i) from
      chainActualNormalized_break_odd hn hT4 hTT hi']

/-- 归一化停留时间水平集映到真实激波位置水平集。 -/
theorem chain_actual_shockLevelSet_eq_image {n : ℕ} (hn : 0 < n) (p : ℝ) :
    (fun x : ℝ => shockFromTime (gChain n) (x * exitTime (gChain n) 1)) ''
      {x ∈ Ioo (0 : ℝ) 1 | chainActualNormalized n x = p} =
        {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (gChain n) s = p} := by
  let g := gChain n
  let E := exitTime g 1
  let S : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | chainActualNormalized n x = p}
  have hg : HeatBudget g := gChain_heatBudget n hn
  have hE : 0 < E := by
    have h := one_fifty_lt_exitTime_one n hn
    dsimp [E, g]
    linarith
  have htime : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → x * E ∈ Ioo 0 E := by
    intro x hx
    exact ⟨mul_pos hx.1 hE, by nlinarith [hx.2, hE]⟩
  change (fun x : ℝ => shockFromTime g (x * E)) '' S =
    {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure g s = p}
  ext s
  constructor
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    exact ⟨shockFromTime_mem_Ioo hg (htime hx), hp⟩
  · rintro ⟨hs, hp⟩
    have hscc : s ∈ Icc (1 : ℝ) R := ⟨hs.1.le, hs.2.le⟩
    have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, one_lt_R.le⟩
    have ht : exitTime g s ∈ Ioo 0 E :=
      ⟨exitTime_pos_of_mem_Ioo hs hg, (exitTime_strictAntiOn hg) h1 hscc hs.1⟩
    have hx : exitTime g s / E ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos ht.1 hE, (div_lt_one hE).mpr ht.2⟩
    have hmul : exitTime g s / E * E = exitTime g s := div_mul_cancel₀ _ (ne_of_gt hE)
    refine ⟨exitTime g s / E, ⟨hx, ?_⟩, ?_⟩
    · change outletPressure g (shockFromTime g (exitTime g s / E * E)) = p
      rw [hmul, shockFromTime_exitTime hg hscc]
      exact hp
    · dsimp only
      rw [hmul, shockFromTime_exitTime hg hscc]

/-- 归一化停留时间与真实激波位置之间的水平集一一对应。 -/
theorem chain_actual_shockLevelSet_ncard {n : ℕ} (hn : 0 < n) (p : ℝ) :
    Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (gChain n) s = p} =
      Set.ncard {x ∈ Ioo (0 : ℝ) 1 | chainActualNormalized n x = p} := by
  let g := gChain n
  let E := exitTime g 1
  let S : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | chainActualNormalized n x = p}
  have hg : HeatBudget g := gChain_heatBudget n hn
  have hE : 0 < E := by
    have h := one_fifty_lt_exitTime_one n hn
    dsimp [E, g]
    linarith
  have htime : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → x * E ∈ Ioo 0 E := by
    intro x hx
    exact ⟨mul_pos hx.1 hE, by nlinarith [hx.2, hE]⟩
  have himage := chain_actual_shockLevelSet_eq_image hn p
  have hinj : InjOn (fun x : ℝ => shockFromTime g (x * E)) S := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hxE := htime hx.1
    have hyE := htime hy.1
    have hx' := exitTime_shockFromTime hg ⟨hxE.1.le, hxE.2.le⟩
    have hy' := exitTime_shockFromTime hg ⟨hyE.1.le, hyE.2.le⟩
    have heq : x * E = y * E := by rw [← hx', ← hy', hxy]
    exact mul_right_cancel₀ (ne_of_gt hE) heq
  rw [← himage, hinj.ncard_image]

/-- 真实网络的每个压力水平集都是有限集，包括零解情形。 -/
theorem chain_network_shockLevelSet_finite {n : ℕ} (hn : 0 < n) (p : ℝ) :
    {s | s ∈ Ioo (1 : ℝ) R ∧
      outletPressure (networkG (chainNetwork n hn)) s = p}.Finite := by
  have hfourE := four_mul_twoStepTime_lt_exitTime_one n hn
  let T : ℝ := (4 * twoStepTime n (n - 1) + exitTime (gChain n) 1) / 2
  have hT4 : 4 * twoStepTime n (n - 1) < T := by dsimp [T]; linarith
  have hTT : T < exitTime (gChain n) 1 := by dsimp [T]; linarith
  let D := extremumDataNoFamily n hn T hT4 hTT
  let Q := pressureCurveNoFamilyFull n hn T hT4 hTT
  let breaks := normalizedBreakTime D (exitTime (gChain n) 1)
  have h0 : breaks 0 = 0 := normalizedBreakTime_zero D Q
  have h1 : breaks (2*n+1) = 1 := normalizedBreakTime_last D Q
  have hcont : ContinuousOn (chainActualNormalized n) (Icc (breaks 0) (breaks (2*n+1))) := by
    rw [h0, h1]
    exact chainActualNormalized_continuousOn hn
  have hmono := chainActualNormalized_monotonicity hn hT4 hTT
  have hfinite := rootCount_chain_finite (2*n+1) (chainActualNormalized n) breaks p
    (normalizedBreakTime_strictMono D Q) hcont hmono.1 hmono.2
  have hfinite' : {x ∈ Ioo (0 : ℝ) 1 | chainActualNormalized n x = p}.Finite := by
    simpa only [h0, h1] using hfinite
  rw [chainNetwork_heat_eq_gChain, ← chain_actual_shockLevelSet_eq_image hn p]
  exact hfinite'.image _

/-- 定理 3.3 的真实网络及真实激波位置计数公式。 -/
theorem chain_network_shock_rootCount_formula {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) (p : ℝ) :
    let D := extremumDataNoFamily n hn T hT4 hTT
    let P := pressureProfile (gChain n)
    Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧
        outletPressure (networkG (chainNetwork n hn)) s = p} =
      indicator (P 0 < p ∧ p < P (exitTime (gChain n) 1)) +
        ∑ i ∈ Finset.range n,
          (indicator (P (lowerCritical D i) < p ∧ p < P (upperCritical D i)) +
            indicator (P (lowerCritical D i) ≤ p ∧ p ≤ P (upperCritical D i))) := by
  rw [chainNetwork_heat_eq_gChain, chain_actual_shockLevelSet_ncard hn]
  exact chain_actual_pressure_rootCount_formula hn hT4 hTT p

/-- 任意 `n` 的真实两步链网络在正背压开区间上实现全部 `0,…,2n+1` 解数。 -/
theorem chain_network_all_shockCounts {n : ℕ} (hn : 0 < n) :
    ∀ k ∈ Finset.range (2*n+2), ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      ∀ p ∈ Ioo a b,
        Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧
          outletPressure (networkG (chainNetwork n hn)) s = p} = k := by
  have hfourE := four_mul_twoStepTime_lt_exitTime_one n hn
  let T : ℝ := (4 * twoStepTime n (n - 1) + exitTime (gChain n) 1) / 2
  have hT4 : 4 * twoStepTime n (n - 1) < T := by dsimp [T]; linarith
  have hTT : T < exitTime (gChain n) 1 := by dsimp [T]; linarith
  let D := extremumDataNoFamily n hn T hT4 hTT
  let P := pressureProfile (gChain n)
  let V : ℕ → ℝ := fun i => P (lowerCritical D i)
  let U : ℕ → ℝ := fun i => P (upperCritical D i)
  let N : ℝ → ℕ := fun p => Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧
    outletPressure (networkG (chainNetwork n hn)) s = p}
  have hcount : ∀ p, N p =
      indicator (P 0 < p ∧ p < P (exitTime (gChain n) 1)) +
        ∑ i ∈ Finset.range n,
          (indicator (V i < p ∧ p < U i) + indicator (V i ≤ p ∧ p ≤ U i)) := by
    intro p
    exact chain_network_shock_rootCount_formula hn hT4 hTT p
  have hheight := chain_actual_extrema_height_order hn hT4 hTT
  have hlast : n - 1 < n := by omega
  exact rootCounts_realized_of_height_order hn V U (P 0) (P (exitTime (gChain n) 1)) N
    hcount
    (fun i hi => (hheight.1 i hi).1)
    (fun i hi => (hheight.1 i hi).2)
    (fun i j hij hj => (hheight.2.1 i j hij hj).2)
    (fun i j hij hj => (hheight.2.1 i j hij hj).1)
    (hheight.2.2 (n-1) hlast).1
    (hheight.2.2 (n-1) hlast).2

private lemma chainRate_nonzero_advance {n : ℕ} {i j : Fin (2*n+1)}
    (h : chainRate n i j ≠ 0) :
    (i.val < n ∧ j.val = n + i.val) ∨
      (n ≤ i.val ∧ i.val < 2*n ∧ j.val = 2*n) := by
  by_cases hi : i.val < n
  · by_cases hj : j.val = n + i.val
    · exact Or.inl ⟨hi, hj⟩
    · simp [chainRate, hi, hj] at h
  · by_cases hi2 : i.val < 2*n
    · by_cases hj : j.val = 2*n
      · exact Or.inr ⟨by omega, hi2, hj⟩
      · simp [chainRate, hi, hi2, hj] at h
    · simp [chainRate, hi, hi2] at h

/-- 构造网络恰有长度二的反应路径，且没有长度三的路径。 -/
theorem chainNetwork_depthTwo (n : ℕ) (hn : 0 < n) :
    IsDepthTwoNetwork (chainNetwork n hn) := by
  constructor
  · intro i j k l
    change chainRate n i j * chainRate n j k * chainRate n k l = 0
    by_cases h1 : chainRate n i j = 0
    · simp [h1]
    by_cases h2 : chainRate n j k = 0
    · simp [h2]
    have hfirst := chainRate_nonzero_advance h1
    have hsecond := chainRate_nonzero_advance h2
    have hk : k.val = 2*n := by
      rcases hfirst with ⟨hi, hj⟩ | ⟨hi, hi2, hj⟩ <;>
        rcases hsecond with ⟨hj', hk⟩ | ⟨hj', hj2, hk⟩ <;> omega
    have hk' : k = chainIndexC n := Fin.ext hk
    rw [hk', chainRate_from_C, mul_zero]
  · intro hdepth
    let i : Fin n := ⟨0, hn⟩
    have ht : 0 < twoStepTime n i.val := twoStepTime_pos hn i.isLt
    have hA : 0 < (chainNetwork n hn).rate (chainIndexA i) (chainIndexB i) := by
      change 0 < chainRate n (chainIndexA i) (chainIndexB i)
      rw [chainRate_from_A]
      simp
      positivity
    have hB : 0 < (chainNetwork n hn).rate (chainIndexB i) (chainIndexC n) := by
      change 0 < chainRate n (chainIndexB i) (chainIndexC n)
      rw [chainRate_to_C_of_B]
      positivity
    have hzero := hdepth (chainIndexA i) (chainIndexB i) (chainIndexC n)
    exact (ne_of_gt (mul_pos hA hB)) hzero

/-- 构造网络存在从正入口出发的两步路径，而不存在三步路径。 -/
theorem chainNetwork_inletDepthTwo (n : ℕ) (hn : 0 < n) :
    IsInletDepthTwoNetwork (chainNetwork n hn) := by
  constructor
  · exact (chainNetwork_depthTwo n hn).1.inlet
  · intro hdepth
    let i : Fin n := ⟨0, hn⟩
    have ht : 0 < twoStepTime n i.val := twoStepTime_pos hn i.isLt
    have hden : 0 < ∑ j ∈ Finset.range n, twoStepTime n j := by
      rw [sum_twoStepTime hn]
      have hδ := delta_pos hn
      positivity
    have hinlet : 0 < (chainNetwork n hn).inlet (chainIndexA i) := by
      change 0 < chainInlet n (chainIndexA i)
      unfold chainInlet
      have hia : (chainIndexA i).val < n := i.isLt
      rw [dite_eq_left hia]
      unfold weight
      exact div_pos ht hden
    have hA : 0 < (chainNetwork n hn).rate (chainIndexA i) (chainIndexB i) := by
      change 0 < chainRate n (chainIndexA i) (chainIndexB i)
      rw [chainRate_from_A]
      simp
      positivity
    have hB : 0 < (chainNetwork n hn).rate (chainIndexB i) (chainIndexC n) := by
      change 0 < chainRate n (chainIndexB i) (chainIndexC n)
      rw [chainRate_to_C_of_B]
      positivity
    exact (ne_of_gt (mul_pos (mul_pos hinlet hA) hB))
      (hdepth (chainIndexA i) (chainIndexB i) (chainIndexC n))

theorem chainNetwork_totalHeat_le (n : ℕ) (hn : 0 < n) :
    networkTotalHeat (chainNetwork n hn) ≤ 2 / 5 := by
  apply (networkG_heatBudget_iff (chainNetwork n hn)).1
  rw [chainNetwork_heat_eq_gChain]
  exact gChain_heatBudget n hn

/-- 每个自然数都是满足热预算的深度二真实网络在某个正背压下的激波解数。 -/
theorem depthTwo_realizes_any_shockCount (k : ℕ) :
    ∃ (N : ℕ) (net : LinearNetwork N) (p : ℝ),
      IsDepthTwoNetwork net ∧ networkTotalHeat net ≤ 2 / 5 ∧ 0 < p ∧
        {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p}.Finite ∧
        Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p} = k := by
  let n := k + 1
  have hn : 0 < n := by dsimp [n]; omega
  have hk : k ∈ Finset.range (2*n+2) := Finset.mem_range.mpr (by dsimp [n]; omega)
  obtain ⟨a, b, ha, hab, hcount⟩ := chain_network_all_shockCounts hn k hk
  let p : ℝ := (a + b) / 2
  have hp : p ∈ Ioo a b := by dsimp [p]; constructor <;> linarith
  have hppos : 0 < p := lt_of_le_of_lt ha hp.1
  exact ⟨2*n+1, chainNetwork n hn, p, chainNetwork_depthTwo n hn,
    chainNetwork_totalHeat_le n hn, hppos, chain_network_shockLevelSet_finite hn p,
    hcount p hp⟩

/-- 按入口可达深度计，深度二网络实现任意自然数个真实激波解。 -/
theorem inletDepthTwo_realizes_any_shockCount (k : ℕ) :
    ∃ (N : ℕ) (net : LinearNetwork N) (p : ℝ),
      IsInletDepthTwoNetwork net ∧ networkTotalHeat net ≤ 2 / 5 ∧ 0 < p ∧
        {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p}.Finite ∧
        Set.ncard {s | s ∈ Ioo (1 : ℝ) R ∧ outletPressure (networkG net) s = p} = k := by
  let n := k + 1
  have hn : 0 < n := by dsimp [n]; omega
  have hk : k ∈ Finset.range (2*n+2) := Finset.mem_range.mpr (by dsimp [n]; omega)
  obtain ⟨a, b, ha, hab, hcount⟩ := chain_network_all_shockCounts hn k hk
  let p : ℝ := (a + b) / 2
  have hp : p ∈ Ioo a b := by dsimp [p]; constructor <;> linarith
  exact ⟨2*n+1, chainNetwork n hn, p, chainNetwork_inletDepthTwo n hn,
    chainNetwork_totalHeat_le n hn, lt_of_le_of_lt ha hp.1,
    chain_network_shockLevelSet_finite hn p, hcount p hp⟩

end TransonicReaction
