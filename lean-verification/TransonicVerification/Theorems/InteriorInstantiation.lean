import TransonicVerification.Theorems.GammaContinuity
import TransonicVerification.Theorems.GammaEstimates
import TransonicVerification.Model.ShortTimeSecondVariation
import TransonicVerification.Construction.PeakEstimates

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# 内区间截断实例化：不依赖出口阈值端点连续性的真实极值实例

`ActualInstantiation.lean` 的实例化需要 `actualGammaFun` 在整个闭区间
`[0, exitTime (gChain n) 1]` 上连续，特别是两个端点的单侧连续性。本文件绕开
该端点问题：把 `actualGammaFun` 截断到内部区间 `[t0,T]` 并常值延拓，得到连续
函数 `gammaExt`。所有交点都落在 `(t0,T)` 内，因此截断函数的短时值界、全局
下界以及交点导数界全部由已证明的内点结论无条件给出。
-/

noncomputable section

open Real Set Filter MeasureTheory
open scoped Interval Topology BigOperators Classical

namespace TransonicReaction

/-! ## 内部区间与截断阈值 -/

/-- 内部截断的左端点远小于首个时间尺度，以保留极值高度估计的余量。 -/
noncomputable def interiorStart (n : ℕ) : ℝ :=
  (1 / 10000 : ℝ) * twoStepTime n 0

lemma interiorStart_pos (n : ℕ) (hn : 0 < n) : 0 < interiorStart n := by
  unfold interiorStart
  exact mul_pos (by norm_num) (twoStepTime_pos hn hn)

lemma interiorStart_le_one_tenth (n : ℕ) (hn : 0 < n) :
    interiorStart n ≤ (1 / 10 : ℝ) * twoStepTime n 0 := by
  unfold interiorStart
  have h := (twoStepTime_pos hn hn).le
  nlinarith

lemma interiorStart_lt_one_twohundred (n : ℕ) (hn : 0 < n) :
    interiorStart n < (1 / 2000 : ℝ) := by
  have h := twoStepTime_lt_one_twohundred hn hn
  unfold interiorStart
  norm_num at h ⊢
  linarith

lemma interiorStart_le_one_fifty (n : ℕ) (hn : 0 < n) :
    interiorStart n ≤ (1 / 50 : ℝ) := by
  have h := interiorStart_lt_one_twohundred n hn
  norm_num at h ⊢
  linarith

lemma interiorStart_lt_one_fifty (n : ℕ) (hn : 0 < n) :
    interiorStart n < (1 / 50 : ℝ) := by
  have h := interiorStart_lt_one_twohundred n hn
  norm_num at h ⊢
  linarith

/-- `t₀ ≤ 4 t_{n-1}`，故任何地平线 `T > 4 t_{n-1}` 都在 `t₀` 右侧。 -/
lemma interiorStart_le_four_last (n : ℕ) (hn : 0 < n) :
    interiorStart n ≤ 4 * twoStepTime n (n - 1) := by
  have hlast : n - 1 < n := by omega
  have hle : twoStepTime n 0 ≤ twoStepTime n (n - 1) := twoStepTime_le_last hn hn
  have hpos : 0 < twoStepTime n (n - 1) := twoStepTime_pos hn hlast
  unfold interiorStart
  nlinarith

lemma interiorStart_lt_exitTime (n : ℕ) (hn : 0 < n) :
    interiorStart n < exitTime (gChain n) 1 := by
  have h1 := interiorStart_lt_one_fifty n hn
  have h2 := one_fifty_lt_exitTime_one n hn
  linarith

/-- 把时间夹到 `[interiorStart n, T]`。 -/
noncomputable def gammaExtClamp (n : ℕ) (T : ℝ) (t : ℝ) : ℝ :=
  max (interiorStart n) (min t T)

/-- 在 `[interiorStart n, T]` 上截断的实际出口阈值，区间外常值延拓。 -/
noncomputable def gammaExt (n : ℕ) (T : ℝ) (t : ℝ) : ℝ :=
  actualGammaFun n (gammaExtClamp n T t)

lemma gammaExtClamp_mem_Ioo (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hstartT : interiorStart n ≤ T) (hTT : T < exitTime (gChain n) 1) (t : ℝ) :
    gammaExtClamp n T t ∈ Ioo (0 : ℝ) (exitTime (gChain n) 1) := by
  have hs : 0 < interiorStart n := interiorStart_pos n hn
  constructor
  · exact lt_of_lt_of_le hs (le_max_left _ _)
  · have hle : gammaExtClamp n T t ≤ T := by
      unfold gammaExtClamp
      exact max_le hstartT (min_le_right _ _)
    exact lt_of_le_of_lt hle hTT

lemma gammaExt_continuous (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hstartT : interiorStart n ≤ T) (hTT : T < exitTime (gChain n) 1) :
    Continuous (gammaExt n T) := by
  have hclamp : Continuous (gammaExtClamp n T) := by
    unfold gammaExtClamp
    fun_prop
  have hmap : MapsTo (gammaExtClamp n T) univ (Ioo (0 : ℝ) (exitTime (gChain n) 1)) :=
    fun t _ => gammaExtClamp_mem_Ioo n hn hstartT hTT t
  have hcomp : ContinuousOn
      (fun t => actualGammaFun n (gammaExtClamp n T t)) univ :=
    (actualGammaFun_continuousOn_Ioo n hn).comp hclamp.continuousOn hmap
  change Continuous (fun t => actualGammaFun n (gammaExtClamp n T t))
  exact continuousOn_univ.mp hcomp

lemma gammaExt_gt (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hstartT : interiorStart n ≤ T) (hTT : T < exitTime (gChain n) 1) (t : ℝ) :
    (15 : ℝ) / 2 < gammaExt n T t := by
  have hclamp := gammaExtClamp_mem_Ioo n hn hstartT hTT t
  have h := actualGammaFun_gt_interior hn hclamp.1 hclamp.2
  unfold gammaExt
  linarith

lemma gammaExt_eq_actualGammaFun_of_mem (n : ℕ) {T t : ℝ}
    (ht0 : interiorStart n ≤ t) (htT : t ≤ T) :
    gammaExt n T t = actualGammaFun n t := by
  unfold gammaExt gammaExtClamp
  rw [min_eq_left htT, max_eq_right ht0]

lemma gammaExt_eq_actualGammaFun_start (n : ℕ) {T t : ℝ}
    (hstartT : interiorStart n ≤ T) (ht : t ≤ interiorStart n) :
    gammaExt n T t = actualGammaFun n (interiorStart n) := by
  unfold gammaExt gammaExtClamp
  have hmin : min t T = t := min_eq_left (le_trans ht hstartT)
  rw [hmin, max_eq_left ht]

lemma gammaExt_short_bounds (n : ℕ) (hn : 0 < n) (T : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 50)) :
    (10 : ℝ) < gammaExt n T t ∧ gammaExt n T t < (153 : ℝ) / 10 := by
  let c : ℝ := gammaExtClamp n T t
  have hc0 : 0 < c := by
    dsimp [c, gammaExtClamp]
    exact lt_of_lt_of_le (interiorStart_pos n hn) (le_max_left _ _)
  have hcShort : c ≤ (1 / 50 : ℝ) := by
    dsimp [c, gammaExtClamp]
    exact max_le (interiorStart_le_one_fifty n hn) (le_trans (min_le_left _ _) ht.2)
  have hcExit : c < exitTime (gChain n) 1 :=
    lt_of_le_of_lt hcShort (one_fifty_lt_exitTime_one n hn)
  have h := actualGammaFun_short_interior hn hc0 hcShort hcExit
  unfold gammaExt
  dsimp [c] at h ⊢
  constructor <;> linarith

lemma gammaExt_root_mem_Ioo (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) {t : ℝ}
    (hroot : gChain n t = gammaExt n T t) :
    t ∈ Ioo (interiorStart n) T := by
  have hstartT : interiorStart n ≤ T := by
    have h := interiorStart_le_four_last n hn
    linarith
  have hGgt := gammaExt_gt n hn hstartT hTT t
  have htpos : 0 < t := by
    by_contra hnot
    have ht0 : t ≤ 0 := le_of_not_gt hnot
    have hg := gChain_le_one_tenth_of_nonpos n hn ht0
    linarith [hroot, hg, hGgt]
  have htstart : interiorStart n < t := by
    by_contra hnot
    have hle : t ≤ interiorStart n := le_of_not_gt hnot
    have hg := gChain_lt_ten_before_first hn (le_of_lt htpos)
      (hle.trans (interiorStart_le_one_tenth n hn))
    have hG10 : (10 : ℝ) < gammaExt n T t := by
      have hEq := gammaExt_eq_actualGammaFun_start n hstartT hle
      have hS := actualGammaFun_short_interior hn (interiorStart_pos n hn)
        (interiorStart_le_one_fifty n hn) (interiorStart_lt_exitTime n hn)
      rw [hEq]
      linarith [hS.1]
    linarith [hroot, hg, hG10]
  have htT : t < T := by
    by_contra hnot
    have hTle : T ≤ t := le_of_not_gt hnot
    have htail : 4 * twoStepTime n (n - 1) ≤ t := by linarith
    have hg := gChain_lt_seven_point_five_after_last hn htail
    linarith [hroot, hg, hGgt]
  exact ⟨htstart, htT⟩

/-! ## 内点交点处的导数界 -/

/-- 短时内点交点处，`actualGammaFun` 的导数在 `(0,90)` 内。 -/
lemma actualGammaFun_deriv_at_root_of_short (n : ℕ) (hn : 0 < n) {t : ℝ}
    (htpos : 0 < t) (htshort : t < (1 / 50 : ℝ))
    (htT : t < exitTime (gChain n) 1)
    (hroot : gChain n t = actualGammaFun n t) :
    HasDerivAt (actualGammaFun n) (deriv (actualGammaFun n) t) t ∧
      (0 : ℝ) < deriv (actualGammaFun n) t ∧ deriv (actualGammaFun n) t < 90 := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  have htIoo : t ∈ Ioo 0 (exitTime (gChain n) 1) := ⟨htpos, htT⟩
  have htIcc : t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1) :=
    ⟨le_of_lt htpos, le_of_lt htT⟩
  set s0 : ℝ := shockFromTime (gChain n) t with hs0def
  have hs0 : s0 ∈ Ioo (1 : ℝ) R := shockFromTime_mem_Ioo hg htIoo
  have htime : exitTime (gChain n) s0 = t :=
    exitTime_shockFromTime hg ⟨le_of_lt htpos, le_of_lt htT⟩
  have hD : ExitGammaData (gChain n) s0 (exitTime (gChain n) s0)
      (exitR (gChain n) s0) (exitJ (gChain n) s0)
      (exitParamEta (gChain n) s0) (exitParamB (gChain n) s0)
      (secondVariationE (gChain n) s0) :=
    actual_exitGammaData (g := gChain n) (s0 := s0) hs0 hg
  have hroot' : gChain n (exitTime (gChain n) s0) = exitGamma (gChain n) s0 := by
    rw [htime]
    have hfun : exitGamma (gChain n) s0 = actualGammaFun n t := by
      unfold actualGammaFun
      dsimp [s0]
    rw [hfun]
    exact hroot
  have hEs : |secondVariationE (gChain n) s0 (exitTime (gChain n) s0)| < 3 :=
    shortTime_secondVariationE_abs_lt_three (g := gChain n) hg hs0
      (by rw [htime]; exact htshort.le)
  have hb := ExitGammaData.shortTime_exitGamma_bounds hD
    (T := exitTime (gChain n) s0)
    (by rw [htime]; exact htshort.le) hEs hroot'
  have hb' := hb
  rw [htime] at hb'
  have hb1 : HasDerivAt (actualGammaFun n)
      (gammaRate (Hfun (gChain n) t)
        (uSmall (exitJ (gChain n) s0 t) (Hfun (gChain n) t))
        (exitF (gChain n) s0) (exitBeta (gChain n) s0)
        (varL (exitR (gChain n) s0 t) (exitJ (gChain n) s0 t)
          (Hfun (gChain n) t)
          (exitParamB (gChain n) s0 t / exitParamEta (gChain n) s0 t))
        (secondVariationE (gChain n) s0 t)) t := by
    exact hb'.1
  have hd : HasDerivAt (actualGammaFun n) (deriv (actualGammaFun n) t) t := by
    rw [hb1.deriv]
    exact hb1
  have hlo : (0 : ℝ) < deriv (actualGammaFun n) t := by
    simpa [hb1.deriv] using hb'.2.1
  have hhi : deriv (actualGammaFun n) t < 90 := by
    simpa [hb1.deriv] using hb'.2.2
  exact ⟨hd, hlo, hhi⟩

lemma gammaExt_deriv_at_root (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) {t : ℝ}
    (hroot : gChain n t = gammaExt n T t) :
    HasDerivAt (gammaExt n T) (deriv (gammaExt n T) t) t ∧
      (0 : ℝ) < deriv (gammaExt n T) t ∧ deriv (gammaExt n T) t < 90 := by
  have hstartT : interiorStart n ≤ T := by
    have h := interiorStart_le_four_last n hn
    linarith
  have hmem := gammaExt_root_mem_Ioo n hn hT4 hTT hroot
  have htpos : 0 < t := lt_trans (interiorStart_pos n hn) hmem.1
  have htT : t < exitTime (gChain n) 1 := lt_trans hmem.2 hTT
  have htShort : t < (1 / 50 : ℝ) := by
    by_contra hnot
    have hge : (1 / 50 : ℝ) ≤ t := le_of_not_gt hnot
    have hlast : n - 1 < n := by omega
    have h4 := four_mul_twoStepTime_lt_one_fifty hn hlast
    have htail : 4 * twoStepTime n (n - 1) ≤ t := by linarith
    have hg := gChain_lt_seven_point_five_after_last hn htail
    have hG := gammaExt_gt n hn hstartT hTT t
    linarith
  have hval : gammaExt n T t = actualGammaFun n t :=
    gammaExt_eq_actualGammaFun_of_mem n hmem.1.le hmem.2.le
  have hrootA : gChain n t = actualGammaFun n t := by
    rw [← hval]
    exact hroot
  have hA := actualGammaFun_deriv_at_root_of_short n hn htpos htShort htT hrootA
  have hEq : gammaExt n T =ᶠ[𝓝 t] actualGammaFun n := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
    exact gammaExt_eq_actualGammaFun_of_mem n hx.1.le hx.2.le
  have hd : HasDerivAt (gammaExt n T) (deriv (actualGammaFun n) t) t :=
    hA.1.congr_of_eventuallyEq hEq
  have hd' : HasDerivAt (gammaExt n T) (deriv (gammaExt n T) t) t := by
    rw [hd.deriv]
    exact hd
  exact ⟨hd', by simpa [hd.deriv] using hA.2.1, by simpa [hd.deriv] using hA.2.2⟩

/-! ## 无家族 `ExtremumData` -/

noncomputable def extremumDataNoFamily (n : ℕ) (hn : 0 < n) (T : ℝ)
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) : ExtremumData n where
  hn := hn
  Gamma := gammaExt n T
  Gamma_continuous := by
    have hstartT : interiorStart n ≤ T := by
      have h := interiorStart_le_four_last n hn
      linarith
    exact gammaExt_continuous n hn hstartT hTT
  Gamma_short_gt := by
    intro t ht
    exact (gammaExt_short_bounds n hn T ht).1
  Gamma_short_lt := by
    intro t ht
    exact (gammaExt_short_bounds n hn T ht).2
  Gamma_gt := by
    intro t
    have hstartT : interiorStart n ≤ T := by
      have h := interiorStart_le_four_last n hn
      linarith
    exact gammaExt_gt n hn hstartT hTT t
  Gamma_deriv_at_root := by
    intro t hroot
    exact gammaExt_deriv_at_root n hn hT4 hTT hroot

/-! ## 无量纲积分压力与 `PressureCurve` -/

/-- 截断阈值对应的压力导数被积函数，`a` 使用无条件的全局延拓。 -/
noncomputable def pressureExtIntegrand (n : ℕ) (T : ℝ) (u : ℝ) : ℝ :=
  actualAHorizon n u * (gammaExt n T u - gChain n u)

/-- 由截断阈值定义的积分压力。 -/
noncomputable def pressureExt (n : ℕ) (T : ℝ) (t : ℝ) : ℝ :=
  P_f + ∫ u in (0 : ℝ)..t, pressureExtIntegrand n T u

lemma pressureExtIntegrand_continuous (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hstartT : interiorStart n ≤ T) (hTT : T < exitTime (gChain n) 1) :
    Continuous (pressureExtIntegrand n T) := by
  unfold pressureExtIntegrand
  exact (actualAHorizon_continuous n hn).mul
    ((gammaExt_continuous n hn hstartT hTT).sub (gChain_continuous n hn))

lemma pressureExt_hasDerivAt (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hstartT : interiorStart n ≤ T) (hTT : T < exitTime (gChain n) 1) (t : ℝ) :
    HasDerivAt (pressureExt n T) (pressureExtIntegrand n T t) t := by
  have hf : Continuous (pressureExtIntegrand n T) :=
    pressureExtIntegrand_continuous n hn hstartT hTT
  have hint : IntervalIntegrable (pressureExtIntegrand n T) volume (0 : ℝ) t :=
    hf.intervalIntegrable 0 t
  have hmeas : StronglyMeasurableAtFilter (pressureExtIntegrand n T) (𝓝 t) volume :=
    hf.stronglyMeasurableAtFilter volume (𝓝 t)
  have h := intervalIntegral.integral_hasDerivAt_right
    (f := pressureExtIntegrand n T) (a := (0 : ℝ)) (b := t) hint hmeas hf.continuousAt
  have hconst := (hasDerivAt_const t P_f).add h
  convert hconst using 1
  · ext x
    simp [pressureExt]
  · ring

lemma pressureExt_continuous (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hstartT : interiorStart n ≤ T) (hTT : T < exitTime (gChain n) 1) :
    Continuous (pressureExt n T) :=
  continuous_iff_continuousAt.mpr
    (fun t => (pressureExt_hasDerivAt n hn hstartT hTT t).continuousAt)

lemma pressureExt_zero (n : ℕ) (T : ℝ) : pressureExt n T 0 = P_f := by
  simp [pressureExt]

lemma pressureExt_hasDerivAt_of_mem (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hstartT : interiorStart n ≤ T) (hTT : T < exitTime (gChain n) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (pressureExt n T)
      (actualA n t * (gammaExt n T t - gChain n t)) t := by
  have hd := pressureExt_hasDerivAt n hn hstartT hTT t
  have hsub : t ∈ Icc (0 : ℝ) (exitTime (gChain n) 1) :=
    ⟨ht.1, le_of_lt (lt_of_le_of_lt ht.2 hTT)⟩
  have hAeq : actualAHorizon n t = actualA n t := by
    unfold actualAHorizon
    rw [exitClamp_eq_of_mem hsub]
  refine hd.congr_deriv ?_
  unfold pressureExtIntegrand
  rw [hAeq]

lemma pressureProfile_hasDerivAt_actualA (n : ℕ) (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Ioo 0 (exitTime (gChain n) 1)) :
    HasDerivAt (pressureProfile (gChain n))
      (actualA n t * (actualGammaFun n t - gChain n t)) t := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  have h := pressureProfile_hasDerivAt hg ht
  refine h.congr_deriv ?_
  unfold actualA actualGammaFun
  rfl

noncomputable def pressureCurveNoFamily (n : ℕ) (hn : 0 < n) (T : ℝ)
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    PressureCurve (extremumDataNoFamily n hn T hT4 hTT) T where
  P := pressureExt n T
  a := actualA n
  T_gt := hT4
  a_pos := by
    intro t ht
    exact actualA_pos n hn ⟨ht.1, le_of_lt (lt_of_le_of_lt ht.2 hTT)⟩
  a_continuous := by
    exact (actualA_continuousOn n hn).mono
      (fun t ht => ⟨ht.1, le_of_lt (lt_of_le_of_lt ht.2 hTT)⟩)
  P_deriv := by
    intro t ht
    have hstartT : interiorStart n ≤ T := by
      have h := interiorStart_le_four_last n hn
      linarith
    exact pressureExt_hasDerivAt_of_mem n hn hstartT hTT ht

/-! ## 与真实压力曲线的误差估计 -/

/-- 截断起点处，辅助压力与真实压力之差按截断长度受控。 -/
lemma pressureExt_sub_pressureProfile_start_abs_le (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    |pressureExt n T (interiorStart n) -
        pressureProfile (gChain n) (interiorStart n)| ≤
      (17 / 10 : ℝ) * interiorStart n := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  let s : ℝ := interiorStart n
  have hs_pos : 0 < s := interiorStart_pos n hn
  have hs_le_short : s ≤ (1 / 50 : ℝ) := interiorStart_le_one_fifty n hn
  have hs_lt_exit : s < exitTime (gChain n) 1 := interiorStart_lt_exitTime n hn
  have hstartT : s ≤ T := (interiorStart_le_four_last n hn).trans hT4.le
  let f : ℝ → ℝ := fun x => pressureExt n T x - pressureProfile (gChain n) x
  have hPEcont : Continuous (pressureExt n T) :=
    pressureExt_continuous n hn hstartT hTT
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [pressureExt_zero, pressureProfile_zero hg]
    ring
  have hcont0 : ContinuousOn f (Icc (0 : ℝ) s) := by
    have hprof : ContinuousOn (pressureProfile (gChain n)) (Icc (0 : ℝ) s) :=
      (pressureProfile_continuousOn hg).mono
        (fun x hx => ⟨hx.1, le_of_lt (lt_of_le_of_lt hx.2 hs_lt_exit)⟩)
    exact hPEcont.continuousOn.sub hprof
  have hderiv0 : ∀ x ∈ Ioo (0 : ℝ) s,
      HasDerivAt f
        (actualA n x * (actualGammaFun n s - actualGammaFun n x)) x := by
    intro x hx
    have hxExitIoo : x ∈ Ioo 0 (exitTime (gChain n) 1) :=
      ⟨hx.1, lt_trans hx.2 hs_lt_exit⟩
    have hxExitIcc : x ∈ Icc (0 : ℝ) (exitTime (gChain n) 1) :=
      ⟨le_of_lt hx.1, le_of_lt hxExitIoo.2⟩
    have hAhor : actualAHorizon n x = actualA n x := by
      unfold actualAHorizon
      rw [exitClamp_eq_of_mem hxExitIcc]
    have hGstart : gammaExt n T x = actualGammaFun n s :=
      gammaExt_eq_actualGammaFun_start n hstartT hx.2.le
    have hPE : HasDerivAt (pressureExt n T)
        (actualA n x * (actualGammaFun n s - gChain n x)) x := by
      have h := pressureExt_hasDerivAt n hn hstartT hTT x
      refine h.congr_deriv ?_
      unfold pressureExtIntegrand
      rw [hAhor, hGstart]
    have hProf := pressureProfile_hasDerivAt_actualA n hn hxExitIoo
    refine (hPE.sub hProf).congr_deriv ?_
    ring
  have hDbound : ∀ x ∈ Ioo (0 : ℝ) s,
      |actualA n x * (actualGammaFun n s - actualGammaFun n x)| ≤ (17 / 10 : ℝ) := by
    intro x hx
    have hxMemShort : x ∈ Icc (0 : ℝ) (1 / 50) :=
      ⟨le_of_lt hx.1, le_of_lt (lt_of_lt_of_le hx.2 hs_le_short)⟩
    have hA := actualA_short_bounds n hn hxMemShort
    have hGx := actualGammaFun_short_interior hn hx.1
      (le_of_lt (lt_of_lt_of_le hx.2 hs_le_short)) (lt_trans hx.2 hs_lt_exit)
    have hGs := actualGammaFun_short_interior hn hs_pos hs_le_short hs_lt_exit
    have hGabs : |actualGammaFun n s - actualGammaFun n x| < (51 / 10 : ℝ) :=
      abs_lt.mpr ⟨by linarith [hGs.2, hGx.1], by linarith [hGs.1, hGx.2]⟩
    have hApos : 0 < actualA n x := lt_trans (by norm_num) hA.1
    rw [abs_mul, abs_of_pos hApos]
    have hprod1 : actualA n x * |actualGammaFun n s - actualGammaFun n x| <
        actualA n x * (51 / 10 : ℝ) :=
      mul_lt_mul_of_pos_left hGabs hApos
    have hprod2 : actualA n x * (51 / 10 : ℝ) <
        (316 / 1000 : ℝ) * (51 / 10 : ℝ) :=
      mul_lt_mul_of_pos_right hA.2 (by norm_num)
    have hprod : actualA n x * |actualGammaFun n s - actualGammaFun n x| <
        (316 / 1000 : ℝ) * (51 / 10 : ℝ) := lt_trans hprod1 hprod2
    have hrat : (316 / 1000 : ℝ) * (51 / 10 : ℝ) < (17 / 10 : ℝ) := by norm_num
    linarith
  obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope f
    (fun x => actualA n x * (actualGammaFun n s - actualGammaFun n x))
    hs_pos hcont0 hderiv0
  have hcBound : |actualA n c * (actualGammaFun n s - actualGammaFun n c)| ≤
      (17 / 10 : ℝ) := hDbound c hc
  have hfs : f s - f 0 =
      (actualA n c * (actualGammaFun n s - actualGammaFun n c)) * (s - 0) := by
    rw [hcEq]
    field_simp [show s - 0 ≠ 0 by linarith]
  have habs : |f s| =
      |actualA n c * (actualGammaFun n s - actualGammaFun n c)| * s := by
    calc |f s| = |f s - f 0| := by rw [hf0, sub_zero]
      _ = |(actualA n c * (actualGammaFun n s - actualGammaFun n c)) * (s - 0)| := by
            rw [hfs]
      _ = |actualA n c * (actualGammaFun n s - actualGammaFun n c)| * |s - 0| :=
            abs_mul _ _
      _ = |actualA n c * (actualGammaFun n s - actualGammaFun n c)| * s := by
            rw [sub_zero, abs_of_pos hs_pos]
  change |f s| ≤ (17 / 10 : ℝ) * s
  rw [habs]
  gcongr

/-- 截断压力与真实出口压力在 `T` 处的差小于 `1/1000`。 -/
lemma pressureExt_sub_pressureProfile_abs_lt (n : ℕ) (hn : 0 < n) {T : ℝ}
    (hT4 : 4 * twoStepTime n (n - 1) < T)
    (hTT : T < exitTime (gChain n) 1) :
    |pressureExt n T T - pressureProfile (gChain n) T| < (1 / 1000 : ℝ) := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  let s : ℝ := interiorStart n
  have hs_pos : 0 < s := interiorStart_pos n hn
  have hs_lt_2000 : s < (1 / 2000 : ℝ) := interiorStart_lt_one_twohundred n hn
  have hs_lt_T : s < T := by
    have h := interiorStart_le_four_last n hn
    linarith
  have hstartT : s ≤ T := le_of_lt hs_lt_T
  let f : ℝ → ℝ := fun x => pressureExt n T x - pressureProfile (gChain n) x
  have hPEcont : Continuous (pressureExt n T) :=
    pressureExt_continuous n hn hstartT hTT
  have hboundStart : |f s| < (1 / 1000 : ℝ) := by
    have hbound : |f s| ≤ (17 / 10 : ℝ) * s :=
      pressureExt_sub_pressureProfile_start_abs_le n hn hT4 hTT
    have hsmall : (17 / 10 : ℝ) * s < (17 / 10 : ℝ) * (1 / 2000 : ℝ) := by
      gcongr
    linarith
  have hconst : f T = f s := by
    rcases eq_or_lt_of_le hstartT with hEq | hlt
    · rw [← hEq]
    · have hcontST : ContinuousOn f (Icc s T) := by
        have hprof : ContinuousOn (pressureProfile (gChain n)) (Icc s T) :=
          (pressureProfile_continuousOn hg).mono
            (fun x hx => ⟨by linarith [hs_pos, hx.1], le_of_lt (lt_of_le_of_lt hx.2 hTT)⟩)
        exact hPEcont.continuousOn.sub hprof
      have hderivST : ∀ x ∈ Ioo s T, HasDerivAt f (0 : ℝ) x := by
        intro x hx
        have hxExitIoo : x ∈ Ioo 0 (exitTime (gChain n) 1) :=
          ⟨lt_trans hs_pos hx.1, lt_trans hx.2 hTT⟩
        have hPE := pressureExt_hasDerivAt_of_mem n hn hstartT hTT
          ⟨le_of_lt (lt_trans hs_pos hx.1), le_of_lt hx.2⟩
        have hProf := pressureProfile_hasDerivAt_actualA n hn hxExitIoo
        refine (hPE.sub hProf).congr_deriv ?_
        have hG := gammaExt_eq_actualGammaFun_of_mem n (le_of_lt hx.1) (le_of_lt hx.2)
        rw [hG]
        ring
      obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope f (fun _ : ℝ => (0 : ℝ))
        hlt hcontST hderivST
      have hslope : (f T - f s) / (T - s) = 0 := by
        rw [← hcEq]
      have hTne : T - s ≠ 0 := by linarith
      field_simp [hTne] at hslope
      linarith
  have hfinal : |f T| < (1 / 1000 : ℝ) := by
    rw [hconst]
    exact hboundStart
  simpa [f] using hfinal

/-! ## 带余量的出口压力与无家族地平线 -/

lemma outletPressure_one_gt_248 (n : ℕ) (hn : 0 < n) :
    (248 / 100 : ℝ) < outletPressure (gChain n) 1 := by
  have hW := outletW_one_gt n hn
  have hcoef : outletPressure (gChain n) 1 =
      (32 / 25 : ℝ) * outletW (gChain n) 1 := by
    unfold outletPressure
    norm_num [m, R]
  rw [hcoef]
  nlinarith

/-- 存在无家族的地平线 `T > 4 t_{n-1}`，使截断压力在 `T` 处仍大于 `2.34`。 -/
lemma exists_pressureExt_horizon (n : ℕ) (hn : 0 < n) :
    ∃ T : ℝ, 4 * twoStepTime n (n - 1) < T ∧
      T < exitTime (gChain n) 1 ∧ (234 / 100 : ℝ) < pressureExt n T T := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  let E : ℝ := exitTime (gChain n) 1
  have hEge : (25 / 87 : ℝ) ≤ E := exitTime_one_ge n hn
  have hEpos : 0 < E := by norm_num at hEge ⊢; linarith
  have hE0 : 0 ≤ E := le_of_lt hEpos
  have hout : (248 / 100 : ℝ) < outletPressure (gChain n) 1 :=
    outletPressure_one_gt_248 n hn
  have hprofEgt : (248 / 100 : ℝ) < pressureProfile (gChain n) E := by
    rw [show pressureProfile (gChain n) E = outletPressure (gChain n) 1 by
      dsimp [E]; exact pressureProfile_tstar hg]
    exact hout
  have hEcont : ContinuousWithinAt (pressureProfile (gChain n))
      (Icc (0 : ℝ) E) E :=
    (pressureProfile_continuousOn hg) E ⟨hE0, le_rfl⟩
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) E] E,
      (247 / 100 : ℝ) < pressureProfile (gChain n) t :=
    hEcont.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  have htail4 : 4 * twoStepTime n (n - 1) < E := by
    simpa [E] using four_mul_twoStepTime_lt_exitTime_one n hn
  have hgap : 0 < E - 4 * twoStepTime n (n - 1) := by linarith
  let δ' : ℝ := min δ (E - 4 * twoStepTime n (n - 1))
  have hδ'pos : 0 < δ' := lt_min hδpos hgap
  let T : ℝ := E - δ' / 2
  have hδ'gap : δ' ≤ E - 4 * twoStepTime n (n - 1) := min_le_right _ _
  have hT4 : 4 * twoStepTime n (n - 1) < T := by
    dsimp [T]
    linarith
  have hTT : T < E := by
    dsimp [T]
    linarith
  have hTpos : 0 < T := by
    have hlast : n - 1 < n := by omega
    have htpos : 0 < twoStepTime n (n - 1) := twoStepTime_pos hn hlast
    linarith
  have hTmem : T ∈ Icc (0 : ℝ) E := ⟨le_of_lt hTpos, le_of_lt hTT⟩
  have hdist : dist T E < δ := by
    rw [Real.dist_eq]
    have hdiff : T - E = -(δ' / 2) := by dsimp [T]; ring
    rw [hdiff, abs_neg, abs_of_pos (by linarith [hδ'pos])]
    have hleδ : δ' ≤ δ := min_le_left _ _
    linarith [hδ'pos, hleδ, hδpos]
  have hprofTgt : (247 / 100 : ℝ) < pressureProfile (gChain n) T :=
    hδ (y := T) hdist hTmem
  have hbound := pressureExt_sub_pressureProfile_abs_lt n hn hT4 (by simpa [E] using hTT)
  have hlow : pressureProfile (gChain n) T - (1 / 1000 : ℝ) < pressureExt n T T := by
    have h := (abs_lt.mp hbound).1
    linarith
  refine ⟨T, hT4, by simpa [E] using hTT, ?_⟩
  linarith

/-! ## 无条件极值实例化 -/

/-- 不依赖 `ExitGammaFamily` 的无条件真实极值实例化。 -/
noncomputable def actualExtremumInstantiation_noFamily {n : ℕ} (hn : 0 < n) :
    ActualExtremumInstantiation n := by
  classical
  let T : ℝ := Classical.choose (exists_pressureExt_horizon n hn)
  have hspec := Classical.choose_spec (exists_pressureExt_horizon n hn)
  obtain ⟨hT4, hTT, hPgt⟩ := hspec
  let D : ExtremumData n := extremumDataNoFamily n hn T hT4 hTT
  let Q : PressureCurve D T := pressureCurveNoFamily n hn T hT4 hTT
  have ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t :=
    fun t ht => (actualA_short_bounds n hn ht).1
  have ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ) :=
    fun t ht => (actualA_short_bounds n hn ht).2
  refine ⟨D, T, Q, ha_lo, ha_hi, ?_, ?_⟩
  · have hQ0 : Q.P 0 = P_f := pressureExt_zero n T
    rw [hQ0]
    exact P_f_gt_26_mul n hn
  · have hlast : n - 1 < n := by omega
    have hup := pressure_upperCritical_upper D Q ha_lo ha_hi hlast
    have hQ0 : Q.P 0 = P_f := pressureExt_zero n T
    have ht : twoStepTime n (n - 1) < (1 / 200 : ℝ) :=
      twoStepTime_lt_one_twohundred hn hlast
    have hlt : Q.P (upperCritical D (n - 1)) < (234 / 100 : ℝ) := by
      have hPf := P_f_lt
      nlinarith [hup, hQ0, ht, hPf]
    have hTval : Q.P T = pressureExt n T T := rfl
    rw [hTval]
    exact lt_trans hlt hPgt

/-- **定理 1.1 构造部分的无条件形式**：直接应用主定理与无家族实例化。 -/
theorem main_theorem_1_1_construction_noFamily {n : ℕ} (hn : 0 < n) :
    let H : ActualExtremumInstantiation n := actualExtremumInstantiation_noFamily (n := n) hn
    networkG (chainNetwork n hn) = gChain n ∧
    ContinuousOn (normalizedPressure H.Q) (Icc (0 : ℝ) 1) ∧
    StrictMono (normalizedBreakTime H.D H.T) ∧
    normalizedBreakTime H.D H.T 0 = 0 ∧
    normalizedBreakTime H.D H.T (2*n+1) = 1 ∧
    ExtremumOrder n (normalizedPressure H.Q) (normalizedBreakTime H.D H.T) ∧
    (∀ k < 2*n+1, Even k →
      StrictMonoOn (normalizedPressure H.Q)
        (Icc (normalizedBreakTime H.D H.T k)
          (normalizedBreakTime H.D H.T (k+1)))) ∧
    (∀ k < 2*n+1, Odd k →
      StrictAntiOn (normalizedPressure H.Q)
        (Icc (normalizedBreakTime H.D H.T k)
          (normalizedBreakTime H.D H.T (k+1)))) ∧
    (∀ p : ℝ, Set.ncard {x ∈ Ioo (0 : ℝ) 1 | normalizedPressure H.Q x = p} =
      indicator (H.Q.P 0 < p ∧ p < H.Q.P H.T) +
        ∑ i ∈ Finset.range n,
          (indicator (H.Q.P (lowerCritical H.D i) < p ∧
              p < H.Q.P (upperCritical H.D i)) +
            indicator (H.Q.P (lowerCritical H.D i) ≤ p ∧
              p ≤ H.Q.P (upperCritical H.D i)))) ∧
    (∀ k ∈ Finset.range (2*n+2), ∃ a b : ℝ, a < b ∧
      ∀ p ∈ Ioo a b,
        Set.ncard {x ∈ Ioo (0 : ℝ) 1 | normalizedPressure H.Q x = p} = k) := by
  dsimp only
  exact main_theorem_1_1_construction hn (actualExtremumInstantiation_noFamily (n := n) hn)

end TransonicReaction
