import TransonicVerification.Model.GlobalExistence
import TransonicVerification.Model.Lemma21Bounds

/-!
# 出口时刻、出口压力与状态界

在全局解存在唯一之后，定义论文中的 `t(s)`、出口状态与出口压力 `P(s)`。
本模块也把 `FirstExitSolution` 转化为引理 2.1 的条件结构，从而直接得到六个状态界。
-/

noncomputable section

namespace TransonicReaction

open Real Set
open Filter
open scoped Topology

/-- 波后气体到达出口的停留时间 `t(s)`。 -/
def outletTime (g : ℝ → ℝ) (s : ℝ) : ℝ := exitTime g s

/-- 出口处的自由流动参数。 -/
def outletState (g : ℝ → ℝ) (s : ℝ) : ℝ → ℝ × ℝ := exitState g s

def outletJ (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (outletState g s (outletTime g s)).2

def outletH (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  Hfun g (outletTime g s)

def outletU (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  uSmall (outletJ g s) (outletH g s)

def outletW (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  outletJ g s - outletU g s

/-- 出口静压 `P(s)=m W_e/R²`。 -/
def outletPressure (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  m / R ^ 2 * outletW g s

private lemma hasDerivWithinAt_fst_of_pair {x : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun τ => (x τ).1) v.1 s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at h ⊢
  have hfst : Filter.Tendsto (fun y : ℝ => (slope x t y).1) (𝓝[s \ {t}] t) (𝓝 v.1) :=
    (continuous_fst.tendsto v).comp h
  convert hfst using 1
  ext y
  simp [slope]

private lemma hasDerivWithinAt_snd_of_pair {x : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun τ => (x τ).2) v.2 s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at h ⊢
  have hsnd : Filter.Tendsto (fun y : ℝ => (slope x t y).2) (𝓝[s \ {t}] t) (𝓝 v.2) :=
    (continuous_snd.tendsto v).comp h
  convert hsnd using 1
  ext y
  simp [slope]

lemma outletState_r_eq {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    (outletState g s (outletTime g s)).1 = R :=
  (exitTime_exitState_spec hs hg).r_exit

lemma outletPressure_eq {g : ℝ → ℝ} {s : ℝ} :
    outletPressure g s = m / R ^ 2 * (outletJ g s - outletU g s) := rfl

/-- 首次出口解可视为引理 2.1 意义下的波后解。 -/
lemma exitSolution_postshock {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    PostshockSolution s (exitTime g s)
      (fun τ => (exitState g s τ).1)
      (fun τ => (exitState g s τ).2)
      (Hfun g) g := by
  let hspec := exitTime_exitState_spec hs hg
  have hT0 : 0 ≤ exitTime g s := hspec.T_nonneg
  refine
    { hs := hs
      hT := hT0
      hg_cont := hg.1
      hg_nonneg := hg.2.1
      hH_cont := Hfun_continuousOn hg hT0
      hH_deriv := by
        intro τ hτ
        exact Hfun_hasDerivAt hg hτ.1
      hH0 := Hfun_zero g
      hH_upper := by
        intro τ hτ
        exact (Hfun_bounds hg hτ.1).2
      hr_cont := hspec.continuous.fst
      hJ_cont := hspec.continuous.snd
      hr0 := by
        have h := congrArg Prod.fst hspec.initial
        simpa using h
      hJ0 := by
        have h := congrArg Prod.snd hspec.initial
        simpa using h
      hr_upper := by
        intro τ hτ
        exact (hspec.r_range τ hτ).2
      hr_ode := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with heq | hpos
        · subst heq
          have hzero := hspec.ode_zero hτ.2
          have hmono : Set.Icc (0 : ℝ) (exitTime g s) ⊆ Set.Ici (0 : ℝ) :=
            fun y hy => hy.1
          have hd := (hasDerivWithinAt_fst_of_pair hzero).mono hmono
          simpa [odeVec] using hd
        · have hτIoo : τ ∈ Ioo 0 (exitTime g s) := ⟨hpos, hτ.2⟩
          have h := hspec.ode τ hτIoo
          have hdw : HasDerivWithinAt (exitState g s) (odeVec g τ (exitState g s τ))
              (Set.Icc (0 : ℝ) (exitTime g s)) τ :=
            h.hasDerivWithinAt (s := Set.Icc (0 : ℝ) (exitTime g s))
          have hd := hasDerivWithinAt_fst_of_pair hdw
          simpa [odeVec] using hd
      hJ_ode := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with heq | hpos
        · subst heq
          have hzero := hspec.ode_zero hτ.2
          have hmono : Set.Icc (0 : ℝ) (exitTime g s) ⊆ Set.Ici (0 : ℝ) :=
            fun y hy => hy.1
          have hd := (hasDerivWithinAt_snd_of_pair hzero).mono hmono
          simpa [odeVec] using hd
        · have hτIoo : τ ∈ Ioo 0 (exitTime g s) := ⟨hpos, hτ.2⟩
          have h := hspec.ode τ hτIoo
          have hdw : HasDerivWithinAt (exitState g s) (odeVec g τ (exitState g s τ))
              (Set.Icc (0 : ℝ) (exitTime g s)) τ :=
            h.hasDerivWithinAt (s := Set.Icc (0 : ℝ) (exitTime g s))
          have hd := hasDerivWithinAt_snd_of_pair hdw
          simpa [odeVec] using hd }

/-- 出口状态满足引理 2.1 的六个统一界。 -/
theorem outlet_bounds {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    jOne ≤ outletJ g s ∧
      outletJ g s < 343 / 100 ∧
      (869 / 1000 : ℝ) < dDisc (outletJ g s) (outletH g s) ∧
      (41 / 100 : ℝ) < outletU g s ∧
      outletU g s < (87 / 100 : ℝ) ∧
      (1489 / 1000 : ℝ) < outletW g s := by
  have h := exitSolution_postshock hs hg
  have hb := postshock_bounds h (exitTime g s)
    ⟨h.hT, le_rfl⟩
  simpa [outletJ, outletH, outletU, outletW, outletTime, outletState] using hb

lemma outletPressure_at_R {g : ℝ → ℝ} (hg : HeatBudget g) :
    outletPressure g R = P_f := by
  have hsR : R ∈ Icc (1 : ℝ) R := by
    constructor <;> norm_num [R]
  have hspec := exitTime_exitState_spec hsR hg
  have hT0 : exitTime g R = 0 := (exitTime_eq_zero_iff hsR hg).mpr rfl
  have hrad : (jUp R) ^ 2 - 4 * A * b * (9 / 2) = d_f ^ 2 := by
    rw [jUp_at_R, d_f_sq]
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    unfold A b
    field_simp
    nlinarith
  have hdval : dDisc (jUp R) (9 / 2) = 3 * Real.sqrt 5 / 5 := by
    unfold dDisc
    rw [hrad, Real.sqrt_sq d_f_pos.le, d_f_eq]
  have huval : uSmall (jUp R) (9 / 2) = 3 * Real.sqrt 5 / 10 := by
    unfold uSmall
    rw [hdval, jUp_at_R]
    unfold A
    field_simp
    ring
  have hWval : jUp R - uSmall (jUp R) (9 / 2) = 57 * Real.sqrt 5 / 70 := by
    rw [huval, jUp_at_R]
    ring
  simp only [outletPressure, outletW, outletJ, outletU, outletH,
    outletState, outletTime, hT0, hspec.initial, Hfun_zero]
  rw [hWval]
  unfold P_f m R
  field_simp
  ring

end TransonicReaction
