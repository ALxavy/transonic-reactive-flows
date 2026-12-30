import TransonicVerification.Model.Upstream

/-!
# 热释放预算与焓函数

本模块只处理热释放率 `g` 的积分预算，以及论文中
`Q(τ)=∫₀^τ g`、`H(τ)=H₀+Q(τ)`（`H₀=9/2`）的基本性质。
它不涉及任何 ODE 存在性。
-/

noncomputable section

namespace TransonicReaction

open Real Set MeasureTheory
open scoped Interval Topology

/-- 论文中的热释放假设：连续、非负，且累计放热不超过 `2/5`。 -/
def HeatBudget (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ici 0) ∧
    (∀ τ : ℝ, 0 ≤ τ → 0 ≤ g τ) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∫ v in (0 : ℝ)..τ, g v ≤ 2 / 5)

/-- 累计放热 `Q(τ)=∫₀^τ g(v)dv`。 -/
def Qfun (g : ℝ → ℝ) (τ : ℝ) : ℝ := ∫ v in (0 : ℝ)..τ, g v

/-- 总焓 `H(τ)=H₀+Q(τ)=9/2+Q(τ)`。 -/
def Hfun (g : ℝ → ℝ) (τ : ℝ) : ℝ := 9 / 2 + Qfun g τ

@[simp] lemma Qfun_zero (g : ℝ → ℝ) : Qfun g 0 = 0 := by
  simp [Qfun]

@[simp] lemma Hfun_zero (g : ℝ → ℝ) : Hfun g 0 = 9 / 2 := by
  simp [Hfun]

lemma Qfun_nonneg {g : ℝ → ℝ} (hg : HeatBudget g) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ Qfun g τ := by
  unfold Qfun
  exact intervalIntegral.integral_nonneg hτ (fun v hv => hg.2.1 v hv.1)

lemma Qfun_le_budget {g : ℝ → ℝ} (hg : HeatBudget g) {τ : ℝ} (hτ : 0 ≤ τ) :
    Qfun g τ ≤ 2 / 5 := hg.2.2 τ hτ

lemma Hfun_bounds {g : ℝ → ℝ} (hg : HeatBudget g) {τ : ℝ} (hτ : 0 ≤ τ) :
    (9 / 2 : ℝ) ≤ Hfun g τ ∧ Hfun g τ ≤ 49 / 10 := by
  have h0 := Qfun_nonneg hg hτ
  have h1 := Qfun_le_budget hg hτ
  unfold Hfun
  constructor <;> linarith

lemma Qfun_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (Qfun g) (Set.Icc 0 T) := by
  have hcont : ContinuousOn g (Set.Icc 0 T) :=
    hg.1.mono (fun x hx => hx.1)
  have hint : IntervalIntegrable g volume (0 : ℝ) T :=
    hcont.intervalIntegrable_of_Icc hT
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint
    (a := (0 : ℝ)) (by simpa [uIcc_of_le hT] using left_mem_Icc.mpr hT)
  have hprim' : ContinuousOn (fun b => ∫ x in (0 : ℝ)..b, g x) (Set.Icc 0 T) := by
    simpa [uIcc_of_le hT] using hprim
  exact hprim'.congr (fun x _ => rfl)

lemma Hfun_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (Hfun g) (Set.Icc 0 T) := by
  have h := (continuousOn_const (c := (9 / 2 : ℝ))).add (Qfun_continuousOn hg hT)
  convert h using 1
  ext x
  simp [Hfun]

/-- 对 `τ>0`，`Q` 在 `τ` 处可导且导数为 `g τ`。 -/
lemma Qfun_hasDerivAt {g : ℝ → ℝ} (hg : HeatBudget g) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (Qfun g) (g τ) τ := by
  have hcontI : ContinuousOn g (Set.Icc (0 : ℝ) τ) :=
    hg.1.mono (fun x hx => hx.1)
  have hint : IntervalIntegrable g volume 0 τ :=
    hcontI.intervalIntegrable_of_Icc (le_of_lt hτ)
  have hgat : ContinuousAt g τ :=
    hg.1.continuousAt (Ici_mem_nhds hτ)
  have hmeas : StronglyMeasurableAtFilter g (𝓝 τ) volume :=
    (hg.1.mono (fun x hx =>
      show x ∈ Set.Ici (0 : ℝ) from le_of_lt (show (0 : ℝ) < x from hx))).stronglyMeasurableAtFilter
      isOpen_Ioi τ
      (show τ ∈ Set.Ioi (0 : ℝ) from hτ)
  exact intervalIntegral.integral_hasDerivAt_right (f := g) hint hmeas hgat

/-- 对 `τ>0`，`H` 在 `τ` 处可导且导数为 `g τ`。 -/
lemma Hfun_hasDerivAt {g : ℝ → ℝ} (hg : HeatBudget g) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (Hfun g) (g τ) τ := by
  have h := (hasDerivAt_const τ (9 / 2 : ℝ)).add (Qfun_hasDerivAt hg hτ)
  convert h using 1
  · ext x
    simp [Hfun]
  · ring

lemma hasDerivAt_Hfun_of_mem_Ioo {g : ℝ → ℝ} (hg : HeatBudget g) {T τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 T) : HasDerivAt (Hfun g) (g τ) τ :=
  Hfun_hasDerivAt hg hτ.1

end TransonicReaction
