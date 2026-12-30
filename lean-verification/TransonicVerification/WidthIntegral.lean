import TransonicVerification.ScalarBounds

/-!
# 定理 3.4 中的标量积分

本模块用实分析基本定理计算论文定理 3.4 证明中的积分，并核对预因子
`m b / R²` 恰好给出 `C_*`。这只是该定理证明中的标量积分步骤，不包含
ODE 层、解析性与穿越长度恒等式。
-/

noncomputable section

namespace TransonicReaction

open Real
open intervalIntegral

/-- 被积函数 `(d_f² - 4Ab q)^(-1/2)`。 -/
def widthIntegrand (q : ℝ) : ℝ := 1 / Real.sqrt (d_f ^ 2 - 4 * A * b * q)

lemma width_radicand_pos {q : ℝ} (_hq0 : 0 ≤ q) (hq : q ≤ 2 / 5) :
    0 < d_f ^ 2 - 4 * A * b * q := by
  rw [d_f_sq]
  have hA : A = 6 / 7 := rfl
  have hb : b = 2 / 7 := rfl
  rw [hA, hb]
  nlinarith

/-- 原函数 `-(2Ab)^(-1) sqrt(d_f² - 4Ab q)` 的导数。 -/
lemma widthIntegrand_hasDerivAt (q : ℝ)
    (hq0 : 0 ≤ q) (hq : q ≤ 2 / 5) :
    HasDerivAt (fun x : ℝ => -(1 / (2 * A * b)) *
      Real.sqrt (d_f ^ 2 - 4 * A * b * x))
      (widthIntegrand q) q := by
  have hpos := width_radicand_pos hq0 hq
  have hA : A ≠ 0 := by norm_num [A]
  have hb : b ≠ 0 := by norm_num [b]
  have hconst : HasDerivAt (fun x : ℝ => d_f ^ 2) 0 q :=
    hasDerivAt_const q (d_f ^ 2)
  have hlin : HasDerivAt (fun x : ℝ => 4 * A * b * x) (4 * A * b) q := by
    simpa using (hasDerivAt_id q).const_mul (4 * A * b)
  have hinner : HasDerivAt (fun x : ℝ => d_f ^ 2 - 4 * A * b * x)
      (-(4 * A * b)) q := by
    have h := hconst.sub hlin
    rw [show (fun x : ℝ => d_f ^ 2) - (fun x : ℝ => 4 * A * b * x) =
      (fun x : ℝ => d_f ^ 2 - 4 * A * b * x) from rfl] at h
    simpa using h
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (d_f ^ 2 - 4 * A * b * x))
      (1 / (2 * Real.sqrt (d_f ^ 2 - 4 * A * b * q)) *
        (-(4 * A * b))) q :=
    (hasDerivAt_sqrt hpos.ne').comp q hinner
  have hfinal := hsqrt.const_mul (-(1 / (2 * A * b)))
  convert hfinal using 1
  unfold widthIntegrand
  field_simp [hpos.ne', hA, hb]
  ring

/-- 标量积分精确值：
`∫₀^{2/5} dq/√(d_f²-4Abq) = (d_f - √(d_f²-4Ab·2/5))/(2Ab)`。 -/
lemma width_integral :
    ∫ q in (0 : ℝ)..(2 / 5), widthIntegrand q =
      (1 / (2 * A * b)) *
        (d_f - Real.sqrt (d_f ^ 2 - 4 * A * b * (2 / 5))) := by
  let F : ℝ → ℝ := fun x => -(1 / (2 * A * b)) *
    Real.sqrt (d_f ^ 2 - 4 * A * b * x)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 / 5),
      HasDerivAt F (widthIntegrand x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 5)] at hx
    exact widthIntegrand_hasDerivAt x hx.1 hx.2
  have hcont : ContinuousOn (fun q => d_f ^ 2 - 4 * A * b * q)
      (Set.uIcc (0 : ℝ) (2 / 5)) := by fun_prop
  have hsqrtcont : ContinuousOn
      (fun q => Real.sqrt (d_f ^ 2 - 4 * A * b * q)) (Set.uIcc (0 : ℝ) (2 / 5)) :=
    Real.continuous_sqrt.comp_continuousOn hcont
  have hfcont : ContinuousOn widthIntegrand (Set.uIcc (0 : ℝ) (2 / 5)) :=
    by
      have hdiv := (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ))
        (Set.uIcc (0 : ℝ) (2 / 5))).div hsqrtcont (fun q hq => by
        have hq' : q ∈ Set.Icc (0 : ℝ) (2 / 5) := by
          simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 5)] using hq
        exact (Real.sqrt_pos.mpr (width_radicand_pos hq'.1 hq'.2)).ne')
      convert hdiv using 1
      funext q
      simp [widthIntegrand]
  have hint : IntervalIntegrable widthIntegrand MeasureTheory.volume (0 : ℝ) (2 / 5) :=
    hfcont.intervalIntegrable
  have hFTC := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  dsimp [F]
  ring_nf
  rw [Real.sqrt_sq d_f_pos.le]
  ring_nf

/-- 定理 3.4 上界中预因子乘以积分常数正好等于 `C_*`。 -/
lemma Cstar_eq_prefactor_mul_integral :
    Cstar = m * b / R ^ 2 * ∫ q in (0 : ℝ)..(2 / 5), widthIntegrand q := by
  rw [width_integral]
  unfold Cstar
  have hA : A ≠ 0 := by norm_num [A]
  have hb : b ≠ 0 := by norm_num [b]
  have hR : R ≠ 0 := by norm_num [R]
  field_simp [hA, hb, hR]

end TransonicReaction
