import TransonicVerification.Model.SecondDerivative

set_option maxHeartbeats 1600000

/-!
# 二阶变分的识别与出口 `β_e` 的导数

本模块在 `SecondDerivative` 的真实流接口上补齐两块内容：

* 明确计算四维扩展向量场 `extendedVec` 关于状态 `(r,J,η,B)` 的 Fréchet 导数，
  从而对任意沿轨道 `X` 的线性化解 `Z` 写出第三个和第四个分量的导数公式；
* 由 `E = (Z_B η - B Z_η)/η³ = (∂ₛ(B/η))/η` 与线性方程
  `E' = secondVariationDot ...` 的唯一性，把真实二阶变分 `Z` 识别为
  `secondVariationE`，并将识别连续延拓到出口时刻。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter Function MeasureTheory
open scoped Topology NNReal

abbrev Vec4 := ℝ × ℝ × ℝ × ℝ

private noncomputable def coord1 : Vec4 →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)

private noncomputable def coord2 : Vec4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

private noncomputable def coord3 : Vec4 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

private noncomputable def coord4 : Vec4 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

private noncomputable def row (a b c d : ℝ) : Vec4 →L[ℝ] ℝ :=
  a • coord1 + b • coord2 + c • coord3 + d • coord4

private lemma row_apply (a b c d : ℝ) (w : Vec4) :
    row a b c d w = a * w.1 + b * w.2.1 + c * w.2.2.1 + d * w.2.2.2 := by
  simp [row, coord1, coord2, coord3, coord4]

private lemma hasFDerivAt_coord1 (z : Vec4) :
    HasFDerivAt (fun w : Vec4 => w.1) coord1 z := by
  simpa [coord1] using (hasFDerivAt_fst (𝕜 := ℝ) (p := z))

private lemma hasFDerivAt_coord2 (z : Vec4) :
    HasFDerivAt (fun w : Vec4 => w.2.1) coord2 z := by
  have h1 : HasFDerivAt (fun w : Vec4 => w.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)) z := hasFDerivAt_snd
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) z.2 := hasFDerivAt_fst
  have h := h2.comp z h1
  simpa [coord2, Function.comp_def] using h

private lemma hasFDerivAt_coord3 (z : Vec4) :
    HasFDerivAt (fun w : Vec4 => w.2.2.1) coord3 z := by
  have h1 : HasFDerivAt (fun w : Vec4 => w.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)) z := hasFDerivAt_snd
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) z.2 := hasFDerivAt_snd
  have h3 : HasFDerivAt (fun y : ℝ × ℝ => y.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) z.2.2 := hasFDerivAt_fst
  have h23 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) z.2 := by
    have h := h3.comp z.2 h2
    simpa [Function.comp_def] using h
  have h := h23.comp z h1
  simpa [coord3, Function.comp_def] using h

private lemma hasFDerivAt_coord4 (z : Vec4) :
    HasFDerivAt (fun w : Vec4 => w.2.2.2) coord4 z := by
  have h1 : HasFDerivAt (fun w : Vec4 => w.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)) z := hasFDerivAt_snd
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) z.2 := hasFDerivAt_snd
  have h3 : HasFDerivAt (fun y : ℝ × ℝ => y.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) z.2.2 := hasFDerivAt_snd
  have h23 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) z.2 := by
    have h := h3.comp z.2 h2
    simpa [Function.comp_def] using h
  have h := h23.comp z h1
  simpa [coord4, Function.comp_def] using h

/-- `u/d`（沿固定 `H`）。 -/
noncomputable def uOverD (Jv Hv : ℝ) : ℝ := uSmall Jv Hv / dDisc Jv Hv

lemma uOverD_hasDerivAt_J {Jv Hv : ℝ} (hrad : 0 < Jv ^ 2 - 4 * A * b * Hv) :
    HasDerivAt (fun y => uOverD y Hv)
      (-uOverD Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2)) Jv := by
  have hdpos : 0 < dDisc Jv Hv := Real.sqrt_pos.mpr hrad
  have hdne : dDisc Jv Hv ≠ 0 := hdpos.ne'
  have hu := uSmall_hasDerivAt_J (J := Jv) (H := Hv) hrad
  have hd := dDisc_hasDerivAt_J (J := Jv) (H := Hv) hrad
  have h := hu.div hd hdne
  refine h.congr_deriv ?_
  simp only [uOverD]
  field_simp [hdne]
  ring

private lemma hasFDerivAt_uSmall_comp {Hv : ℝ} {z : Vec4}
    (hrad : 0 < z.2.1 ^ 2 - 4 * A * b * Hv) :
    HasFDerivAt (fun w : Vec4 => uSmall w.2.1 Hv)
      (-((uSmall z.2.1 Hv / dDisc z.2.1 Hv) • coord2)) z := by
  have h := (uSmall_hasDerivAt_J (J := z.2.1) (H := Hv) hrad).comp_hasFDerivAt
    z (hasFDerivAt_coord2 z)
  simpa [Function.comp_def, uOverD] using h

private lemma hasFDerivAt_dDisc_comp {Hv : ℝ} {z : Vec4}
    (hrad : 0 < z.2.1 ^ 2 - 4 * A * b * Hv) :
    HasFDerivAt (fun w : Vec4 => dDisc w.2.1 Hv)
      ((z.2.1 / dDisc z.2.1 Hv) • coord2) z := by
  have h := (dDisc_hasDerivAt_J (J := z.2.1) (H := Hv) hrad).comp_hasFDerivAt
    z (hasFDerivAt_coord2 z)
  simpa [Function.comp_def] using h

private lemma hasFDerivAt_uOverD_comp {Hv : ℝ} {z : Vec4}
    (hrad : 0 < z.2.1 ^ 2 - 4 * A * b * Hv) :
    HasFDerivAt (fun w : Vec4 => uOverD w.2.1 Hv)
      (-((uOverD z.2.1 Hv *
        (1 / dDisc z.2.1 Hv + z.2.1 / (dDisc z.2.1 Hv) ^ 2)) • coord2)) z := by
  have h := (uOverD_hasDerivAt_J (Hv := Hv) hrad).comp_hasFDerivAt
    z (hasFDerivAt_coord2 z)
  simpa [Function.comp_def] using h

private lemma hasFDerivAt_rinv {z : Vec4} (hr : z.1 ≠ 0) :
    HasFDerivAt (fun w : Vec4 => (w.1)⁻¹) ((-(z.1 ^ 2)⁻¹) • coord1) z := by
  have h := (hasFDerivAt_inv (x := z.1) hr).comp z (hasFDerivAt_coord1 z)
  have hEq : (ContinuousLinearMap.toSpanSingleton ℝ (-(z.1 ^ 2)⁻¹)).comp coord1 =
      (-(z.1 ^ 2)⁻¹) • coord1 := by
    apply ContinuousLinearMap.ext
    intro w
    simp [ContinuousLinearMap.toSpanSingleton_apply]
    ring
  rw [← hEq]
  simpa [Function.comp_def] using h

private lemma hasFDerivAt_dinv {Hv : ℝ} {z : Vec4}
    (hrad : 0 < z.2.1 ^ 2 - 4 * A * b * Hv) :
    HasFDerivAt (fun w : Vec4 => (dDisc w.2.1 Hv)⁻¹)
      ((-( (z.2.1 / dDisc z.2.1 Hv) / (dDisc z.2.1 Hv) ^ 2)) • coord2) z := by
  have hd := hasFDerivAt_dDisc_comp (Hv := Hv) (z := z) hrad
  have hdne : dDisc z.2.1 Hv ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  have h := (hasFDerivAt_inv (x := dDisc z.2.1 Hv) hdne).comp z hd
  have hEq : (ContinuousLinearMap.toSpanSingleton ℝ (-(dDisc z.2.1 Hv ^ 2)⁻¹)).comp
      ((z.2.1 / dDisc z.2.1 Hv) • coord2) =
      (-((z.2.1 / dDisc z.2.1 Hv) / (dDisc z.2.1 Hv) ^ 2)) • coord2 := by
    apply ContinuousLinearMap.ext
    intro w
    simp [ContinuousLinearMap.toSpanSingleton_apply]
    ring
  rw [← hEq]
  simpa [Function.comp_def] using h

/-- `2 u (J-u)/r²`，即 `u * F / r`。 -/
private noncomputable def extC1 (r Jv Hv : ℝ) : ℝ :=
  2 * (uSmall Jv Hv * (Jv - uSmall Jv Hv)) * (r⁻¹) ^ 2

/-- `2 b u²/(r d)`，即 `u * a₁`。 -/
private noncomputable def extC2 (r Jv Hv : ℝ) : ℝ :=
  2 * b * (uSmall Jv Hv) ^ 2 * r⁻¹ * (dDisc Jv Hv)⁻¹

private lemma dDisc_add_two_u_sub_J' (Jv Hv : ℝ) :
    dDisc Jv Hv + 2 * uSmall Jv Hv - Jv = b * uSmall Jv Hv := by
  have h := d_eq_J_sub_two_mul_A_u Jv Hv
  have hA := one_sub_A
  have h2 : 2 * (1 - A) * uSmall Jv Hv = b * uSmall Jv Hv := by
    rw [hA]
    ring
  nlinarith [h, h2]

private lemma hasFDerivAt_extC2 {Hv : ℝ} {z : Vec4}
    (hrad : 0 < z.2.1 ^ 2 - 4 * A * b * Hv) (hr : z.1 ≠ 0) :
    HasFDerivAt (fun w : Vec4 => extC2 w.1 w.2.1 Hv)
      (row (-(extC2 z.1 z.2.1 Hv) / z.1)
        (-(extC2 z.1 z.2.1 Hv) *
          (2 / dDisc z.2.1 Hv + z.2.1 / (dDisc z.2.1 Hv) ^ 2)) 0 0) z := by
  have hdpos : 0 < dDisc z.2.1 Hv := Real.sqrt_pos.mpr hrad
  have hdne : dDisc z.2.1 Hv ≠ 0 := hdpos.ne'
  have hu := hasFDerivAt_uSmall_comp (Hv := Hv) (z := z) hrad
  have hd := hasFDerivAt_dDisc_comp (Hv := Hv) (z := z) hrad
  have hrinv := hasFDerivAt_rinv (z := z) hr
  have hdinv := hasFDerivAt_dinv (Hv := Hv) (z := z) hrad
  have h := (((hu.pow 2).const_mul (2 * b)).mul hrinv).mul hdinv
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp [row_apply, extC2, coord1, coord2, coord3, coord4]
  field_simp [hr, hdne]
  ring

private lemma hasFDerivAt_extC1 {Hv : ℝ} {z : Vec4}
    (hrad : 0 < z.2.1 ^ 2 - 4 * A * b * Hv) (hr : z.1 ≠ 0) :
    HasFDerivAt (fun w : Vec4 => extC1 w.1 w.2.1 Hv)
      (row (-(2 * extC1 z.1 z.2.1 Hv) / z.1)
        (extC2 z.1 z.2.1 Hv / z.1) 0 0) z := by
  have hdpos : 0 < dDisc z.2.1 Hv := Real.sqrt_pos.mpr hrad
  have hdne : dDisc z.2.1 Hv ≠ 0 := hdpos.ne'
  have hu := hasFDerivAt_uSmall_comp (Hv := Hv) (z := z) hrad
  have hJ := hasFDerivAt_coord2 (z := z)
  have hrinv := hasFDerivAt_rinv (z := z) hr
  have h := (((hu.mul (hJ.sub hu)).const_mul 2).mul (hrinv.pow 2))
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp [row_apply, extC1, extC2, coord1, coord2, coord3, coord4]
  have hrel := dDisc_add_two_u_sub_J' z.2.1 Hv
  have hb : b = (2 : ℝ) / 7 := rfl
  rw [hb] at hrel
  field_simp [hr, hdne]
  linear_combination (7 * uSmall z.2.1 Hv * z.1 * w.2.1) * hrel

lemma hasFDerivAt_extendedVec_third {g : ℝ → ℝ} {t : ℝ} {z : Vec4}
    (hz : (z.1, z.2.1, Hfun g t) ∈ flowDomain3) :
    HasFDerivAt (fun w : Vec4 => (extendedVec g t w).2.2.1)
      (row 0
        (z.2.2.2 * uOverD z.2.1 (Hfun g t) *
          (1 / dDisc z.2.1 (Hfun g t) +
            z.2.1 / (dDisc z.2.1 (Hfun g t)) ^ 2)) 0
        (-uOverD z.2.1 (Hfun g t))) z := by
  have hrad : 0 < z.2.1 ^ 2 - 4 * A * b * Hfun g t :=
    radicand_pos_big (mem_Jbig_of_mem_flowDomain3 hz) (mem_Hbig_of_mem_flowDomain3 hz)
  have hq := hasFDerivAt_uOverD_comp (Hv := Hfun g t) (z := z) hrad
  have hneg := hq.neg
  have hB := hasFDerivAt_coord4 (z := z)
  have h := hneg.mul hB
  have hfun : (fun w : Vec4 => (extendedVec g t w).2.2.1) =
      fun w => (-(uOverD w.2.1 (Hfun g t))) * w.2.2.2 := by
    funext w
    simp [extendedVec, flowJac, flowJacFst, uOverD]
  rw [hfun]
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp [row_apply, uOverD, coord1, coord2, coord3, coord4]
  ring

lemma hasFDerivAt_extendedVec_fourth {g : ℝ → ℝ} {t : ℝ} {z : Vec4}
    (hz : (z.1, z.2.1, Hfun g t) ∈ flowDomain3) :
    HasFDerivAt (fun w : Vec4 => (extendedVec g t w).2.2.2)
      (row
        (-(extC2 z.1 z.2.1 (Hfun g t) / z.1) * z.2.2.2 +
          2 * (extC1 z.1 z.2.1 (Hfun g t) / z.1) * z.2.2.1)
        (-(extC2 z.1 z.2.1 (Hfun g t)) *
            (2 / dDisc z.2.1 (Hfun g t) +
              z.2.1 / (dDisc z.2.1 (Hfun g t)) ^ 2) * z.2.2.2 -
          (extC2 z.1 z.2.1 (Hfun g t) / z.1) * z.2.2.1)
        (-(extC1 z.1 z.2.1 (Hfun g t)))
        (extC2 z.1 z.2.1 (Hfun g t))) z := by
  have hrad : 0 < z.2.1 ^ 2 - 4 * A * b * Hfun g t :=
    radicand_pos_big (mem_Jbig_of_mem_flowDomain3 hz) (mem_Hbig_of_mem_flowDomain3 hz)
  have hrne : z.1 ≠ 0 := by
    have h: (1 / 4 : ℝ) < z.1 := hz.1.1
    linarith
  have hC1 := hasFDerivAt_extC1 (Hv := Hfun g t) (z := z) hrad hrne
  have hC2 := hasFDerivAt_extC2 (Hv := Hfun g t) (z := z) hrad hrne
  have hEta := hasFDerivAt_coord3 (z := z)
  have hB := hasFDerivAt_coord4 (z := z)
  have h := (hC2.mul hB).sub (hC1.mul hEta)
  have hfun : (fun w : Vec4 => (extendedVec g t w).2.2.2) =ᶠ[𝓝 z]
      fun w => extC2 w.1 w.2.1 (Hfun g t) * w.2.2.2 -
        extC1 w.1 w.2.1 (Hfun g t) * w.2.2.1 := by
    have hcont : Continuous
        (fun w : Vec4 => (w.1, w.2.1, Hfun g t)) := by fun_prop
    have hopen : IsOpen
        {w : Vec4 | (w.1, w.2.1, Hfun g t) ∈ flowDomain3} :=
      isOpen_flowDomain3.preimage hcont
    filter_upwards [hopen.mem_nhds hz] with w hw
    have hr : 0 < w.1 := by linarith [hw.1.1]
    have hrad' : 0 < w.2.1 ^ 2 - 4 * A * b * Hfun g t :=
      radicand_pos_big (mem_Jbig_of_mem_flowDomain3 hw) (mem_Hbig_of_mem_flowDomain3 hw)
    have hdne : dDisc w.2.1 (Hfun g t) ≠ 0 := (Real.sqrt_pos.mpr hrad').ne'
    rw [extendedVec, flowJac_apply_formula hr hrad']
    simp [extC1, extC2]
    field_simp [hr.ne', hdne]
  have h' := h.congr_of_eventuallyEq hfun
  refine h'.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp [row_apply, coord1, coord2, coord3, coord4]
  ring

lemma fderiv_extendedVec_third_apply {g : ℝ → ℝ} {t : ℝ} {z : Vec4}
    (hz : (z.1, z.2.1, Hfun g t) ∈ flowDomain3) (w : Vec4) :
    (fderiv ℝ (extendedVec g t) z w).2.2.1 =
      row 0
        (z.2.2.2 * uOverD z.2.1 (Hfun g t) *
          (1 / dDisc z.2.1 (Hfun g t) +
            z.2.1 / (dDisc z.2.1 (Hfun g t)) ^ 2)) 0
        (-uOverD z.2.1 (Hfun g t)) w := by
  have hF : HasFDerivAt (extendedVec g t) (fderiv ℝ (extendedVec g t) z) z :=
    (differentiableAt_extendedVec hz).hasFDerivAt
  have hcomp := (hasFDerivAt_coord3 (extendedVec g t z)).comp z hF
  have hthird := hasFDerivAt_extendedVec_third (g := g) (t := t) (z := z) hz
  have hEq := hcomp.unique hthird
  have hEval := congrArg (fun L : Vec4 →L[ℝ] ℝ => L w) hEq
  simpa [coord3] using hEval

lemma fderiv_extendedVec_fourth_apply {g : ℝ → ℝ} {t : ℝ} {z : Vec4}
    (hz : (z.1, z.2.1, Hfun g t) ∈ flowDomain3) (w : Vec4) :
    (fderiv ℝ (extendedVec g t) z w).2.2.2 =
      row
        (-(extC2 z.1 z.2.1 (Hfun g t) / z.1) * z.2.2.2 +
          2 * (extC1 z.1 z.2.1 (Hfun g t) / z.1) * z.2.2.1)
        (-(extC2 z.1 z.2.1 (Hfun g t)) *
            (2 / dDisc z.2.1 (Hfun g t) +
              z.2.1 / (dDisc z.2.1 (Hfun g t)) ^ 2) * z.2.2.2 -
          (extC2 z.1 z.2.1 (Hfun g t) / z.1) * z.2.2.1)
        (-(extC1 z.1 z.2.1 (Hfun g t)))
        (extC2 z.1 z.2.1 (Hfun g t)) w := by
  have hF : HasFDerivAt (extendedVec g t) (fderiv ℝ (extendedVec g t) z) z :=
    (differentiableAt_extendedVec hz).hasFDerivAt
  have hcomp := (hasFDerivAt_coord4 (extendedVec g t z)).comp z hF
  have hfourth := hasFDerivAt_extendedVec_fourth (g := g) (t := t) (z := z) hz
  have hEq := hcomp.unique hfourth
  have hEval := congrArg (fun L : Vec4 →L[ℝ] ℝ => L w) hEq
  simpa [coord4] using hEval

/-- 由扩展线性化轨道 `Z` 构成的二阶变分比 `E = (Z_B η - B Z_η)/η³`。 -/
noncomputable def variationRatio (X Z : ℝ → Vec4) (t : ℝ) : ℝ :=
  ((Z t).2.2.2 * (X t).2.2.1 - (X t).2.2.2 * (Z t).2.2.1) /
    ((X t).2.2.1) ^ 3

/-- 把 `secondVariationDot` 用扩展向量场的系数 `extC1, extC2, uOverD` 重写。 -/
private lemma secondVariationDot_eq_concise {r J H η B E : ℝ}
    (hr : r ≠ 0) (hd : dDisc J H ≠ 0) (hη : η ≠ 0)
    (hrel : dDisc J H + 2 * uSmall J H - J = b * uSmall J H) :
    secondVariationDot r J H (B / η) E =
      extC2 r J H * E + 3 * uOverD J H * (B / η) * E -
        2 * extC2 r J H * (B / η) / r + 2 * extC1 r J H / r -
        extC2 r J H * (2 / dDisc J H + J / (dDisc J H) ^ 2) * (B / η) ^ 2 -
        uOverD J H * (1 / dDisc J H + J / (dDisc J H) ^ 2) * (B / η) ^ 3 := by
  unfold secondVariationDot varLr varLJ varL varA1 varW extC1 extC2 uOverD
  have hb : b = (2 : ℝ) / 7 := rfl
  rw [hb]
  set u : ℝ := uSmall J H
  set d : ℝ := dDisc J H
  set Jv : ℝ := J
  have hrel' : d + 2 * u - Jv = (2 : ℝ) / 7 * u := by
    simpa [u, d, Jv, hb] using hrel
  have hJ : Jv = d + (2 - (2 : ℝ) / 7) * u := by linarith [hrel']
  have hd' : d ≠ 0 := by simpa [d] using hd
  rw [hJ]
  field_simp [hr, hd', hη]
  ring

/-- 若 `X` 解扩展系统、`Z` 解其线性化，并且 `Z` 的前两个分量沿
`(η,B)`（即 `Z=(η,B,·,·)`，这正是真实参数流中 `Z=∂ₛX` 的情形），则
`E = (Z_B η - B Z_η)/η³` 满足二阶变分方程。 -/
theorem hasDerivAt_variationRatio {g : ℝ → ℝ} {X Z : ℝ → Vec4} {t : ℝ}
    (hX : HasDerivAt X (extendedVec g t (X t)) t)
    (hZ : HasDerivAt Z (fderiv ℝ (extendedVec g t) (X t) (Z t)) t)
    (hz : ((X t).1, (X t).2.1, Hfun g t) ∈ flowDomain3)
    (hη : (X t).2.2.1 ≠ 0)
    (hza : (Z t).1 = (X t).2.2.1)
    (hzb : (Z t).2.1 = (X t).2.2.2) :
    HasDerivAt (variationRatio X Z)
      (secondVariationDot (X t).1 (X t).2.1 (Hfun g t)
        ((X t).2.2.2 / (X t).2.2.1) (variationRatio X Z t)) t := by
  let H : ℝ := Hfun g t
  let r : ℝ := (X t).1
  let J : ℝ := (X t).2.1
  let η : ℝ := (X t).2.2.1
  let B : ℝ := (X t).2.2.2
  let p : ℝ := (Z t).2.2.1
  let q : ℝ := (Z t).2.2.2
  have hηne : η ≠ 0 := by simpa [η] using hη
  have hza' : (Z t).1 = η := by simpa [η] using hza
  have hzb' : (Z t).2.1 = B := by simpa [B] using hzb
  have hrad : 0 < J ^ 2 - 4 * A * b * H := by
    simpa [r, J, H] using
      (radicand_pos_big (mem_Jbig_of_mem_flowDomain3 hz)
        (mem_Hbig_of_mem_flowDomain3 hz))
  have hrpos : 0 < r := by
    have h := hz.1.1
    dsimp [r]
    linarith
  have hrne : r ≠ 0 := hrpos.ne'
  have hdpos : 0 < dDisc J H := Real.sqrt_pos.mpr hrad
  have hdne : dDisc J H ≠ 0 := hdpos.ne'
  have hr0 : (X t).1 ≠ 0 := by simpa [r] using hrne
  have hJ0 : (X t).2.1 = J := rfl
  have hη0 : (X t).2.2.1 = η := rfl
  have hB0 : (X t).2.2.2 = B := rfl
  have hp0 : (Z t).2.2.1 = p := rfl
  have hq0 : (Z t).2.2.2 = q := rfl
  -- 轨道分量导数
  have hXr : HasDerivAt (fun τ => (X τ).1) (uSmall J H) t := by
    have h := hX.hasFDerivAt.fst.hasDerivAt
    simpa [r, J, H, extendedVec, odeVec] using h
  have hXJ : HasDerivAt (fun τ => (X τ).2.1)
      (2 * uSmall J H * (J - uSmall J H) / r) t := by
    have h := hX.hasFDerivAt.snd.fst.hasDerivAt
    simpa [r, J, H, extendedVec, odeVec] using h
  have hXη : HasDerivAt (fun τ => (X τ).2.2.1) (-uOverD J H * B) t := by
    have h : HasDerivAt (fun τ => (X τ).2.2.1)
        ((extendedVec g t (X t)).2.2.1) t := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        using hX.hasFDerivAt.snd.snd.fst.hasDerivAt
    refine h.congr_deriv ?_
    simp [r, J, H, η, B, extendedVec, flowJac, flowJacFst, uOverD]
  have hXB : HasDerivAt (fun τ => (X τ).2.2.2)
      (extC2 r J H * B - extC1 r J H * η) t := by
    have h : HasDerivAt (fun τ => (X τ).2.2.2)
        ((extendedVec g t (X t)).2.2.2) t := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        using hX.hasFDerivAt.snd.snd.snd.hasDerivAt
    refine h.congr_deriv ?_
    simp only [extendedVec]
    change (flowJac r J H (η, B)).2 = extC2 r J H * B - extC1 r J H * η
    rw [flowJac_apply_formula hrpos hrad]
    simp [extC1, extC2, r, J, H, η, B]
    field_simp [hrne, hdne]
  let p' : ℝ := B ^ 2 * uOverD J H *
      (1 / dDisc J H + J / (dDisc J H) ^ 2) - uOverD J H * q
  let q' : ℝ := -(2 * extC2 r J H / r) * B * η +
      2 * (extC1 r J H / r) * η ^ 2 -
      extC2 r J H * (2 / dDisc J H + J / (dDisc J H) ^ 2) * B ^ 2 -
      extC1 r J H * p + extC2 r J H * q
  -- 线性化分量导数
  have hp : HasDerivAt (fun τ => (Z τ).2.2.1)
      p' t := by
    have h : HasDerivAt (fun τ => (Z τ).2.2.1)
        ((fderiv ℝ (extendedVec g t) (X t) (Z t)).2.2.1) t := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        using hZ.hasFDerivAt.snd.snd.fst.hasDerivAt
    refine h.congr_deriv ?_
    rw [fderiv_extendedVec_third_apply (g := g) (t := t) (z := X t) hz (Z t)]
    simp only [row_apply]
    rw [hzb']
    simp [p', r, J, H, B, q]
    ring
  have hq : HasDerivAt (fun τ => (Z τ).2.2.2)
      q' t := by
    have h : HasDerivAt (fun τ => (Z τ).2.2.2)
        ((fderiv ℝ (extendedVec g t) (X t) (Z t)).2.2.2) t := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        using hZ.hasFDerivAt.snd.snd.snd.hasDerivAt
    refine h.congr_deriv ?_
    rw [fderiv_extendedVec_fourth_apply (g := g) (t := t) (z := X t) hz (Z t)]
    simp only [row_apply]
    rw [hza', hzb']
    simp [q', r, J, H, η, B, p, q]
    ring
  -- 商的导数
  have hnum : HasDerivAt
      (fun τ => (Z τ).2.2.2 * (X τ).2.2.1 - (X τ).2.2.2 * (Z τ).2.2.1)
      (q' * η + q * (-uOverD J H * B) -
        (extC2 r J H * B - extC1 r J H * η) * p -
        B * p') t := by
    have h := (hq.mul hXη).sub (hXB.mul hp)
    refine h.congr_deriv ?_
    simp [p', q']
    ring
  have hden : HasDerivAt (fun τ => ((X τ).2.2.1) ^ 3)
      (3 * η ^ 2 * (-uOverD J H * B)) t := by
    have h := hXη.pow 3
    refine h.congr_deriv ?_
    simp [η]
  have hE := hnum.div hden (pow_ne_zero 3 hηne)
  refine hE.congr_deriv ?_
  rw [secondVariationDot_eq_concise (r := (X t).1) (J := (X t).2.1)
    (H := Hfun g t) (η := (X t).2.2.1) (B := (X t).2.2.2)
    (E := variationRatio X Z t)
    (by simpa [r] using hrne)
    (by simpa [J, H] using hdne)
    (by simpa [η] using hηne)
    (by simpa [J, H] using dDisc_add_two_u_sub_J' J H)]
  simp only [variationRatio, H, r, J, η, B, p, q, p', q']
  field_simp [hηne, hrne, hdne]
  ring

/-- 一阶线性方程 `y' = a(t) y + c(t)` 在闭区间 `[0,T]` 上的唯一性：
两个连续解有相同初值即相等。证明用积分因子。 -/
theorem linear_ode_unique {a c E1 E2 : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T)
    (ha : ContinuousOn a (Icc 0 T))
    (hE1cont : ContinuousOn E1 (Icc 0 T))
    (hE2cont : ContinuousOn E2 (Icc 0 T))
    (hE1 : ∀ t ∈ Ioo 0 T, HasDerivAt E1 (a t * E1 t + c t) t)
    (hE2 : ∀ t ∈ Ioo 0 T, HasDerivAt E2 (a t * E2 t + c t) t)
    (h0 : E1 0 = E2 0) :
    ∀ t ∈ Icc 0 T, E1 t = E2 t := by
  let D : ℝ → ℝ := fun t => E1 t - E2 t
  have hDcont : ContinuousOn D (Icc 0 T) := hE1cont.sub hE2cont
  have hD0 : D 0 = 0 := by simp [D, h0]
  have hDder : ∀ t ∈ Ioo 0 T, HasDerivAt D (a t * D t) t := by
    intro t ht
    have h := (hE1 t ht).sub (hE2 t ht)
    refine h.congr_deriv ?_
    simp [D]
    ring
  let φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, a s
  have hφcont : ContinuousOn φ (Icc 0 T) := by
    have hAint : IntegrableOn a (uIcc (0 : ℝ) T) volume := by
      rw [uIcc_of_le (le_of_lt hT)]
      exact ha.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (f := a) (a := (0 : ℝ)) (b := T) hAint
    simpa [φ, uIcc_of_le (le_of_lt hT)] using hprim
  have hφder : ∀ t ∈ Ioo 0 T, HasDerivAt φ (a t) t := by
    intro t ht
    have hI : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le (le_of_lt ht.1)]
      intro x hx
      exact ⟨hx.1, le_trans hx.2 (le_of_lt ht.2)⟩
    have hAmem : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hAat : ContinuousAt a t := ha.continuousAt hAmem
    have hAint : IntervalIntegrable a volume (0 : ℝ) t :=
      (ha.mono hI).intervalIntegrable
    have hIoo : Ioo (0 : ℝ) T ⊆ Icc 0 T := by
      intro x hx
      exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hAmeas : StronglyMeasurableAtFilter a (𝓝 t) volume :=
      (ha.mono hIoo).stronglyMeasurableAtFilter
        isOpen_Ioo t ht
    simpa [φ] using
      (intervalIntegral.integral_hasDerivAt_right (f := a) (a := (0 : ℝ)) (b := t)
        hAint hAmeas hAat)
  let F : ℝ → ℝ := fun t => Real.exp (-(φ t)) * D t
  have hFcont : ContinuousOn F (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn hφcont.neg).mul hDcont
  have hFder : ∀ t ∈ Ioo 0 T, HasDerivAt F 0 t := by
    intro t ht
    have hExp : HasDerivAt (fun x => Real.exp (-(φ x)))
        (Real.exp (-(φ t)) * (-(a t))) t := (hφder t ht).neg.exp
    have h := hExp.mul (hDder t ht)
    refine h.congr_deriv ?_
    simp [F]
    ring
  have hFmono : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x ≤ y → F x = F y := by
    intro x hx y hy hxy
    rcases lt_or_eq_of_le hxy with hlt | heq
    · have hcont : ContinuousOn F (Icc x y) :=
        hFcont.mono (fun z hz => ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩)
      have hder : ∀ z ∈ Ioo x y, HasDerivAt F (0 : ℝ) z := by
        intro z hz
        exact hFder z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
      obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0 : ℝ)) hlt hcont hder
      have hnum : F y - F x = 0 := by
        have hne : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        field_simp [hne] at hcEq
        simpa using hcEq.symm
      linarith
    · rw [heq]
  have hFzero : ∀ t ∈ Icc 0 T, F t = 0 := by
    intro t ht
    have hFt : F t = F 0 :=
      (hFmono 0 ⟨le_rfl, le_of_lt hT⟩ t ht ht.1).symm
    have hF0 : F 0 = 0 := by simp [F, φ, hD0]
    rw [hFt, hF0]
  intro t ht
  have hFt := hFzero t ht
  have hExpne : Real.exp (-(φ t)) ≠ 0 := (Real.exp_pos _).ne'
  have hDzero : D t = 0 := by
    have : Real.exp (-(φ t)) * D t = 0 := by simpa [F] using hFt
    exact (mul_eq_zero.mp this).resolve_left hExpne
  dsimp [D] at hDzero
  linarith

/-- 真实出口数据 `(exitR,exitJ,exitParamEta,exitParamB)` 在出口之前满足扩展系统。 -/
lemma hasDerivAt_exitData_orbit {g : ℝ → ℝ} {s0 T : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hTle : T ≤ exitTime g s0) :
    ∀ t ∈ Ioo 0 T,
      HasDerivAt
        (fun τ => (exitR g s0 τ, exitJ g s0 τ, exitParamEta g s0 τ,
          exitParamB g s0 τ))
        (extendedVec g t
          (exitR g s0 t, exitJ g s0 t, exitParamEta g s0 t,
            exitParamB g s0 t)) t := by
  intro t ht
  have ht_exit : t < exitTime g s0 := lt_of_lt_of_le ht.2 hTle
  have hS := sensitivityData_at_exit (g := g) (s0 := s0) hs0 hg
  have hpost := hS.hpost
  have htIco : t ∈ Ico (0 : ℝ) (exitTime g s0) := ⟨le_of_lt ht.1, ht_exit⟩
  have htIcc : t ∈ Icc (0 : ℝ) (exitTime g s0) := ⟨le_of_lt ht.1, le_of_lt ht_exit⟩
  have hR : HasDerivAt (exitR g s0)
      (uSmall (exitJ g s0 t) (Hfun g t)) t :=
    (hpost.hr_ode t htIco).hasDerivAt (Icc_mem_nhds ht.1 ht_exit)
  have hJ : HasDerivAt (exitJ g s0)
      (2 * uSmall (exitJ g s0 t) (Hfun g t) *
          (exitJ g s0 t - uSmall (exitJ g s0 t) (Hfun g t)) /
        exitR g s0 t) t :=
    (hpost.hJ_ode t htIco).hasDerivAt (Icc_mem_nhds ht.1 ht_exit)
  have hη : HasDerivAt (exitParamEta g s0)
      (varEtaDot (exitJ g s0 t) (Hfun g t) (exitParamB g s0 t)) t :=
    (hS.heta_ode t ⟨ht.1, ht_exit⟩).hasDerivAt (Icc_mem_nhds ht.1 ht_exit)
  have hB : HasDerivAt (exitParamB g s0)
      (varBDot (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
        (exitParamEta g s0 t) (exitParamB g s0 t)) t :=
    (hS.hB_ode t ⟨ht.1, ht_exit⟩).hasDerivAt (Icc_mem_nhds ht.1 ht_exit)
  have hpair := hR.prodMk (hJ.prodMk (hη.prodMk hB))
  refine hpair.congr_deriv ?_
  have hrpos : 0 < exitR g s0 t := hS.r_pos htIcc
  have hJbox : exitJ g s0 t ∈ Jbox := by
    have hb := postshock_bounds hpost t htIcc
    refine ⟨hb.1, ?_⟩
    have h373 : (343 / 100 : ℝ) < jHi := by norm_num [jHi]
    linarith [hb.2.1]
  have hrad : 0 < (exitJ g s0 t) ^ 2 - 4 * A * b * Hfun g t :=
    radicand_pos_of_mem_Jbox hJbox (Hfun_bounds hg ht.1.le)
  simp only [extendedVec, odeVec, flowJac_apply_formula hrpos hrad,
    varEtaDot, varBDot, varA1, varF, varW]
  ring

/-- **二阶变分识别定理**：若扩展系统轨道 `X` 与真实出口数据
`(exitR,exitJ,exitParamEta,exitParamB)` 一致，`Z` 是其线性化解且
`Z=(η,B,·,·)`，则 `E=(Z_Bη-BZ_η)/η³` 与 `secondVariationE` 在 `[0,T]` 上
相等。这里只假设 ODE 在开区间 `(0,T)` 上成立，端点由连续性得到。 -/
theorem variationRatio_eq_secondVariationE {g : ℝ → ℝ} {s0 T : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT0 : 0 ≤ T) (hTle : T ≤ exitTime g s0)
    {X Z : ℝ → Vec4}
    (hXeq : ∀ t ∈ Icc 0 T,
      X t = (exitR g s0 t, exitJ g s0 t, exitParamEta g s0 t,
        exitParamB g s0 t))
    (hZcont : ContinuousOn Z (Icc 0 T))
    (hXode : ∀ t ∈ Ioo 0 T, HasDerivAt X (extendedVec g t (X t)) t)
    (hZode : ∀ t ∈ Ioo 0 T,
      HasDerivAt Z (fderiv ℝ (extendedVec g t) (X t) (Z t)) t)
    (hdom : ∀ t ∈ Ioo 0 T, ((X t).1, (X t).2.1, Hfun g t) ∈ flowDomain3)
    (hη : ∀ t ∈ Ioo 0 T, (X t).2.2.1 ≠ 0)
    (hza : ∀ t ∈ Ioo 0 T, (Z t).1 = (X t).2.2.1)
    (hzb : ∀ t ∈ Ioo 0 T, (Z t).2.1 = (X t).2.2.2)
    (hE0 : variationRatio X Z 0 = jUpSecondDeriv s0) :
    ∀ t ∈ Icc 0 T, variationRatio X Z t = secondVariationE g s0 t := by
  rcases eq_or_lt_of_le hT0 with hTzero | hTpos
  · subst hTzero
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hE0, secondVariationE_zero]
  · have hS := sensitivityData_at_exit (g := g) (s0 := s0) hs0 hg
    have hsub : Icc (0 : ℝ) T ⊆ Icc 0 (exitTime g s0) := Icc_subset_Icc_right hTle
    have hRcont : ContinuousOn (exitR g s0) (Icc 0 T) :=
      hS.hpost.hr_cont.mono hsub
    have hJcont : ContinuousOn (exitJ g s0) (Icc 0 T) :=
      hS.hpost.hJ_cont.mono hsub
    have hηcont : ContinuousOn (exitParamEta g s0) (Icc 0 T) :=
      hS.heta_cont.mono hsub
    have hBcont : ContinuousOn (exitParamB g s0) (Icc 0 T) :=
      hS.hB_cont.mono hsub
    have hXbase : ContinuousOn
        (fun t => (exitR g s0 t, exitJ g s0 t, exitParamEta g s0 t,
          exitParamB g s0 t)) (Icc 0 T) :=
      hRcont.prodMk (hJcont.prodMk (hηcont.prodMk hBcont))
    have hXcont : ContinuousOn X (Icc 0 T) :=
      hXbase.congr (fun t ht => hXeq t ht)
    have hXηcont : ContinuousOn (fun t => (X t).2.2.1) (Icc 0 T) := by
      have := hXcont.snd.snd.fst
      simpa using this
    have hXBcont : ContinuousOn (fun t => (X t).2.2.2) (Icc 0 T) := by
      have := hXcont.snd.snd.snd
      simpa using this
    have hZηcont : ContinuousOn (fun t => (Z t).2.2.1) (Icc 0 T) := by
      have := hZcont.snd.snd.fst
      simpa using this
    have hZBcont : ContinuousOn (fun t => (Z t).2.2.2) (Icc 0 T) := by
      have := hZcont.snd.snd.snd
      simpa using this
    have hηne : ∀ t ∈ Icc 0 T, (X t).2.2.1 ≠ 0 := by
      intro t ht
      have ht' : t ∈ Icc 0 (exitTime g s0) := hsub ht
      have hpos : 0 < exitParamEta g s0 t := hS.eta_pos ht'
      rw [hXeq t ht]
      exact hpos.ne'
    have hE1cont : ContinuousOn (variationRatio X Z) (Icc 0 T) := by
      have hnum : ContinuousOn
          (fun t => (Z t).2.2.2 * (X t).2.2.1 - (X t).2.2.2 * (Z t).2.2.1)
          (Icc 0 T) :=
        (hZBcont.mul hXηcont).sub (hXBcont.mul hZηcont)
      have hden : ContinuousOn (fun t => ((X t).2.2.1) ^ 3) (Icc 0 T) :=
        hXηcont.pow 3
      have hdenne : ∀ t ∈ Icc 0 T, ((X t).2.2.1) ^ 3 ≠ 0 :=
        fun t ht => pow_ne_zero 3 (hηne t ht)
      exact (hnum.div hden hdenne).congr (fun t _ => rfl)
    have hE2cont : ContinuousOn (secondVariationE g s0) (Icc 0 T) :=
      (continuousOn_secondVariationE hs0 hg).mono hsub
    have hAcont : ContinuousOn (secondVariationCoeffA g s0) (Icc 0 T) :=
      (continuousOn_secondVariationCoeff hs0 hg).1.mono hsub
    have hE1der : ∀ t ∈ Ioo 0 T,
        HasDerivAt (variationRatio X Z)
          (secondVariationCoeffA g s0 t * variationRatio X Z t +
            secondVariationCoeffC g s0 t) t := by
      intro t ht
      have hdecode := hasDerivAt_variationRatio (g := g) (X := X) (Z := Z)
        (hX := hXode t ht) (hZ := hZode t ht) (hz := hdom t ht)
        (hη := hη t ht) (hza := hza t ht) (hzb := hzb t ht)
      refine hdecode.congr_deriv ?_
      have htIcc : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [hXeq t htIcc, secondVariationDot_eq_coeff]
    have hE2der : ∀ t ∈ Ioo 0 T,
        HasDerivAt (secondVariationE g s0)
          (secondVariationCoeffA g s0 t * secondVariationE g s0 t +
            secondVariationCoeffC g s0 t) t := by
      intro t ht
      have htexit : t < exitTime g s0 := lt_of_lt_of_le ht.2 hTle
      have h := secondVariationE_hasDerivAt hs0 hg ht.1 htexit
      refine h.congr_deriv ?_
      rw [secondVariationDot_eq_coeff]
    have h0 : variationRatio X Z 0 = secondVariationE g s0 0 := by
      rw [hE0, secondVariationE_zero]
    exact linear_ode_unique hTpos hAcont hE1cont hE2cont hE1der hE2der h0

end TransonicReaction
