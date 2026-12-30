import TransonicVerification.Model.SecondVariationInstance
import TransonicVerification.Model.ShortTimeBounds
import TransonicVerification.Model.SecondDerivative
import TransonicVerification.Model.UpstreamDeriv
import TransonicVerification.Model.VariationBounds
import TransonicVerification.Model.StateBounds

set_option maxHeartbeats 1600000

noncomputable section

namespace TransonicReaction

open Real Set Filter Function MeasureTheory
open scoped Topology NNReal

/-! ### `jUp` 的二阶导数显式公式与短时界 -/

lemma hasDerivAt_jUpDerivFormula {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) R) :
    HasDerivAt jUpDerivFormula
      (-(2 * (9 - (Uup r) ^ 2) * (9 + 8 * (Uup r) ^ 2)) /
        (21 * r ^ 2 * Uup r * (2 * (Uup r) ^ 2 - 3))) r := by
  set U := Uup r with hUdef
  have hUmem : U ∈ Ioo (2 : ℝ) (Real.sqrt 5) := Uup_mem_Ioo_of_mem_Ioo hr
  have hrpos : 0 < r := by linarith [hr.1]
  have hUpos : 0 < U := by linarith [hUmem.1]
  have h23pos : 0 < 2 * U ^ 2 - 3 := by nlinarith [hUmem.1]
  have hU23ne : 2 * U ^ 2 - 3 ≠ 0 := h23pos.ne'
  have hUne : U ≠ 0 := hUpos.ne'
  have hrne : r ≠ 0 := hrpos.ne'
  let U' : ℝ := 2 * U * (9 - U ^ 2) / (3 * r * (2 * U ^ 2 - 3))
  have hUup : HasDerivAt Uup U' r := by
    simpa [U', U] using Uup_hasDerivAt hr
  have hev : (fun x : ℝ => 2 * (9 - Uup x * Uup x) / (7 * x * Uup x)) =ᶠ[𝓝 r] jUpDerivFormula := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    have hxpos : x ≠ 0 := by linarith [hx.1]
    have hUxpos : Uup x ≠ 0 := by
      have h := (Uup_mem_Ioo_of_mem_Ioo hx).1
      linarith
    unfold jUpDerivFormula gamma
    field_simp [hxpos, hUxpos]
  have hsq : HasDerivAt (fun x : ℝ => Uup x * Uup x) (2 * U * U') r := by
    have h := hUup.mul hUup
    convert h using 1 <;> ring
  have hnum : HasDerivAt (fun x : ℝ => 2 * (9 - Uup x * Uup x)) (-4 * U * U') r := by
    have h := ((hasDerivAt_const r (9 : ℝ)).sub hsq).const_mul (2 : ℝ)
    convert h using 1 <;> ring
  have hden : HasDerivAt (fun x : ℝ => 7 * x * Uup x) (7 * (U + r * U')) r := by
    have h7x : HasDerivAt (fun x : ℝ => 7 * x) 7 r := by
      simpa using (hasDerivAt_id r).const_mul (7 : ℝ)
    have h := h7x.mul hUup
    convert h using 1 <;> ring
  have h7rUne : (7 : ℝ) * r * U ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hrne) hUne
  have hquot := hnum.div hden h7rUne
  have hquot' : HasDerivAt jUpDerivFormula
      (((-4 * U * U') * (7 * r * U) - 2 * (9 - U ^ 2) * (7 * (U + r * U'))) /
        (7 * r * U) ^ 2) r :=
    by
      have h := hquot.congr_of_eventuallyEq hev.symm
      simpa only [← hUdef, sq] using h
  refine hquot'.congr_deriv ?_
  have hB : (7 * r * U) ^ 2 ≠ 0 := pow_ne_zero 2 h7rUne
  have hD : 21 * r ^ 2 * U * (2 * U ^ 2 - 3) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hrne)) hUne) hU23ne
  rw [div_eq_div_iff hB hD]
  dsimp only [U']
  field_simp [hrne, hUne, hU23ne]
  have hDne : U ^ 2 * 2 - 3 ≠ 0 := by linarith [h23pos]
  field_simp [hDne]
  ring

/-- `jUp` 的二阶导数闭式。 -/
lemma jUpSecondDeriv_formula {s : ℝ} (hs : s ∈ Ioo (1 : ℝ) R) :
    jUpSecondDeriv s =
      -(2 * (9 - (Uup s) ^ 2) * (9 + 8 * (Uup s) ^ 2)) /
        (21 * s ^ 2 * Uup s * (2 * (Uup s) ^ 2 - 3)) := by
  have h1 : HasDerivAt (fun x => deriv jUp x) (jUpSecondDeriv s) s :=
    hasDerivAt_deriv_jUp hs
  have h2 : HasDerivAt jUpDerivFormula
      (-(2 * (9 - (Uup s) ^ 2) * (9 + 8 * (Uup s) ^ 2)) /
        (21 * s ^ 2 * Uup s * (2 * (Uup s) ^ 2 - 3))) s :=
    hasDerivAt_jUpDerivFormula hs
  have hev : (fun x => deriv jUp x) =ᶠ[𝓝 s] jUpDerivFormula :=
    jUp_deriv_eventuallyEq_formula hs
  have h2' : HasDerivAt (fun x => deriv jUp x)
      (-(2 * (9 - (Uup s) ^ 2) * (9 + 8 * (Uup s) ^ 2)) /
        (21 * s ^ 2 * Uup s * (2 * (Uup s) ^ 2 - 3))) s :=
    h2.congr_of_eventuallyEq hev
  exact h1.unique h2'

/-- 当 `s > 123/100` 时，`|jUpSecondDeriv s| < 2`。 -/
lemma jUpSecondDeriv_abs_lt_two_of_short {s : ℝ} (hs : s ∈ Ioo (1 : ℝ) R)
    (hsgt : (123 / 100 : ℝ) < s) : |jUpSecondDeriv s| < 2 := by
  rw [jUpSecondDeriv_formula hs]
  set U := Uup s with hU
  have hUmem : U ∈ Ioo (2 : ℝ) (Real.sqrt 5) := Uup_mem_Ioo_of_mem_Ioo hs
  have hU2gt4 : (4 : ℝ) < U ^ 2 := by nlinarith [hUmem.1]
  have hU2lt5 : U ^ 2 < (5 : ℝ) := by
    have h5 : (Real.sqrt 5) ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    have hpow : U ^ 2 < (Real.sqrt 5) ^ 2 :=
      pow_lt_pow_left₀ hUmem.2 (by linarith [hUmem.1]) (by norm_num : (2 : ℕ) ≠ 0)
    nlinarith [hpow, h5]
  have hs_gt : (6 / 5 : ℝ) < s := by linarith
  have hs_pos : 0 < s := by linarith
  have hs2gt : (6 / 5 : ℝ) ^ 2 < s ^ 2 := by
    have h := pow_lt_pow_left₀ hs_gt (by norm_num : (0 : ℝ) ≤ 6 / 5) (by norm_num : (2 : ℕ) ≠ 0)
    simpa using h
  have h23gt : (5 : ℝ) < 2 * U ^ 2 - 3 := by linarith
  have hUpos : 0 < U := by linarith [hUmem.1]
  have hs2pos : 0 < s ^ 2 := by positivity
  have hnum_lt : 2 * (9 - U ^ 2) * (9 + 8 * U ^ 2) < (490 : ℝ) := by
    have h1 : 9 - U ^ 2 < 5 := by linarith
    have h2 : 9 + 8 * U ^ 2 < 49 := by linarith
    have h1p : 0 < 9 - U ^ 2 := by linarith
    have h2p : 0 < 9 + 8 * U ^ 2 := by linarith
    have ha : 2 * (9 - U ^ 2) < 2 * 5 := mul_lt_mul_of_pos_left h1 (by norm_num)
    have hb : 2 * (9 - U ^ 2) * (9 + 8 * U ^ 2) < (2 * 5) * (9 + 8 * U ^ 2) :=
      mul_lt_mul_of_pos_right ha h2p
    have hc : (2 * 5) * (9 + 8 * U ^ 2) < (2 * 5) * 49 :=
      mul_lt_mul_of_pos_left h2 (by norm_num)
    linarith
  have hden_gt : 21 * (6 / 5 : ℝ) ^ 2 * 2 * 5 < 21 * s ^ 2 * U * (2 * U ^ 2 - 3) := by
    have h1 : (6 / 5 : ℝ) ^ 2 * 2 < s ^ 2 * U := by
      have ha : (6 / 5 : ℝ) ^ 2 * 2 < s ^ 2 * 2 := mul_lt_mul_of_pos_right hs2gt (by norm_num)
      have hb : s ^ 2 * 2 < s ^ 2 * U := mul_lt_mul_of_pos_left hUmem.1 hs2pos
      exact ha.trans hb
    have h2 : (6 / 5 : ℝ) ^ 2 * 2 * 5 < s ^ 2 * U * 5 :=
      mul_lt_mul_of_pos_right h1 (by norm_num)
    have h3 : s ^ 2 * U * 5 < s ^ 2 * U * (2 * U ^ 2 - 3) :=
      mul_lt_mul_of_pos_left h23gt (by positivity)
    have h4 : 21 * ((6 / 5 : ℝ) ^ 2 * 2 * 5) < 21 * (s ^ 2 * U * (2 * U ^ 2 - 3)) :=
      mul_lt_mul_of_pos_left (h2.trans h3) (by norm_num)
    nlinarith [h4]
  have hnum_pos : 0 < 2 * (9 - U ^ 2) * (9 + 8 * U ^ 2) := by
    have h1 : 0 < 9 - U ^ 2 := by linarith
    have h2 : 0 < 9 + 8 * U ^ 2 := by linarith
    positivity
  have hden_pos : 0 < 21 * s ^ 2 * U * (2 * U ^ 2 - 3) := by
    have h23 : 0 < 2 * U ^ 2 - 3 := by linarith
    positivity
  have habs : |-(2 * (9 - U ^ 2) * (9 + 8 * U ^ 2)) /
        (21 * s ^ 2 * U * (2 * U ^ 2 - 3))|
      = 2 * (9 - U ^ 2) * (9 + 8 * U ^ 2) /
        (21 * s ^ 2 * U * (2 * U ^ 2 - 3)) := by
    rw [abs_div, abs_neg, abs_of_pos hnum_pos, abs_of_pos hden_pos]
  rw [habs]
  apply (div_lt_iff₀ hden_pos).2
  nlinarith [hnum_lt, hden_gt]

/-! ### 标量系数的粗界 -/

lemma varLr_abs_le_15 {r Jv Hv β : ℝ}
    (hr1 : (1 : ℝ) < r) (hr0 : 0 < r)
    (ha1pos : 0 < varA1 r Jv Hv) (ha1lt : varA1 r Jv Hv < 573 / 1000)
    (hWpos : 0 < varW Jv Hv) (hWlt : varW Jv Hv < 343 / 100)
    (hβabs : |β| ≤ 4 / 5) : |varLr r Jv Hv β| ≤ 15 := by
  have hterm1 : |-varA1 r Jv Hv * β / r| ≤ 1 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos ha1pos, abs_of_pos hr0]
    have hnum : varA1 r Jv Hv * |β| ≤ (573 / 1000) * (4 / 5) :=
      mul_le_mul ha1lt.le hβabs (abs_nonneg _) (by norm_num)
    have hden : (1 : ℝ) ≤ r := le_of_lt hr1
    calc varA1 r Jv Hv * |β| / r
        ≤ (573 / 1000) * (4 / 5) / r :=
          div_le_div_of_nonneg_right hnum (le_of_lt hr0)
      _ ≤ (573 / 1000) * (4 / 5) / 1 :=
          div_le_div_of_nonneg_left (by norm_num) zero_lt_one hden
      _ ≤ 1 := by norm_num
  have hr3gt : (1 : ℝ) < r ^ 3 := by
    have h := pow_lt_pow_left₀ hr1 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (3 : ℕ) ≠ 0)
    simpa using h
  have hterm2 : |4 * varW Jv Hv / r ^ 3| ≤ 14 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hWpos,
      abs_of_pos (pow_pos hr0 3)]
    have hnum : 4 * varW Jv Hv ≤ 4 * (343 / 100) :=
      mul_le_mul_of_nonneg_left hWlt.le (by norm_num)
    have hden : (1 : ℝ) ≤ r ^ 3 := le_of_lt hr3gt
    calc 4 * varW Jv Hv / r ^ 3
        ≤ 4 * (343 / 100) / r ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 4 * (343 / 100) / 1 :=
          div_le_div_of_nonneg_left (by norm_num) zero_lt_one hden
      _ ≤ 14 := by norm_num
  unfold varLr
  calc |-varA1 r Jv Hv * β / r + 4 * varW Jv Hv / r ^ 3|
      ≤ |-varA1 r Jv Hv * β / r| + |4 * varW Jv Hv / r ^ 3| := abs_add_le _ _
    _ ≤ 1 + 14 := add_le_add hterm1 hterm2
    _ = 15 := by norm_num

lemma varLJ_abs_le_14 {r Jv Hv β : ℝ}
    (hr1 : (1 : ℝ) < r) (hr0 : 0 < r)
    (hJ0 : 0 < Jv) (hJlt : Jv < 343 / 100)
    (hu0 : 0 < uSmall Jv Hv) (hu_lt : uSmall Jv Hv < 87 / 100)
    (hd0 : 0 < dDisc Jv Hv) (hd_lo : 869 / 1000 < dDisc Jv Hv)
    (ha1pos : 0 < varA1 r Jv Hv) (ha1lt : varA1 r Jv Hv < 573 / 1000)
    (hβabs : |β| ≤ 4 / 5) : |varLJ r Jv Hv β| ≤ 14 := by
  have hβ2 : β ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ) / 5)] using hβabs
  have hT1 : |-varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2) * β| ≤ 4 := by
    have hsum_pos : 0 < 1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2 := by
      apply add_pos
      · exact one_div_pos.mpr hd0
      · exact div_pos hJ0 (pow_pos hd0 2)
    have hsum_le : 1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2 ≤ 8 := by
      have h1 : 1 / dDisc Jv Hv ≤ 2 := by
        rw [div_le_iff₀ hd0]
        linarith [hd_lo]
      have h2 : Jv / (dDisc Jv Hv) ^ 2 ≤ 6 := by
        rw [div_le_iff₀ (pow_pos hd0 2)]
        have hd2 : (869 / 1000 : ℝ) ^ 2 < (dDisc Jv Hv) ^ 2 :=
          pow_lt_pow_left₀ hd_lo (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
        nlinarith [hd2, hJlt]
      linarith
    have ha1le : varA1 r Jv Hv ≤ 3 / 5 := by linarith
    have hEq : -varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2) * β =
        -(varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2)) * β := by ring
    rw [hEq, abs_mul, abs_neg, abs_of_pos (mul_pos ha1pos hsum_pos)]
    have hprod1 : varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2) ≤ (3 / 5) * 8 :=
      mul_le_mul ha1le hsum_le (le_of_lt hsum_pos) (by norm_num)
    have hprod2 : varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2) * |β| ≤
        ((3 / 5) * 8) * (4 / 5) :=
      mul_le_mul hprod1 hβabs (abs_nonneg _) (by norm_num)
    exact le_trans hprod2 (by norm_num)
  have hT2 : |-2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2| ≤ 6 := by
    have hud : uSmall Jv Hv / dDisc Jv Hv ≤ 2 := by
      rw [div_le_iff₀ hd0]
      linarith [hu_lt, hd_lo]
    have hsum : 1 + uSmall Jv Hv / dDisc Jv Hv ≤ 3 := by linarith
    have hsum_pos : 0 < 1 + uSmall Jv Hv / dDisc Jv Hv := by
      have hdiv : 0 ≤ uSmall Jv Hv / dDisc Jv Hv :=
        div_nonneg (le_of_lt hu0) (le_of_lt hd0)
      linarith
    have hr2gt : (1 : ℝ) < r ^ 2 := by
      have h := pow_lt_pow_left₀ hr1 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (2 : ℕ) ≠ 0)
      simpa using h
    have hnum_pos : 0 < 2 * (1 + uSmall Jv Hv / dDisc Jv Hv) :=
      mul_pos (by norm_num) hsum_pos
    have hEq : -2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2 =
        -(2 * (1 + uSmall Jv Hv / dDisc Jv Hv)) / r ^ 2 := by ring
    rw [hEq, abs_div, abs_neg, abs_of_pos hnum_pos, abs_of_pos (pow_pos hr0 2)]
    have hnum_le : 2 * (1 + uSmall Jv Hv / dDisc Jv Hv) ≤ 6 := by linarith
    calc 2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2
        ≤ 6 / r ^ 2 := div_le_div_of_nonneg_right hnum_le (pow_pos hr0 2).le
      _ ≤ 6 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one (le_of_lt hr2gt)
      _ = 6 := by norm_num
  have hT3 : |-β ^ 2 * Jv / (dDisc Jv Hv) ^ 3| ≤ 4 := by
    have hJd3 : Jv / (dDisc Jv Hv) ^ 3 ≤ 6 := by
      rw [div_le_iff₀ (pow_pos hd0 3)]
      have hd3 : (869 / 1000 : ℝ) ^ 3 < (dDisc Jv Hv) ^ 3 :=
        pow_lt_pow_left₀ hd_lo (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
      nlinarith [hd3, hJlt]
    have hJd3nonneg : 0 ≤ Jv / (dDisc Jv Hv) ^ 3 :=
      div_nonneg (le_of_lt hJ0) (le_of_lt (pow_pos hd0 3))
    have hβ2nonneg : 0 ≤ β ^ 2 := sq_nonneg β
    have hEq : -β ^ 2 * Jv / (dDisc Jv Hv) ^ 3 =
        -(β ^ 2 * (Jv / (dDisc Jv Hv) ^ 3)) := by ring
    rw [hEq, abs_neg, abs_mul, abs_of_nonneg hβ2nonneg, abs_of_nonneg hJd3nonneg]
    have hprod : β ^ 2 * (Jv / (dDisc Jv Hv) ^ 3) ≤ (4 / 5 : ℝ) ^ 2 * 6 :=
      mul_le_mul hβ2 hJd3 hJd3nonneg (by norm_num)
    exact le_trans hprod (by norm_num)
  have hEqLJ : varLJ r Jv Hv β =
      -varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2) * β +
        (-2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2) +
        (-β ^ 2 * Jv / (dDisc Jv Hv) ^ 3) := by
    unfold varLJ
    ring
  rw [hEqLJ]
  have htri1 : |-varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2) * β +
        (-2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2)| ≤
      |-varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2) * β| +
        |-2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2| :=
    abs_add_le _ _
  have htri2 : |-varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2) * β +
        (-2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2) +
        (-β ^ 2 * Jv / (dDisc Jv Hv) ^ 3)| ≤
      |-varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2) * β +
        (-2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2)| +
        |-β ^ 2 * Jv / (dDisc Jv Hv) ^ 3| :=
    abs_add_le _ _
  linarith

lemma varL_abs_le_9 {r Jv Hv β : ℝ}
    (hr1 : (1 : ℝ) < r) (hr0 : 0 < r)
    (hJv : 0 < Jv)
    (hWpos : 0 < varW Jv Hv) (hWlt : varW Jv Hv < 343 / 100)
    (hd0 : 0 < dDisc Jv Hv) (hd_lo : 869 / 1000 < dDisc Jv Hv)
    (ha1pos : 0 < varA1 r Jv Hv) (ha1lt : varA1 r Jv Hv < 573 / 1000)
    (hβabs : |β| ≤ 4 / 5) : |varL r Jv Hv β| ≤ 9 := by
  have hterm1 : |varA1 r Jv Hv * β| ≤ 1 := by
    rw [abs_mul, abs_of_pos ha1pos]
    have ha1le : varA1 r Jv Hv ≤ 3 / 5 := by linarith
    calc varA1 r Jv Hv * |β| ≤ (3 / 5) * (4 / 5) :=
        mul_le_mul ha1le hβabs (abs_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  have hterm2 : |-2 * varW Jv Hv / r ^ 2| ≤ 7 := by
    have hr2gt : (1 : ℝ) < r ^ 2 := by
      have h := pow_lt_pow_left₀ hr1 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (2 : ℕ) ≠ 0)
      simpa using h
    have hnum_pos : 0 < 2 * varW Jv Hv := mul_pos (by norm_num) hWpos
    have hEq : -2 * varW Jv Hv / r ^ 2 = -(2 * varW Jv Hv) / r ^ 2 := by ring
    rw [hEq, abs_div, abs_neg, abs_of_pos hnum_pos, abs_of_pos (pow_pos hr0 2)]
    have hnum : 2 * varW Jv Hv ≤ 2 * (343 / 100) :=
      mul_le_mul_of_nonneg_left hWlt.le (by norm_num)
    calc 2 * varW Jv Hv / r ^ 2
        ≤ 2 * (343 / 100) / r ^ 2 :=
          div_le_div_of_nonneg_right hnum (pow_pos hr0 2).le
      _ ≤ 2 * (343 / 100) / 1 :=
          div_le_div_of_nonneg_left (by norm_num) zero_lt_one (le_of_lt hr2gt)
      _ ≤ 7 := by norm_num
  have hterm3 : |β ^ 2 / dDisc Jv Hv| ≤ 1 := by
    have hβ2 : β ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
      rw [sq_le_sq]
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ) / 5)] using hβabs
    have hβ2nonneg : 0 ≤ β ^ 2 := sq_nonneg β
    have hnonneg : 0 ≤ β ^ 2 / dDisc Jv Hv :=
      div_nonneg hβ2nonneg (le_of_lt hd0)
    rw [abs_of_nonneg hnonneg]
    calc β ^ 2 / dDisc Jv Hv
        ≤ (4 / 5 : ℝ) ^ 2 / dDisc Jv Hv :=
          div_le_div_of_nonneg_right hβ2 (le_of_lt hd0)
      _ ≤ (4 / 5 : ℝ) ^ 2 / (869 / 1000) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hd_lo)
      _ ≤ 1 := by norm_num
  have hEqL : varL r Jv Hv β =
      varA1 r Jv Hv * β + (-2 * varW Jv Hv / r ^ 2) + (β ^ 2 / dDisc Jv Hv) := by
    unfold varL
    ring
  rw [hEqL]
  have htri1 : |varA1 r Jv Hv * β + (-2 * varW Jv Hv / r ^ 2)| ≤
      |varA1 r Jv Hv * β| + |-2 * varW Jv Hv / r ^ 2| := abs_add_le _ _
  have htri2 : |varA1 r Jv Hv * β + (-2 * varW Jv Hv / r ^ 2) + (β ^ 2 / dDisc Jv Hv)| ≤
      |varA1 r Jv Hv * β + (-2 * varW Jv Hv / r ^ 2)| + |β ^ 2 / dDisc Jv Hv| :=
    abs_add_le _ _
  linarith

lemma exitParam_beta_abs_le {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (exitTime g s0)) :
    |exitParamB g s0 t / exitParamEta g s0 t| ≤ 4 / 5 := by
  have hS : SensitivityData s0 (exitTime g s0) g
      (exitR g s0) (exitJ g s0) (exitParamEta g s0) (exitParamB g s0) :=
    sensitivityData_at_exit hs0 hg
  have hβ := hS.beta_bounds ht
  rw [abs_le]
  constructor
  · linarith [hβ.1]
  · have h57 : (5 : ℝ) / 7 ≤ 4 / 5 := by norm_num
    linarith [hβ.2]

lemma secondVariationCoeffA_abs_le_three {g : ℝ → ℝ} (hg : HeatBudget g)
    {s0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    ∀ t ∈ Icc (0 : ℝ) (exitTime g s0),
      |secondVariationCoeffA g s0 t| ≤ 3 := by
  intro t ht
  have hS : SensitivityData s0 (exitTime g s0) g
      (exitR g s0) (exitJ g s0) (exitParamEta g s0) (exitParamB g s0) :=
    sensitivityData_at_exit hs0 hg
  have hupos : 0 < uSmall (exitJ g s0 t) (Hfun g t) := hS.u_pos ht
  have hu_lt : uSmall (exitJ g s0 t) (Hfun g t) < 87 / 100 := hS.u_lt ht
  have hdlo : (869 / 1000 : ℝ) < dDisc (exitJ g s0 t) (Hfun g t) := hS.d_lower ht
  have hdpos : 0 < dDisc (exitJ g s0 t) (Hfun g t) := hS.d_pos ht
  have ha1pos : 0 < varA1 (exitR g s0 t) (exitJ g s0 t) (Hfun g t) := hS.a1_pos ht
  have ha1lt : varA1 (exitR g s0 t) (exitJ g s0 t) (Hfun g t) < 573 / 1000 := hS.a1_lt ht
  have hβabs : |exitParamB g s0 t / exitParamEta g s0 t| ≤ 4 / 5 :=
    exitParam_beta_abs_le hs0 hg ht
  have hinner : |varA1 (exitR g s0 t) (exitJ g s0 t) (Hfun g t) +
      3 * (exitParamB g s0 t / exitParamEta g s0 t) /
        dDisc (exitJ g s0 t) (Hfun g t)| ≤
      573 / 1000 + 3 * (4 / 5) / (869 / 1000) := by
    have hterm : |3 * (exitParamB g s0 t / exitParamEta g s0 t) /
        dDisc (exitJ g s0 t) (Hfun g t)| =
        3 * |exitParamB g s0 t / exitParamEta g s0 t| /
          dDisc (exitJ g s0 t) (Hfun g t) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hdpos]
    calc |varA1 (exitR g s0 t) (exitJ g s0 t) (Hfun g t) +
          3 * (exitParamB g s0 t / exitParamEta g s0 t) /
            dDisc (exitJ g s0 t) (Hfun g t)|
        ≤ |varA1 (exitR g s0 t) (exitJ g s0 t) (Hfun g t)| +
            |3 * (exitParamB g s0 t / exitParamEta g s0 t) /
              dDisc (exitJ g s0 t) (Hfun g t)| := abs_add_le _ _
      _ = varA1 (exitR g s0 t) (exitJ g s0 t) (Hfun g t) +
            3 * |exitParamB g s0 t / exitParamEta g s0 t| /
              dDisc (exitJ g s0 t) (Hfun g t) := by
            rw [abs_of_pos ha1pos, hterm]
      _ ≤ 573 / 1000 + 3 * (4 / 5) / (869 / 1000) := by
            have hfrac : 3 * |exitParamB g s0 t / exitParamEta g s0 t| /
                dDisc (exitJ g s0 t) (Hfun g t) ≤
                3 * (4 / 5) / (869 / 1000) := by
              have hnumle : 3 * |exitParamB g s0 t / exitParamEta g s0 t| ≤ 3 * (4 / 5) :=
                mul_le_mul_of_nonneg_left hβabs (by norm_num)
              have h1 : 3 * |exitParamB g s0 t / exitParamEta g s0 t| /
                  dDisc (exitJ g s0 t) (Hfun g t) ≤
                  3 * (4 / 5) / dDisc (exitJ g s0 t) (Hfun g t) :=
                div_le_div_of_nonneg_right hnumle (le_of_lt hdpos)
              have h2 : 3 * (4 / 5) / dDisc (exitJ g s0 t) (Hfun g t) ≤
                  3 * (4 / 5) / (869 / 1000) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hdlo)
              exact le_trans h1 h2
            linarith
  unfold secondVariationCoeffA
  rw [abs_mul, abs_of_pos hupos]
  calc uSmall (exitJ g s0 t) (Hfun g t) *
        |varA1 (exitR g s0 t) (exitJ g s0 t) (Hfun g t) +
          3 * (exitParamB g s0 t / exitParamEta g s0 t) /
            dDisc (exitJ g s0 t) (Hfun g t)|
      ≤ (87 / 100) * (573 / 1000 + 3 * (4 / 5) / (869 / 1000)) :=
        mul_le_mul hu_lt.le hinner (abs_nonneg _) (by norm_num)
    _ ≤ 3 := by norm_num

lemma secondVariationCoeffC_abs_le_thirtyfive {g : ℝ → ℝ} (hg : HeatBudget g)
    {s0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    ∀ t ∈ Icc (0 : ℝ) (exitTime g s0),
      |secondVariationCoeffC g s0 t| ≤ 35 := by
  intro t ht
  have hS : SensitivityData s0 (exitTime g s0) g
      (exitR g s0) (exitJ g s0) (exitParamEta g s0) (exitParamB g s0) :=
    sensitivityData_at_exit hs0 hg
  have hr0 : 0 < exitR g s0 t := hS.r_pos ht
  have hr1 : (1 : ℝ) < exitR g s0 t := hS.one_lt_r ht
  have hJ0 : 0 < exitJ g s0 t := lt_of_lt_of_le jOne_pos (hS.J_ge ht)
  have hJlt : exitJ g s0 t < 343 / 100 := hS.J_lt ht
  have hu0 : 0 < uSmall (exitJ g s0 t) (Hfun g t) := hS.u_pos ht
  have hu_lt : uSmall (exitJ g s0 t) (Hfun g t) < 87 / 100 := hS.u_lt ht
  have hd0 : 0 < dDisc (exitJ g s0 t) (Hfun g t) := hS.d_pos ht
  have hd_lo : (869 / 1000 : ℝ) < dDisc (exitJ g s0 t) (Hfun g t) := hS.d_lower ht
  have ha1pos : 0 < varA1 (exitR g s0 t) (exitJ g s0 t) (Hfun g t) := hS.a1_pos ht
  have ha1lt : varA1 (exitR g s0 t) (exitJ g s0 t) (Hfun g t) < 573 / 1000 := hS.a1_lt ht
  have hWpos : 0 < varW (exitJ g s0 t) (Hfun g t) := lt_trans (by norm_num) (hS.W_gt ht)
  have hWlt : varW (exitJ g s0 t) (Hfun g t) < 343 / 100 := by
    unfold varW
    linarith [hJlt, hu0]
  have hβabs : |exitParamB g s0 t / exitParamEta g s0 t| ≤ 4 / 5 :=
    exitParam_beta_abs_le hs0 hg ht
  have hVarLr : |varLr (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
      (exitParamB g s0 t / exitParamEta g s0 t)| ≤ 15 :=
    varLr_abs_le_15 hr1 hr0 ha1pos ha1lt hWpos hWlt hβabs
  have hVarLJ : |varLJ (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
      (exitParamB g s0 t / exitParamEta g s0 t)| ≤ 14 :=
    varLJ_abs_le_14 hr1 hr0 hJ0 hJlt hu0 hu_lt hd0 hd_lo ha1pos ha1lt hβabs
  have hVarL : |varL (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
      (exitParamB g s0 t / exitParamEta g s0 t)| ≤ 9 :=
    varL_abs_le_9 hr1 hr0 hJ0 hWpos hWlt hd0 hd_lo ha1pos ha1lt hβabs
  have hβVarLJ : |(exitParamB g s0 t / exitParamEta g s0 t) *
      varLJ (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
        (exitParamB g s0 t / exitParamEta g s0 t)| ≤ 12 := by
    rw [abs_mul]
    calc |exitParamB g s0 t / exitParamEta g s0 t| *
          |varLJ (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
            (exitParamB g s0 t / exitParamEta g s0 t)|
        ≤ (4 / 5) * 14 := mul_le_mul hβabs hVarLJ (abs_nonneg _) (by norm_num)
      _ ≤ 12 := by norm_num
  have hβVarL : |(exitParamB g s0 t / exitParamEta g s0 t) *
      varL (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
        (exitParamB g s0 t / exitParamEta g s0 t) /
        dDisc (exitJ g s0 t) (Hfun g t)| ≤ 9 := by
    rw [abs_div, abs_mul, abs_of_pos hd0]
    have hnum : |exitParamB g s0 t / exitParamEta g s0 t| *
        |varL (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
          (exitParamB g s0 t / exitParamEta g s0 t)| ≤ (4 / 5) * 9 :=
      mul_le_mul hβabs hVarL (abs_nonneg _) (by norm_num)
    calc |exitParamB g s0 t / exitParamEta g s0 t| *
          |varL (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
            (exitParamB g s0 t / exitParamEta g s0 t)| /
          dDisc (exitJ g s0 t) (Hfun g t)
        ≤ ((4 / 5) * 9) / dDisc (exitJ g s0 t) (Hfun g t) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hd0)
      _ ≤ ((4 / 5) * 9) / (869 / 1000) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hd_lo)
      _ ≤ 9 := by norm_num
  have hinner : |varLr (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
        (exitParamB g s0 t / exitParamEta g s0 t) +
      (exitParamB g s0 t / exitParamEta g s0 t) *
        varLJ (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
          (exitParamB g s0 t / exitParamEta g s0 t) -
      (exitParamB g s0 t / exitParamEta g s0 t) *
        varL (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
          (exitParamB g s0 t / exitParamEta g s0 t) /
        dDisc (exitJ g s0 t) (Hfun g t)| ≤ 36 := by
    let A1 := varLr (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
      (exitParamB g s0 t / exitParamEta g s0 t)
    let A2 := (exitParamB g s0 t / exitParamEta g s0 t) *
      varLJ (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
        (exitParamB g s0 t / exitParamEta g s0 t)
    let A3 := (exitParamB g s0 t / exitParamEta g s0 t) *
      varL (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
        (exitParamB g s0 t / exitParamEta g s0 t) /
        dDisc (exitJ g s0 t) (Hfun g t)
    have hsplit : |A1 + A2 - A3| ≤ |A1| + |A2| + |A3| := by
      have h1 := abs_add_le (A1 + A2) (-A3)
      have h2 := abs_add_le A1 A2
      have hEq : A1 + A2 - A3 = (A1 + A2) + (-A3) := by ring
      rw [hEq]
      calc |(A1 + A2) + (-A3)| ≤ |A1 + A2| + |-A3| := h1
        _ = |A1 + A2| + |A3| := by rw [abs_neg]
        _ ≤ |A1| + |A2| + |A3| := by linarith
    have hA1 : |A1| ≤ 15 := by simpa [A1] using hVarLr
    have hA2 : |A2| ≤ 12 := by simpa [A2] using hβVarLJ
    have hA3 : |A3| ≤ 9 := by simpa [A3] using hβVarL
    change |A1 + A2 - A3| ≤ 36
    linarith
  unfold secondVariationCoeffC
  rw [abs_mul, abs_of_pos hu0]
  calc uSmall (exitJ g s0 t) (Hfun g t) *
        |varLr (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
            (exitParamB g s0 t / exitParamEta g s0 t) +
          (exitParamB g s0 t / exitParamEta g s0 t) *
            varLJ (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
              (exitParamB g s0 t / exitParamEta g s0 t) -
          (exitParamB g s0 t / exitParamEta g s0 t) *
            varL (exitR g s0 t) (exitJ g s0 t) (Hfun g t)
              (exitParamB g s0 t / exitParamEta g s0 t) /
            dDisc (exitJ g s0 t) (Hfun g t)|
      ≤ (87 / 100) * 36 := mul_le_mul hu_lt.le hinner (abs_nonneg _) (by norm_num)
    _ ≤ 35 := by norm_num

/-- 短时条件下 `|secondVariationE g s0 (exitTime g s0)| < 3`。 -/
theorem shortTime_secondVariationE_abs_lt_three {g : ℝ → ℝ} (hg : HeatBudget g)
    {s0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hTle : exitTime g s0 ≤ 1 / 50) :
    |secondVariationE g s0 (exitTime g s0)| < 3 := by
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hT0 : (0 : ℝ) ≤ exitTime g s0 := exitTime_nonneg_of_mem hs0Icc hg
  have hS : SensitivityData s0 (exitTime g s0) g
      (exitR g s0) (exitJ g s0) (exitParamEta g s0) (exitParamB g s0) :=
    sensitivityData_at_exit hs0 hg
  have hrT : exitR g s0 (exitTime g s0) = R := exitState_r_exit hs0Icc hg
  have hsgt : (123 / 100 : ℝ) < s0 := hS.s_gt_123_of_short hTle hrT
  have hE0 : |jUpSecondDeriv s0| ≤ 2 :=
    le_of_lt (jUpSecondDeriv_abs_lt_two_of_short hs0 hsgt)
  have hA : ∀ t ∈ Icc (0 : ℝ) (exitTime g s0),
      |secondVariationCoeffA g s0 t| ≤ 3 := secondVariationCoeffA_abs_le_three hg hs0
  have hC : ∀ t ∈ Icc (0 : ℝ) (exitTime g s0),
      |secondVariationCoeffC g s0 t| ≤ 35 := secondVariationCoeffC_abs_le_thirtyfive hg hs0
  have hExpLe : Real.exp (3 * exitTime g s0) ≤ 50 / 47 := by
    have h1 : Real.exp (3 * exitTime g s0) ≤ Real.exp (3 / 50) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (3 / 50) ≤ 1 / (1 - 3 / 50) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have h3 : (1 : ℝ) / (1 - 3 / 50) = 50 / 47 := by norm_num
    linarith
  have hsmall : Real.exp (3 * exitTime g s0) *
      (2 + Real.exp (3 * exitTime g s0) * 35 * exitTime g s0) < 3 := by
    have h35T : 35 * exitTime g s0 ≤ 35 * (1 / 50) :=
      mul_le_mul_of_nonneg_left hTle (by norm_num)
    have h35Tnonneg : 0 ≤ 35 * exitTime g s0 := mul_nonneg (by norm_num) hT0
    have hprod : Real.exp (3 * exitTime g s0) * (35 * exitTime g s0) ≤
        (50 / 47) * (35 * (1 / 50)) :=
      mul_le_mul hExpLe h35T h35Tnonneg (by norm_num)
    have hsum : 2 + Real.exp (3 * exitTime g s0) * 35 * exitTime g s0 ≤
        2 + (50 / 47) * (35 * (1 / 50)) := by
      have hprod' : Real.exp (3 * exitTime g s0) * (35 * exitTime g s0) ≤
          (50 / 47) * (35 * (1 / 50)) := hprod
      nlinarith [hprod']
    have hsum_nonneg : 0 ≤ 2 + Real.exp (3 * exitTime g s0) * 35 * exitTime g s0 := by
      have hE := Real.exp_pos (3 * exitTime g s0)
      have hprod_nonneg : 0 ≤ Real.exp (3 * exitTime g s0) * 35 * exitTime g s0 :=
        mul_nonneg (mul_nonneg (le_of_lt hE) (by norm_num)) hT0
      linarith
    have hmain : Real.exp (3 * exitTime g s0) *
        (2 + Real.exp (3 * exitTime g s0) * 35 * exitTime g s0) ≤
        (50 / 47) * (2 + (50 / 47) * (35 * (1 / 50))) :=
      mul_le_mul hExpLe hsum hsum_nonneg (by norm_num)
    have hrat : (50 / 47) * (2 + (50 / 47) * (35 * (1 / 50))) < 3 := by norm_num
    linarith
  exact secondVariationE_abs_lt_three (g := g) (s0 := s0) (T := exitTime g s0)
    (A := 3) (C := 35) (E0 := 2) hT0 le_rfl (by norm_num) hA hC hE0 hsmall

end TransonicReaction
