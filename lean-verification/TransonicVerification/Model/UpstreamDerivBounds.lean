import TransonicVerification.Model.UpstreamDeriv

/-!
# 上游支导数的统一界

对应论文引理 2.2 的初值估计 `0.408 < j'(s) ≤ 5/7`。
-/

noncomputable section

namespace TransonicReaction

open Real

lemma sqrt5_lt_56_over_25 : Real.sqrt 5 < (56 / 25 : ℝ) := by
  have hpos : (0 : ℝ) < 56 / 25 := by norm_num
  apply (Real.sqrt_lt' hpos).2
  norm_num

lemma Uup_lt_56_over_25 {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) R) :
    Uup r < (56 / 25 : ℝ) := by
  have hU := Uup_mem_Ioo_of_mem_Ioo hr
  exact lt_trans hU.2 sqrt5_lt_56_over_25

/-- 对 `s∈(1,R)`，初值斜率满足 `0.408 < j'(s) ≤ 5/7`。 -/
lemma jUp_deriv_bounds {s : ℝ} (hs : s ∈ Set.Ioo (1 : ℝ) R) :
    (51 / 125 : ℝ) < deriv jUp s ∧ deriv jUp s ≤ 5 / 7 := by
  have hU := Uup_mem_Ioo_of_mem_Ioo hs
  have hder := jUp_hasDerivAt hs
  rw [hder.deriv]
  have hγ : gamma = 7 / 5 := rfl
  have hformula :
      2 * ((9 - Uup s ^ 2) / 5) / (gamma * s * Uup s) =
        2 * (9 - Uup s ^ 2) / (7 * s * Uup s) := by
    rw [hγ]
    field_simp
  rw [hformula]
  have hs0 : 0 < s := by linarith [hs.1]
  have hU0 : 0 < Uup s := by linarith [hU.1]
  have hden : 0 < 7 * s * Uup s := by positivity
  have hUsq_lt : Uup s ^ 2 < 5 := by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpow : Uup s ^ 2 < (Real.sqrt 5) ^ 2 :=
      pow_lt_pow_left₀ hU.2 (by linarith [hU.1]) (by norm_num)
    simpa [h5] using hpow
  have hUle : Uup s < (56 / 25 : ℝ) := Uup_lt_56_over_25 hs
  constructor
  · rw [lt_div_iff₀ hden]
    have hleft : (51 / 125 : ℝ) * (7 * s * Uup s) <
        (51 / 125 : ℝ) * (7 * (5 / 4 : ℝ) * (56 / 25 : ℝ)) := by
      have hprod : s * Uup s < (5 / 4 : ℝ) * (56 / 25 : ℝ) := by
        calc
          s * Uup s < s * (56 / 25 : ℝ) := mul_lt_mul_of_pos_left hUle hs0
          _ < (5 / 4 : ℝ) * (56 / 25 : ℝ) :=
            mul_lt_mul_of_pos_right hs.2 (by norm_num)
      nlinarith
    have hright : (8 : ℝ) ≤ 2 * (9 - Uup s ^ 2) := by nlinarith
    have hconst : (51 / 125 : ℝ) * (7 * (5 / 4 : ℝ) * (56 / 25 : ℝ)) < 8 := by
      norm_num
    linarith
  · rw [div_le_iff₀ hden]
    have hnum : 2 * (9 - Uup s ^ 2) ≤ 10 := by
      have hUsq_ge : (4 : ℝ) ≤ Uup s ^ 2 := by nlinarith [hU.1]
      nlinarith
    have hprod : (1 : ℝ) * (2 : ℝ) ≤ s * Uup s := by
      have hs1 : (1 : ℝ) ≤ s := by linarith [hs.1]
      have hU2 : (2 : ℝ) ≤ Uup s := by linarith [hU.1]
      calc
        (1 : ℝ) * 2 = 2 := by norm_num
        _ ≤ s * 2 := by nlinarith
        _ ≤ s * Uup s := mul_le_mul_of_nonneg_left hU2 (le_of_lt hs0)
    have hrhs : (5 / 7 : ℝ) * (7 * s * Uup s) = 5 * (s * Uup s) := by ring
    rw [hrhs]
    nlinarith

end TransonicReaction
