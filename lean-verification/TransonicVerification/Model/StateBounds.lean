import TransonicVerification.ScalarBounds

/-!
# 紧矩形上的状态量标量界

本模块把论文引理 2.1 中用到的角点代数估计单独拆出。
它们不依赖 ODE 存在性；只需 `J`、`H` 落在论文的紧矩形内。
-/

noncomputable section

namespace TransonicReaction

open Real

def jOne : ℝ := 33 / 14

lemma jOne_pos : 0 < jOne := by norm_num [jOne]

/-- 在 `J ≥ 33/14`、`H ≤ 4.9` 时给出 `d > 0.869`。 -/
lemma d_lower_of_box {Jv Hv : ℝ}
    (hJ : jOne ≤ Jv) (hH : Hv ≤ 49 / 10) :
    (869 / 1000 : ℝ) < dDisc Jv Hv := by
  unfold jOne at hJ
  apply lt_sqrt_of_sq_lt
  rw [show A = 6 / 7 by norm_num [A], show b = 2 / 7 by norm_num [b]]
  nlinarith [hJ, hH]

/-- 在 `J < 3.43`、`H ≥ 4.5` 时给出 `d < 2.713`。 -/
lemma d_upper_of_box {Jv Hv : ℝ}
    (hJlo : jOne ≤ Jv)
    (hJ : Jv < 343 / 100) (hH : 9 / 2 ≤ Hv) :
    dDisc Jv Hv < (2713 / 1000 : ℝ) := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2713 / 1000)).2
  rw [show A = 6 / 7 by norm_num [A], show b = 2 / 7 by norm_num [b]]
  unfold jOne at hJlo
  nlinarith [hJlo, hJ, hH]

lemma radicand_nonneg_of_box {Jv Hv : ℝ}
    (hJ : jOne ≤ Jv) (hH : Hv ≤ 49 / 10) :
    0 ≤ Jv ^ 2 - 4 * A * b * Hv := by
  unfold jOne at hJ
  rw [show A = 6 / 7 by norm_num [A], show b = 2 / 7 by norm_num [b]]
  nlinarith [hJ, hH]

lemma uSmall_eq_rational {Jv Hv : ℝ}
    (hJ : jOne ≤ Jv) (hH : Hv ≤ 49 / 10) :
    uSmall Jv Hv = 2 * b * Hv / (Jv + dDisc Jv Hv) := by
  have hd : (869 / 1000 : ℝ) < dDisc Jv Hv := d_lower_of_box hJ hH
  have hJpos : 0 < Jv := lt_of_lt_of_le jOne_pos hJ
  have hden : Jv + dDisc Jv Hv ≠ 0 := by positivity
  apply smallRoot_eq_div _ _ (radicand_nonneg_of_box hJ hH) hden

lemma W_eq_linear (Jv Hv : ℝ) :
    Jv - uSmall Jv Hv = (5 * Jv + 7 * dDisc Jv Hv) / 12 := by
  unfold uSmall A
  norm_num
  ring

/-- 在引理 2.1 的闭矩形内，给出 `d,u,W` 的全部严格界。 -/
lemma uW_bounds_of_box {Jv Hv : ℝ}
    (hJlo : jOne ≤ Jv) (hJhi : Jv < 343 / 100)
    (hHlo : 9 / 2 ≤ Hv) (hHhi : Hv ≤ 49 / 10) :
    (41 / 100 : ℝ) < uSmall Jv Hv ∧
      uSmall Jv Hv < (87 / 100 : ℝ) ∧
      (1489 / 1000 : ℝ) < Jv - uSmall Jv Hv := by
  have hdlo : (869 / 1000 : ℝ) < dDisc Jv Hv := d_lower_of_box hJlo hHhi
  have hdhi : dDisc Jv Hv < (2713 / 1000 : ℝ) := d_upper_of_box hJlo hJhi hHlo
  have hJpos : 0 < Jv := lt_of_lt_of_le jOne_pos hJlo
  have hdpos : 0 < dDisc Jv Hv := lt_trans (by norm_num) hdlo
  have hden : 0 < Jv + dDisc Jv Hv := by positivity
  have hu := uSmall_eq_rational hJlo hHhi
  have hlower : (41 / 100 : ℝ) < uSmall Jv Hv := by
    rw [hu, lt_div_iff₀ hden]
    have hb : b = 2 / 7 := rfl
    rw [hb]
    unfold jOne at hJlo
    nlinarith [hJhi, hdhi, hHlo]
  have hupper : uSmall Jv Hv < (87 / 100 : ℝ) := by
    rw [hu, div_lt_iff₀ hden]
    have hb : b = 2 / 7 := rfl
    rw [hb]
    unfold jOne at hJlo
    nlinarith [hJlo, hdlo, hHhi]
  have hW : (1489 / 1000 : ℝ) < Jv - uSmall Jv Hv := by
    rw [W_eq_linear]
    unfold jOne at hJlo
    nlinarith [hJlo, hdlo]
  exact ⟨hlower, hupper, hW⟩

lemma state_bounds_of_box {Jv Hv : ℝ}
    (hJlo : jOne ≤ Jv) (hJhi : Jv < 343 / 100)
    (hHlo : 9 / 2 ≤ Hv) (hHhi : Hv ≤ 49 / 10) :
    (869 / 1000 : ℝ) < dDisc Jv Hv ∧
      (41 / 100 : ℝ) < uSmall Jv Hv ∧
      uSmall Jv Hv < (87 / 100 : ℝ) ∧
      (1489 / 1000 : ℝ) < Jv - uSmall Jv Hv := by
  have hd := d_lower_of_box hJlo hHhi
  have huW := uW_bounds_of_box hJlo hJhi hHlo hHhi
  exact ⟨hd, huW.1, huW.2.1, huW.2.2⟩

end TransonicReaction
