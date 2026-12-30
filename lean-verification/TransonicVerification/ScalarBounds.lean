import TransonicVerification.Basic

/-!
# 标量常数、判别式与误差界

本模块证明第 2、3 章中不依赖 ODE 解析层的精确常数与有理数不等式。
每条定理对应一个明确的论文公式或证明步骤；深层 ODE 结论不在此处冒充已证。
-/

noncomputable section

namespace TransonicReaction

open Real

/-! ### `√5`、`√69` 的有理数夹逼 -/

lemma sqrt5_bounds :
    (2.236067977499789 : ℝ) < Real.sqrt 5 ∧
      Real.sqrt 5 < (2.236067977499790 : ℝ) := by
  constructor
  · exact lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2.236067977499790)).2 (by norm_num)

lemma sqrt69_bounds :
    (8.306623862918074 : ℝ) < Real.sqrt 69 ∧
      Real.sqrt 69 < (8.306623862918075 : ℝ) := by
  constructor
  · exact lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 8.306623862918075)).2 (by norm_num)

/-! ### 定理 3.4 的常数 `C_*` -/

/-- `d_f² - 4Ab·(2/5) = 69/49`。 -/
lemma Cstar_radicand : d_f ^ 2 - 4 * A * b * (2 / 5) = 69 / 49 := by
  rw [d_f_sq]
  norm_num [A, b]

lemma sqrt_sixtynine_div (x : ℝ) :
    Real.sqrt (x / 49) = Real.sqrt x / 7 := by
  rw [Real.sqrt_div' x (y := 49) (by norm_num)]
  norm_num

/-- `d_f = 3√5/5`。 -/
lemma d_f_eq : d_f = 3 * Real.sqrt 5 / 5 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  unfold d_f
  field_simp [hpos.ne']
  nlinarith

/-- 定理 3.4 的 `C_*` 精确闭式：
`C_* = (56/75)(3√5/5 - √69/7) = 56√5/125 - 8√69/75`。 -/
lemma Cstar_eq_closed_form :
    Cstar = (56 / 75 : ℝ) * (3 * Real.sqrt 5 / 5 - Real.sqrt 69 / 7) := by
  unfold Cstar
  rw [Cstar_radicand, sqrt_sixtynine_div (69 : ℝ), d_f_eq]
  norm_num [m, A, R]

/-- 论文给出的小数界 `0.11571857520864 < C_* < 0.11571857520865`。 -/
lemma Cstar_bounds :
    (0.11571857520864 : ℝ) < Cstar ∧ Cstar < (0.11571857520865 : ℝ) := by
  rw [Cstar_eq_closed_form]
  have h5lo := sqrt5_bounds.1
  have h5hi := sqrt5_bounds.2
  have h69lo := sqrt69_bounds.1
  have h69hi := sqrt69_bounds.2
  constructor <;> nlinarith

/-- 由定理 3.4 得到十一解集合的上界 `C_*/5 < 0.02315`。 -/
lemma Cstar_div_five_lt : Cstar / 5 < (0.02315 : ℝ) := by
  have h := Cstar_bounds.2
  nlinarith

/-! ### 引理 2.1 与第 2 章标量估计 -/

/-- 引理 2.1 的判别式估计 `(33/14)² - 4Ab·4.9 > 0.869²`。 -/
lemma global_disc_lower :
    (33 / 14 : ℝ) ^ 2 - 4 * A * b * (49 / 10) > (0.869 : ℝ) ^ 2 := by
  norm_num [A, b]

/-- 引理 2.1 的 `J²` 上界 `bH₀ + (j(1)²-bH₀)R⁴ < 3.43²`。 -/
lemma global_J_sq_upper :
    b * (9 / 2) + ((33 / 14 : ℝ) ^ 2 - b * (9 / 2)) * R ^ 4 <
      (3.43 : ℝ) ^ 2 := by
  norm_num [b, R]

/-- 式 (2.4.6) 的标量核：`4.5(2·1.489/R - 5/7) > 7.5`。 -/
lemma Gamma_floor :
    (9 / 2 : ℝ) * (2 * (1.489 : ℝ) / R - 5 / 7) > (7.5 : ℝ) := by
  norm_num [R]

/-- 式 (2.4.7) 的入口压力下界：`P_in > 2.66`。 -/
lemma Pin_lower :
    m / R ^ 2 *
      ((33 / 14 : ℝ) + 2 * (R - 1) * (1.489 : ℝ) / R - (0.87 : ℝ)) > 2.66 := by
  norm_num [m, R]

/-- 式 (2.4.7) 的停留时间下界：`t_* ≥ (R-1)/0.87 > 0.28`。 -/
lemma tstar_lower : (R - 1) / (0.87 : ℝ) > 0.28 := by
  norm_num [R]

/-- 反演估计中 `R²/m · 0.87² < 0.592`。 -/
lemma inverse_speed_coeff :
    R ^ 2 / m * (0.87 : ℝ) ^ 2 < (0.592 : ℝ) := by
  norm_num [m, R]

/-- 定位误差界中的系数 `25/32`（即 `R²/m`）。 -/
lemma R2_div_m : R ^ 2 / m = (25 / 32 : ℝ) := by
  norm_num [m, R]

end TransonicReaction
