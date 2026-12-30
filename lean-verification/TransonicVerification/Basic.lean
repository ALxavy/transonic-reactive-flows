import Mathlib

/-!
# 基本参数与纯代数恒等式

本模块对应论文第 2 章的基本参数、状态函数、上游端点值和激波代数。
所有命题均在实数 `ℝ` 上陈述；没有 `sorry`、`axiom` 或数值占位。
-/

noncomputable section

namespace TransonicReaction

open Real

/-- 比热比 `γ = 7/5`。 -/
def gamma : ℝ := 7 / 5

/-- 系数 `A = (γ+1)/(2γ) = 6/7`。 -/
def A : ℝ := 6 / 7

/-- 系数 `b = (γ-1)/γ = 2/7`。 -/
def b : ℝ := 2 / 7

/-- 单位立体角质量流率 `m = 2`。 -/
def m : ℝ := 2

/-- 出口半径 `R = 5/4`。 -/
def R : ℝ := 5 / 4

/-- 显焓与动能之和 `H = u²/2 + c²/(γ-1)`，其中 `c² = γ p/ρ`。 -/
def H (u p rho : ℝ) : ℝ := u ^ 2 / 2 + (gamma / (gamma - 1)) * (p / rho)

/-- 论文中的 `J = u + p/(ρu)`。 -/
def J (u p rho : ℝ) : ℝ := u + p / (rho * u)

/-- 论文中的 `W = J - u = p/(ρu)`。 -/
def W (u p rho : ℝ) : ℝ := J u p rho - u

/-- 上游无反应等熵支上的 `j(U) = A U + b H₀/U`。 -/
def j (U : ℝ) : ℝ := A * U + b * (9 / 2) / U

/-- 判别式 `d = sqrt(J² - 4AbH)`。 -/
def dDisc (Jv Hv : ℝ) : ℝ := Real.sqrt (Jv ^ 2 - 4 * A * b * Hv)

/-- 二次方程的亚声速小根 `u = (J-d)/(2A)`。 -/
def uSmall (Jv Hv : ℝ) : ℝ := (Jv - dDisc Jv Hv) / (2 * A)

/-- 出口端判别式 `d_f = 3/√5`。 -/
def d_f : ℝ := 3 / Real.sqrt 5

/-- 出口端压力 `P_f = 912√5/875`。 -/
def P_f : ℝ := 912 * Real.sqrt 5 / 875

/-- 出口端阈值 `Γ(0) = 1323√5/250`。 -/
def Gamma0 : ℝ := 1323 * Real.sqrt 5 / 250

/-- 定理 3.4 中的最优总长度常数（原式）。 -/
def Cstar : ℝ :=
  (m / (2 * A * R ^ 2)) *
    (d_f - Real.sqrt (d_f ^ 2 - 4 * A * b * (2 / 5)))

@[simp] lemma gamma_eq : gamma = 7 / 5 := rfl
@[simp] lemma A_eq : A = 6 / 7 := rfl
@[simp] lemma b_eq : b = 2 / 7 := rfl
@[simp] lemma m_eq : m = 2 := rfl
@[simp] lemma R_eq : R = 5 / 4 := rfl

lemma A_nonneg : 0 ≤ A := by norm_num [A]
lemma b_pos : 0 < b := by norm_num [b]
lemma m_pos : 0 < m := by norm_num [m]
lemma R_pos : 0 < R := by norm_num [R]

lemma H_entry : H 2 (5 / 7) 1 = 9 / 2 := by
  norm_num [H, gamma]

lemma J_entry : J 2 (5 / 7) 1 = 33 / 14 := by
  norm_num [J]

/-- 式 (2.2.2) 的第一恒等式：`J = A u + b H/u`。 -/
lemma J_eq_A_mul_add_b_mul (u p rho : ℝ) (hu : u ≠ 0) (hrho : rho ≠ 0) :
    J u p rho = A * u + b * H u p rho / u := by
  unfold J H A b gamma
  field_simp [hu, hrho]
  ring

/-- `W = J-u = p/(ρu)`。 -/
lemma W_eq_pressure (u p rho : ℝ) (_hu : u ≠ 0) (_hrho : rho ≠ 0) :
    W u p rho = p / (rho * u) := by
  unfold W J
  ring

lemma j_one : j 2 = 33 / 14 := by
  norm_num [j, A, b]

/-- 式 (2.2.3) 的右端点值 `j(R) = 39√5/35`。 -/
lemma j_at_R : j (Real.sqrt 5) = 39 * Real.sqrt 5 / 35 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  unfold j A b
  field_simp [hpos.ne']
  nlinarith

lemma j_at_R_sq : (j (Real.sqrt 5)) ^ 2 = 1521 / 245 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [j_at_R]
  field_simp
  nlinarith

/-- 出口端判别式的平方 `d_f² = 9/5`。 -/
lemma d_f_sq : d_f ^ 2 = 9 / 5 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold d_f
  field_simp [hpos]
  nlinarith

lemma d_f_pos : 0 < d_f := by
  unfold d_f
  positivity

/-- 将 `d_f²` 代入，得到 `d_f² - 4AbH₀ = 9/5` 的核对。 -/
lemma d_f_sq_sub_H0 :
    (j (Real.sqrt 5)) ^ 2 - 4 * A * b * (9 / 2) = 9 / 5 := by
  rw [j_at_R_sq]
  norm_num [A, b]

/-- 上游端 `j(1)` 的平方 `(33/14)² = 1089/196`。 -/
lemma j_one_sq : (j 2) ^ 2 = 1089 / 196 := by
  rw [j_one]
  norm_num

/-- `1 - A = b/2`，即论文中 `u(d+u)=bΨ` 所用的系数恒等式。 -/
lemma one_sub_A : 1 - A = b / 2 := by
  norm_num [A, b]

/-- 式 (2.2.4)：固定 `J,H` 时速度满足 `A u² - J u + b H = 0`。 -/
lemma smallRoot_satisfies_quadratic (Jv Hv : ℝ)
    (hdisc : 0 ≤ Jv ^ 2 - 4 * A * b * Hv) :
    A * (uSmall Jv Hv) ^ 2 - Jv * (uSmall Jv Hv) + b * Hv = 0 := by
  have hA : A ≠ 0 := by norm_num [A]
  have hd2 : (dDisc Jv Hv) ^ 2 = Jv ^ 2 - 4 * A * b * Hv := by
    simpa [dDisc] using Real.sq_sqrt hdisc
  unfold uSmall
  field_simp [hA]
  ring_nf
  nlinarith

/-- 式 (2.2.4)：`d = J - 2Au`（对小根）。 -/
lemma d_eq_J_sub_two_mul_A_u (Jv Hv : ℝ) :
    Jv - 2 * A * uSmall Jv Hv = dDisc Jv Hv := by
  have hA : A ≠ 0 := by norm_num [A]
  unfold uSmall
  field_simp [hA]
  ring

/-- 式 (2.2.4) 的有理化形式 `u = 2bH/(J+d)`。 -/
lemma smallRoot_eq_div (Jv Hv : ℝ) (hdisc : 0 ≤ Jv ^ 2 - 4 * A * b * Hv)
    (hden : Jv + dDisc Jv Hv ≠ 0) :
    uSmall Jv Hv = 2 * b * Hv / (Jv + dDisc Jv Hv) := by
  have hA : A ≠ 0 := by norm_num [A]
  have hd2 : (dDisc Jv Hv) ^ 2 = Jv ^ 2 - 4 * A * b * Hv := by
    simpa [dDisc] using Real.sq_sqrt hdisc
  have h2A : (2 * A : ℝ) = 12 / 7 := by norm_num [A]
  unfold uSmall
  rw [div_eq_div_iff (by positivity) hden]
  -- 交叉相乘后只需 `(J-d)(J+d) = 4AbH`。
  nlinarith [hd2]

/-- 声速形式 `d = (c²-u²)/(γu)`，其中 `c² = γp/ρ`。 -/
lemma J_sub_two_Au_eq_sound_speed (u p rho : ℝ) (hu : u ≠ 0) (hrho : rho ≠ 0) :
    J u p rho - 2 * A * u = (gamma * p / rho - u ^ 2) / (gamma * u) := by
  unfold J A gamma
  field_simp [hu, hrho]
  ring

/-- 论文证明 (2.4.4) 使用的恒等式 `u(d+u) = bΨ`，其中 `Ψ=H+u²/2`。 -/
lemma u_mul_d_add_u (u p rho : ℝ) (hu : u ≠ 0) (hrho : rho ≠ 0) :
    u * ((J u p rho - 2 * A * u) + u) = b * (H u p rho + u ^ 2 / 2) := by
  unfold J H A b gamma
  field_simp [hu, hrho]
  ring

/-- `P_f` 的平方形式：`(912√5/875)² = 4158720/765625`。 -/
lemma P_f_sq : P_f ^ 2 = 4158720 / 765625 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold P_f
  field_simp
  nlinarith

/-- `Γ(0)` 的平方形式。 -/
lemma Gamma0_sq : Gamma0 ^ 2 = 1750329 / 12500 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold Gamma0
  field_simp
  nlinarith

end TransonicReaction
