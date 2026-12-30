import TransonicVerification.ScalarBounds

/-!
# 变分恒等式与压力变化率

本模块覆盖式 (2.4.4) 的代数内核、`a₁` 和 `𝓛` 的代数恒等式。
(2.4.4) 中“沿出口曲线对时间求导”的物理运动学在这里显式写成假设，
因此这些命题是条件化的代数恒等式，不是对完整 ODE 变分方程的重新证明。
-/

noncomputable section

namespace TransonicReaction

open Real

/-- 变分系数 `a₁ = F_J - F/d` 的代数化简：`2(1+u/d)/r - (2(J-u)/r)/d = 2bu/(rd)`。 -/
lemma a1_identity (u Jv r d : ℝ) (hr : r ≠ 0) (hd : d ≠ 0)
    (hddef : d = Jv - 2 * A * u) :
    2 * (1 + u / d) / r - (2 * (Jv - u) / r) / d = 2 * b * u / (r * d) := by
  field_simp [hr, hd]
  rw [hddef]
  norm_num [A, b]
  ring

/-- 式 (2.4.3) 的平方形式：
`a₁β - 2W/r² + β²/d = (β+bu/r)²/d - 2W/r² - b²u²/(r²d)`。 -/
lemma L_square_identity (u r d Wv beta a1 : ℝ) (hr : r ≠ 0) (hd : d ≠ 0)
    (ha1 : a1 = 2 * b * u / (r * d)) :
    a1 * beta - 2 * Wv / r ^ 2 + beta ^ 2 / d =
      (beta + b * u / r) ^ 2 / d - 2 * Wv / r ^ 2 - b ^ 2 * u ^ 2 / (r ^ 2 * d) := by
  rw [ha1]
  field_simp [hr, hd]
  ring

/-- 由 `J = Au + bH/u` 和 `d = J - 2Au` 得到 `u(d+u)=b(H+u²/2)`。 -/
lemma u_mul_d_add_u_of_J (u Hv Jv d : ℝ) (hu : u ≠ 0)
    (hJ : Jv = A * u + b * Hv / u) (hddef : d = Jv - 2 * A * u) :
    u * (d + u) = b * (Hv + u ^ 2 / 2) := by
  rw [hddef, hJ]
  field_simp [hu]
  norm_num [A, b]
  ring

/-- 式 (2.4.4) 的条件化代数形式：
给定 `J̇ = uΛ`、`Ḣ = g` 以及从 `J=Au+bH/u` 隐式微分所得的 `u̇`，
则 `Ṗ = a(Γ-g)`，其中 `a=mb/(R²d)`、`Γ=(H+u²/2)(F-β)`。 -/
lemma pressure_rate_identity
    (u Hv Jv d F beta g Jdot Hdot udot Wdot Pdot : ℝ)
    (hu : u ≠ 0) (hd : d ≠ 0) (hR : R ≠ 0)
    (hJ : Jv = A * u + b * Hv / u)
    (hddef : d = Jv - 2 * A * u)
    (hJdot : Jdot = u * (F - beta))
    (hHdot : Hdot = g)
    (hudot : udot = -(u / d) * Jdot + (b / d) * Hdot)
    (hWdot : Wdot = Jdot - udot)
    (hPdot : Pdot = m / R ^ 2 * Wdot) :
    Pdot = m * b / (R ^ 2 * d) * ((Hv + u ^ 2 / 2) * (F - beta) - g) := by
  have hkey : u * (d + u) = b * (Hv + u ^ 2 / 2) :=
    u_mul_d_add_u_of_J u Hv Jv d hu hJ hddef
  have hkey2 : 2 * (u * (d + u)) = b * (2 * Hv + u ^ 2) := by nlinarith
  have hkey3 : (2 * (u * (d + u))) * (F - beta) =
      (b * (2 * Hv + u ^ 2)) * (F - beta) := by rw [hkey2]
  rw [hPdot, hWdot, hudot, hJdot, hHdot]
  field_simp [hR, hd]
  nlinarith [hkey2, hkey3]

end TransonicReaction
