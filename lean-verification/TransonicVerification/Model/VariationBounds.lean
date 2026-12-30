import TransonicVerification.Model.Outlet
import TransonicVerification.Model.UpstreamDerivBounds
import TransonicVerification.Model.UpstreamContinuous
import TransonicVerification.Variation

/-!
# 变分方程的 Riccati 比较与停留时间导数

本模块在“已给定光滑参数化解及其一阶变分”的显式前提下，形式化论文引理 2.2：
变分量的 Riccati 方程、`β` 的统一界、`η` 的正性、出口处 `t_s<0` 的代数内核，
以及式 (2.4.8) 的标量常数。

所有撇号均表示对波后时间 `τ` 的导数；对 `r` 的导数等于对 `τ` 的导数除以 `r_τ=u`。
本文件只条件化“解对初值 `s` 的可微性”，不把这种可微性冒充为已证结论。

注意：`Uup`/`jUp` 在 `[1,R]` 外取常值延拓，因此 `deriv jUp 1 = deriv jUp R = 0`；
初值斜率的有界性只对 `s∈(1,R)` 成立。端点 `s=1,R` 的变分需用单侧导数另行处理。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

/-! ### 变分方程中的系数 -/

/-- `W = J - u`（这里 `u = uSmall J H`）。 -/
def varW (Jv Hv : ℝ) : ℝ := Jv - uSmall Jv Hv

/-- `F = 2(J-u)/r = 2W/r`。 -/
def varF (r Jv Hv : ℝ) : ℝ := 2 * (Jv - uSmall Jv Hv) / r

/-- `a₁ = 2 b u/(r d)`。 -/
def varA1 (r Jv Hv : ℝ) : ℝ := 2 * b * uSmall Jv Hv / (r * dDisc Jv Hv)

/-- Riccati 右端 `𝓛 = a₁ β - 2W/r² + β²/d`。 -/
def varL (r Jv Hv β : ℝ) : ℝ :=
  varA1 r Jv Hv * β - 2 * varW Jv Hv / r ^ 2 + β ^ 2 / dDisc Jv Hv

/-- `η` 对 `τ` 的导数 `-(u/d) B`。 -/
def varEtaDot (Jv Hv Bv : ℝ) : ℝ :=
  -(uSmall Jv Hv / dDisc Jv Hv) * Bv

/-- `B` 对 `τ` 的导数 `u a₁ B - u F η/r`。 -/
def varBDot (r Jv Hv ηv Bv : ℝ) : ℝ :=
  uSmall Jv Hv * (varA1 r Jv Hv * Bv - varF r Jv Hv * ηv / r)

/-- 条件化的变分数据：`r,J` 是固定 `s` 的波后解，`η,B` 是其对 `s` 的一阶变分。 -/
structure SensitivityData (s T : ℝ) (g : ℝ → ℝ) (r J η B : ℝ → ℝ) : Prop where
  /-- 激波半径位于开区间 `(1,R)`；端点 `s=1` 处的单侧导数不在本结构内。 -/
  hs : s ∈ Set.Ioo (1 : ℝ) R
  hT : 0 ≤ T
  hg : HeatBudget g
  /-- 固定 `s` 的波后解满足引理 2.1 的条件。 -/
  hpost : PostshockSolution s T r J (Hfun g) g
  heta0 : η 0 = 1
  hB0 : B 0 = deriv jUp s
  heta_cont : ContinuousOn η (Set.Icc 0 T)
  hB_cont : ContinuousOn B (Set.Icc 0 T)
  heta_ode : ∀ τ ∈ Set.Ioo 0 T,
    HasDerivWithinAt η (varEtaDot (J τ) (Hfun g τ) (B τ)) (Set.Icc 0 T) τ
  hB_ode : ∀ τ ∈ Set.Ioo 0 T,
    HasDerivWithinAt B
      (varBDot (r τ) (J τ) (Hfun g τ) (η τ) (B τ)) (Set.Icc 0 T) τ

/-! ### 状态量的基本界 -/

lemma SensitivityData.r_pos {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    0 < r τ := by
  have hr : s ≤ r τ := (postshock_invariant h.hpost τ hτ).2
  linarith [h.hs.1, hr]

lemma SensitivityData.r_le_R {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    r τ ≤ R := h.hpost.hr_upper τ hτ

lemma SensitivityData.u_pos {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    0 < uSmall (J τ) (Hfun g τ) := by
  have hu : (41 / 100 : ℝ) < uSmall (J τ) (Hfun g τ) :=
    (postshock_bounds h.hpost τ hτ).2.2.2.1
  linarith

lemma SensitivityData.u_lt {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    uSmall (J τ) (Hfun g τ) < 87 / 100 :=
  (postshock_bounds h.hpost τ hτ).2.2.2.2.1

lemma SensitivityData.d_lower {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    (869 / 1000 : ℝ) < dDisc (J τ) (Hfun g τ) :=
  (postshock_bounds h.hpost τ hτ).2.2.1

lemma SensitivityData.d_pos {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    0 < dDisc (J τ) (Hfun g τ) :=
  lt_trans (by norm_num) (h.d_lower hτ)

lemma SensitivityData.W_gt {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    (1489 / 1000 : ℝ) < varW (J τ) (Hfun g τ) :=
  (postshock_bounds h.hpost τ hτ).2.2.2.2.2

lemma SensitivityData.J_ge {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    jOne ≤ J τ :=
  (postshock_bounds h.hpost τ hτ).1

lemma SensitivityData.J_lt {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    J τ < 343 / 100 :=
  (postshock_bounds h.hpost τ hτ).2.1

lemma SensitivityData.one_lt_r {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    1 < r τ := by
  have hr : s ≤ r τ := (postshock_invariant h.hpost τ hτ).2
  linarith [h.hs.1]

/-! ### 初始斜率的严格上界 -/

/-- 对开区间 `s∈(1,R)`，初值斜率严格小于 `5/7`。 -/
lemma jUp_deriv_lt_five_sevenths_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (1 : ℝ) R) :
    deriv jUp s < 5 / 7 := by
  have hU := Uup_mem_Ioo_of_mem_Ioo hs
  have hUgt2 : 2 < Uup s := by
    have h1mem : (1 : ℝ) ∈ Set.Icc (1 : ℝ) R := by
      constructor <;> norm_num [R]
    have hsmem : s ∈ Set.Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have h := Uup_strictMonoOn h1mem hsmem hs.1
    rwa [Uup_at_one] at h
  rw [(jUp_hasDerivAt hs).deriv]
  have hγ : gamma = 7 / 5 := rfl
  have hformula :
      2 * ((9 - (Uup s) ^ 2) / 5) / (gamma * s * Uup s) =
        2 * (9 - (Uup s) ^ 2) / (7 * s * Uup s) := by
    rw [hγ]
    field_simp
  rw [hformula]
  have hs0 : 0 < s := by linarith [hs.1]
  have hU0 : 0 < Uup s := by linarith [hU.1]
  have hden : 0 < 7 * s * Uup s := by positivity
  rw [div_lt_iff₀ hden]
  have hnum : 2 * (9 - (Uup s) ^ 2) < 10 := by
    have hsq : 4 < (Uup s) ^ 2 := by nlinarith
    nlinarith
  have hprod : (10 : ℝ) < 5 * s * Uup s := by
    have hsU : (2 : ℝ) < s * Uup s := by
      calc
        (2 : ℝ) = 1 * 2 := by norm_num
        _ < s * 2 := mul_lt_mul_of_pos_right hs.1 (by norm_num)
        _ < s * Uup s := mul_lt_mul_of_pos_left hUgt2 hs0
    nlinarith
  have hrhs : (5 / 7 : ℝ) * (7 * s * Uup s) = 5 * s * Uup s := by ring
  rw [hrhs]
  linarith

/-- 初值 `β(0)=jUp'(s)` 满足 `0.408<β(0)<5/7`（`s∈(1,R)`）。 -/
lemma SensitivityData.beta_zero_bounds {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) :
    (51 / 125 : ℝ) < B 0 / η 0 ∧ B 0 / η 0 < 5 / 7 := by
  rw [h.hB0, h.heta0, div_one]
  exact ⟨(jUp_deriv_bounds h.hs).1, jUp_deriv_lt_five_sevenths_of_mem_Ioo h.hs⟩

/-! ### 上游量 `jUp/r²` 与 `J/r²` -/

/-- `jUp s / s² ≤ jOne`：由 `(jUp²-bH₀)/r⁴` 的单调性平方后开方。 -/
lemma jUp_div_sq_le_jOne {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) R) :
    jUp s / s ^ 2 ≤ jOne := by
  have hsq := jUp_sq_sub_le hs
  have hsqb : (jUp s) ^ 2 - (9 / 7 : ℝ) ≤ (jOne ^ 2 - (9 / 7 : ℝ)) * s ^ 4 := by
    simpa [b] using hsq
  have hs1 : (1 : ℝ) ≤ s := hs.1
  have hs4 : (1 : ℝ) ≤ s ^ 4 := one_le_pow₀ hs1
  have hsq'' : (jUp s) ^ 2 ≤ (jOne * s ^ 2) ^ 2 := by
    nlinarith
  have hbpos : 0 ≤ jOne * s ^ 2 := mul_nonneg (le_of_lt jOne_pos) (sq_nonneg s)
  have hle : jUp s ≤ jOne * s ^ 2 := le_of_sq_le_sq hsq'' hbpos
  have hs2pos : 0 < s ^ 2 := pow_pos (by linarith [hs.1]) 2
  exact (div_le_iff₀ hs2pos).2 hle

/-- 固定 `s` 的波后解满足 `(J/r²)' = -2u²/r³ ≤ 0`。 -/
lemma SensitivityData.J_div_r_sq_antitone {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) :
    AntitoneOn (fun τ => J τ / (r τ) ^ 2) (Set.Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
  · have hJcont : ContinuousOn J (Set.Icc 0 T) := h.hpost.hJ_cont
    have hrcont : ContinuousOn (fun τ => (r τ) ^ 2) (Set.Icc 0 T) :=
      h.hpost.hr_cont.pow 2
    exact hJcont.div hrcont (fun τ hτ => pow_ne_zero 2 (h.r_pos hτ).ne')
  · intro τ hτ
    rw [interior_Icc] at hτ
    have hτIco : τ ∈ Set.Ico 0 T := ⟨le_of_lt hτ.1, hτ.2⟩
    have hrpos : 0 < r τ := h.r_pos ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
    have hrd : HasDerivAt r (uSmall (J τ) (Hfun g τ)) τ :=
      (h.hpost.hr_ode τ hτIco).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    have hJd : HasDerivAt J
        (2 * uSmall (J τ) (Hfun g τ) * (J τ - uSmall (J τ) (Hfun g τ)) / r τ) τ :=
      (h.hpost.hJ_ode τ hτIco).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    have hqd := hJd.div (hrd.pow 2) (pow_ne_zero 2 hrpos.ne')
    exact hqd.differentiableAt.differentiableWithinAt
  · intro τ hτ
    rw [interior_Icc] at hτ
    have hτIco : τ ∈ Set.Ico 0 T := ⟨le_of_lt hτ.1, hτ.2⟩
    have hrpos : 0 < r τ := h.r_pos ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
    have hrd : HasDerivAt r (uSmall (J τ) (Hfun g τ)) τ :=
      (h.hpost.hr_ode τ hτIco).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    have hJd : HasDerivAt J
        (2 * uSmall (J τ) (Hfun g τ) * (J τ - uSmall (J τ) (Hfun g τ)) / r τ) τ :=
      (h.hpost.hJ_ode τ hτIco).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    have hqd := hJd.div (hrd.pow 2) (pow_ne_zero 2 hrpos.ne')
    change deriv (J / r ^ 2) τ ≤ 0
    rw [hqd.deriv]
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    have hcalc :
        ((2 * uSmall (J τ) (Hfun g τ) *
              (J τ - uSmall (J τ) (Hfun g τ)) / r τ) * (r τ) ^ 2 -
            J τ * (2 * (r τ) ^ (2 - 1) * uSmall (J τ) (Hfun g τ))) /
          ((r τ) ^ 2) ^ 2 =
        -2 * (uSmall (J τ) (Hfun g τ)) ^ 2 / (r τ) ^ 3 := by
      field_simp [hrpos.ne']
      ring
    rw [hcalc]
    apply div_nonpos_of_nonpos_of_nonneg
    · have hu : 0 < uSmall (J τ) (Hfun g τ) := h.u_pos ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
      nlinarith [sq_nonneg (uSmall (J τ) (Hfun g τ))]
    · positivity

/-- 在解区间上 `J/r² ≤ jOne`。 -/
lemma SensitivityData.J_div_r_sq_le_jOne {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    J τ / (r τ) ^ 2 ≤ jOne := by
  have hanti := h.J_div_r_sq_antitone
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, h.hT⟩
  have hle := hanti h0 hτ hτ.1
  have h0val : J 0 / (r 0) ^ 2 = jUp s / s ^ 2 := by
    rw [h.hpost.hJ0, h.hpost.hr0]
  have hup : jUp s / s ^ 2 ≤ jOne :=
    jUp_div_sq_le_jOne ⟨le_of_lt h.hs.1, le_of_lt h.hs.2⟩
  linarith

/-! ### `a₁` 的界 -/

lemma SensitivityData.a1_pos {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    0 < varA1 (r τ) (J τ) (Hfun g τ) := by
  unfold varA1
  have hb : 0 < b := b_pos
  have hu : 0 < uSmall (J τ) (Hfun g τ) := h.u_pos hτ
  have hden : 0 < r τ * dDisc (J τ) (Hfun g τ) := mul_pos (h.r_pos hτ) (h.d_pos hτ)
  exact div_pos (by positivity) hden

lemma SensitivityData.a1_lt {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    varA1 (r τ) (J τ) (Hfun g τ) < 573 / 1000 := by
  unfold varA1
  have hrpos : 0 < r τ := h.r_pos hτ
  have hr1 : 1 < r τ := h.one_lt_r hτ
  have hd : (869 / 1000 : ℝ) < dDisc (J τ) (Hfun g τ) := h.d_lower hτ
  have hdpos : 0 < dDisc (J τ) (Hfun g τ) := h.d_pos hτ
  have hu : uSmall (J τ) (Hfun g τ) < 87 / 100 := h.u_lt hτ
  have hden : 0 < r τ * dDisc (J τ) (Hfun g τ) := mul_pos hrpos hdpos
  rw [div_lt_iff₀ hden]
  have hnum : 2 * b * uSmall (J τ) (Hfun g τ) < 2 * b * (87 / 100) := by
    have h2b : 0 < 2 * b := by linarith [b_pos]
    exact mul_lt_mul_of_pos_left hu h2b
  have hrd : (869 / 1000 : ℝ) < r τ * dDisc (J τ) (Hfun g τ) := by
    calc
      (869 / 1000 : ℝ) < 1 * dDisc (J τ) (Hfun g τ) := by linarith
      _ < r τ * dDisc (J τ) (Hfun g τ) := mul_lt_mul_of_pos_right hr1 hdpos
  have hrat : 2 * b * (87 / 100) < (573 / 1000) * (869 / 1000) := by norm_num [b]
  have h2 : (573 / 1000 : ℝ) * (869 / 1000) <
      (573 / 1000) * (r τ * dDisc (J τ) (Hfun g τ)) :=
    mul_lt_mul_of_pos_left hrd (by norm_num)
  linarith

/-! ### `𝓛` 的一致下界与 `β=5/7` 时的负性 -/

/-- 对任意 `β`，`𝓛 > -4.8`。 -/
lemma SensitivityData.varL_gt_neg_24_over_5 {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) (β : ℝ) :
    -(24 / 5 : ℝ) < varL (r τ) (J τ) (Hfun g τ) β := by
  have hrpos : 0 < r τ := h.r_pos hτ
  have hr1 : 1 < r τ := h.one_lt_r hτ
  have hdpos : 0 < dDisc (J τ) (Hfun g τ) := h.d_pos hτ
  have hd : (869 / 1000 : ℝ) < dDisc (J τ) (Hfun g τ) := h.d_lower hτ
  have hupos : 0 < uSmall (J τ) (Hfun g τ) := h.u_pos hτ
  have hu_lt : uSmall (J τ) (Hfun g τ) < 87 / 100 := h.u_lt hτ
  have hJrsq : J τ / (r τ) ^ 2 ≤ jOne := h.J_div_r_sq_le_jOne hτ
  have hsq := L_square_identity (uSmall (J τ) (Hfun g τ)) (r τ)
    (dDisc (J τ) (Hfun g τ)) (varW (J τ) (Hfun g τ)) β
    (varA1 (r τ) (J τ) (Hfun g τ)) hrpos.ne' hdpos.ne' rfl
  have hsq_nonneg :
      0 ≤ (β + b * uSmall (J τ) (Hfun g τ) / r τ) ^ 2 /
        dDisc (J τ) (Hfun g τ) :=
    div_nonneg (sq_nonneg _) (le_of_lt hdpos)
  have hWbound : -(2 * jOne) < -(2 * varW (J τ) (Hfun g τ) / (r τ) ^ 2) := by
    have hu2 : 0 < 2 * uSmall (J τ) (Hfun g τ) / (r τ) ^ 2 := by positivity
    have hrew : -(2 * varW (J τ) (Hfun g τ) / (r τ) ^ 2) =
        -2 * (J τ / (r τ) ^ 2) + 2 * uSmall (J τ) (Hfun g τ) / (r τ) ^ 2 := by
      unfold varW
      field_simp [hrpos.ne']
      ring
    rw [hrew]
    have h2 : -2 * (J τ / (r τ) ^ 2) ≥ -(2 * jOne) := by linarith
    linarith
  have hu_sq_lt : (uSmall (J τ) (Hfun g τ)) ^ 2 < (87 / 100 : ℝ) ^ 2 := by
    nlinarith [hupos, hu_lt]
  have hratio :
      (uSmall (J τ) (Hfun g τ)) ^ 2 / ((r τ) ^ 2 * dDisc (J τ) (Hfun g τ)) <
        (87 / 100 : ℝ) ^ 2 / (869 / 1000) := by
    rw [div_lt_div_iff₀ (mul_pos (pow_pos hrpos 2) hdpos)
      (by norm_num : (0 : ℝ) < 869 / 1000)]
    have hden_gt : (869 / 1000 : ℝ) < (r τ) ^ 2 * dDisc (J τ) (Hfun g τ) := by
      have hr2 : 1 < (r τ) ^ 2 := by nlinarith
      calc
        (869 / 1000 : ℝ) < 1 * dDisc (J τ) (Hfun g τ) := by linarith
        _ < (r τ) ^ 2 * dDisc (J τ) (Hfun g τ) :=
          mul_lt_mul_of_pos_right hr2 hdpos
    have hA : (uSmall (J τ) (Hfun g τ)) ^ 2 * (869 / 1000) <
        (87 / 100 : ℝ) ^ 2 * (869 / 1000) :=
      mul_lt_mul_of_pos_right hu_sq_lt (by norm_num)
    have hB : (87 / 100 : ℝ) ^ 2 * (869 / 1000) <
        (87 / 100 : ℝ) ^ 2 * ((r τ) ^ 2 * dDisc (J τ) (Hfun g τ)) :=
      mul_lt_mul_of_pos_left hden_gt (by norm_num)
    linarith
  have hterm : b ^ 2 * (uSmall (J τ) (Hfun g τ)) ^ 2 /
        ((r τ) ^ 2 * dDisc (J τ) (Hfun g τ)) <
      b ^ 2 * (87 / 100 : ℝ) ^ 2 / (869 / 1000) := by
    have hb2pos : 0 < b ^ 2 := pow_pos b_pos 2
    have := mul_lt_mul_of_pos_left hratio hb2pos
    simpa [mul_div_assoc] using this
  have hconst : 2 * jOne + b ^ 2 * (87 / 100 : ℝ) ^ 2 / (869 / 1000) <
      (24 / 5 : ℝ) := by
    norm_num [jOne, b]
  have hfinal : -(24 / 5 : ℝ) <
      (β + b * uSmall (J τ) (Hfun g τ) / r τ) ^ 2 /
          dDisc (J τ) (Hfun g τ) -
        2 * varW (J τ) (Hfun g τ) / (r τ) ^ 2 -
        b ^ 2 * (uSmall (J τ) (Hfun g τ)) ^ 2 /
          ((r τ) ^ 2 * dDisc (J τ) (Hfun g τ)) := by
    nlinarith [hsq_nonneg, hWbound, hterm, hconst]
  unfold varL
  rw [hsq]
  exact hfinal

/-- 当 `β = 5/7` 时 `𝓛 < 0`。 -/
lemma SensitivityData.varL_lt_zero_at_five_sevenths {s T : ℝ} {g : ℝ → ℝ}
    {r J η B : ℝ → ℝ} (h : SensitivityData s T g r J η B) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 T) :
    varL (r τ) (J τ) (Hfun g τ) (5 / 7) < 0 := by
  have hrpos : 0 < r τ := h.r_pos hτ
  have hr1 : 1 < r τ := h.one_lt_r hτ
  have hrle : r τ ≤ R := h.r_le_R hτ
  have hdpos : 0 < dDisc (J τ) (Hfun g τ) := h.d_pos hτ
  have hd : (869 / 1000 : ℝ) < dDisc (J τ) (Hfun g τ) := h.d_lower hτ
  have hW : (1489 / 1000 : ℝ) < varW (J τ) (Hfun g τ) := h.W_gt hτ
  have ha1 : varA1 (r τ) (J τ) (Hfun g τ) < 573 / 1000 := h.a1_lt hτ
  have hWdiv : (1489 / 1000 : ℝ) / R ^ 2 < varW (J τ) (Hfun g τ) / (r τ) ^ 2 := by
    rw [div_lt_div_iff₀ (pow_pos R_pos 2) (pow_pos hrpos 2)]
    have hr2le : (r τ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (le_of_lt hrpos) hrle 2
    have h1 : (1489 / 1000 : ℝ) * (r τ) ^ 2 ≤ (1489 / 1000) * R ^ 2 :=
      mul_le_mul_of_nonneg_left hr2le (by norm_num)
    have h2 : (1489 / 1000 : ℝ) * R ^ 2 < varW (J τ) (Hfun g τ) * R ^ 2 :=
      mul_lt_mul_of_pos_right hW (pow_pos R_pos 2)
    linarith
  have hterm1 : varA1 (r τ) (J τ) (Hfun g τ) * (5 / 7) <
      (573 / 1000) * (5 / 7) := by
    exact mul_lt_mul_of_pos_right ha1 (by norm_num)
  have hterm2 : -(2 * varW (J τ) (Hfun g τ) / (r τ) ^ 2) <
      -(2 * ((1489 / 1000 : ℝ) / R ^ 2)) := by
    have h2 : 2 * ((1489 / 1000 : ℝ) / R ^ 2) <
        2 * (varW (J τ) (Hfun g τ) / (r τ) ^ 2) :=
      mul_lt_mul_of_pos_left hWdiv (by norm_num)
    have h3 : 2 * ((1489 / 1000 : ℝ) / R ^ 2) =
        2 * (1489 / 1000) / R ^ 2 := by ring
    have h4 : 2 * (varW (J τ) (Hfun g τ) / (r τ) ^ 2) =
        2 * varW (J τ) (Hfun g τ) / (r τ) ^ 2 := by ring
    rw [h3, h4] at h2
    linarith
  have hterm3 : (5 / 7 : ℝ) ^ 2 / dDisc (J τ) (Hfun g τ) <
      (5 / 7) ^ 2 / (869 / 1000) := by
    rw [div_lt_div_iff₀ hdpos (by norm_num : (0 : ℝ) < 869 / 1000)]
    have hpos : (0 : ℝ) < (5 / 7 : ℝ) ^ 2 := by norm_num
    exact mul_lt_mul_of_pos_left hd hpos
  have hsum : varL (r τ) (J τ) (Hfun g τ) (5 / 7) <
      (573 / 1000) * (5 / 7) - 2 * ((1489 / 1000 : ℝ) / R ^ 2) +
        (5 / 7 : ℝ) ^ 2 / (869 / 1000) := by
    unfold varL
    linarith [hterm1, hterm2, hterm3]
  have hrat : (573 / 1000) * (5 / 7) - 2 * ((1489 / 1000 : ℝ) / R ^ 2) +
      (5 / 7 : ℝ) ^ 2 / (869 / 1000) < 0 := by
    norm_num [R]
  linarith

/-! ### Riccati 方程 -/

/-- 在 `η≠0` 的内点，`β = B/η` 对 `τ` 的导数满足 `β' = u𝓛`。 -/
lemma SensitivityData.beta_hasDerivAt {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 T)
    (hη : η τ ≠ 0) :
    HasDerivAt (fun t => B t / η t)
      (uSmall (J τ) (Hfun g τ) *
        varL (r τ) (J τ) (Hfun g τ) (B τ / η τ)) τ := by
  have hτIco : τ ∈ Set.Ico 0 T := ⟨le_of_lt hτ.1, hτ.2⟩
  have hτIcc : τ ∈ Set.Icc 0 T := ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
  have hηd : HasDerivAt η (varEtaDot (J τ) (Hfun g τ) (B τ)) τ :=
    (h.heta_ode τ hτ).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hBd : HasDerivAt B (varBDot (r τ) (J τ) (Hfun g τ) (η τ) (B τ)) τ :=
    (h.hB_ode τ hτ).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hqd := hBd.div hηd hη
  refine hqd.congr_deriv ?_
  have hr : r τ ≠ 0 := (h.r_pos hτIcc).ne'
  have hd : dDisc (J τ) (Hfun g τ) ≠ 0 := (h.d_pos hτIcc).ne'
  have hu : uSmall (J τ) (Hfun g τ) ≠ 0 := (h.u_pos hτIcc).ne'
  unfold varBDot varEtaDot varL varA1 varF varW
  field_simp [hη, hr, hd, hu]
  ring

/-- 以 `deriv` 形式写出的 Riccati 方程：`β_τ = u𝓛`。 -/
lemma SensitivityData.beta_deriv_eq {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 T)
    (hη : η τ ≠ 0) :
    deriv (fun t => B t / η t) τ =
      uSmall (J τ) (Hfun g τ) *
        varL (r τ) (J τ) (Hfun g τ) (B τ / η τ) :=
  (h.beta_hasDerivAt hτ hη).deriv

/-! ### 一阶障碍引理 -/

/-- 若 `f(0)<c`，且 `f` 在内部穿过水平线 `c` 时导数严格为负，则 `f≤c`。 -/
lemma le_const_of_deriv_neg_at_eq {f f' : ℝ → ℝ} {T c : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hderiv : ∀ x ∈ Set.Ioo 0 T, HasDerivAt f (f' x) x)
    (h0 : f 0 < c)
    (hneg : ∀ x ∈ Set.Ioo 0 T, f x = c → f' x < 0) :
    ∀ x ∈ Set.Icc 0 T, f x ≤ c := by
  intro y hy
  by_contra hnot
  push Not at hnot
  have hypos : 0 < y := by
    rcases lt_or_eq_of_le hy.1 with hpos | heq
    · exact hpos
    · rw [← heq] at hnot
      linarith
  let S : Set ℝ := {t | t ∈ Set.Icc 0 y ∧ f t ≤ c}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hy.1⟩, le_of_lt h0⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hSbdd : BddAbove S := ⟨y, fun t ht => ht.1.2⟩
  let z := sSup S
  have hzle : z ≤ y := csSup_le hSne (fun t ht => ht.1.2)
  have hzge0 : 0 ≤ z := le_csSup hSbdd h0S
  have hzlt : z < y := by
    have hsub : Set.Icc (0 : ℝ) y ⊆ Set.Icc 0 T :=
      fun t ht => ⟨ht.1, le_trans ht.2 hy.2⟩
    have hycont : ContinuousWithinAt f (Set.Icc 0 y) y :=
      (hf.mono hsub) y ⟨hypos.le, le_rfl⟩
    have hyev : ∀ᶠ t in 𝓝[Set.Icc 0 y] y, c < f t :=
      hycont.tendsto.eventually (isOpen_Ioi.mem_nhds hnot)
    rw [eventually_iff, Metric.mem_nhdsWithin_iff] at hyev
    obtain ⟨δ, hδpos, hδ⟩ := hyev
    let t0 : ℝ := y - min (δ / 2) (y / 2)
    have hminpos : 0 < min (δ / 2) (y / 2) :=
      lt_min (half_pos hδpos) (half_pos hypos)
    have ht0lt : t0 < y := by
      dsimp [t0]
      linarith [hminpos]
    have ht0pos : 0 < t0 := by
      dsimp [t0]
      have hle : min (δ / 2) (y / 2) ≤ y / 2 := min_le_right _ _
      linarith
    have hdist : dist t0 y < δ := by
      rw [Real.dist_eq]
      have hdiff : t0 - y = -min (δ / 2) (y / 2) := by
        dsimp [t0]
        ring
      rw [hdiff, abs_neg, abs_of_pos hminpos]
      have hle : min (δ / 2) (y / 2) ≤ δ / 2 := min_le_left _ _
      linarith
    have hft0 : c < f t0 := by
      apply hδ
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_ball] using hdist
      · exact ⟨le_of_lt ht0pos, le_of_lt ht0lt⟩
    have hle : z ≤ t0 := by
      apply csSup_le hSne
      intro t ht
      by_contra hgt
      push Not at hgt
      have htpos : 0 < t := lt_trans ht0pos hgt
      have htt : t ≤ y := ht.1.2
      have hty : t < y := lt_of_le_of_ne htt (by
        intro heq
        rw [heq] at ht
        linarith [ht.2])
      have hdist' : dist t y < δ := by
        rw [Real.dist_eq]
        have hneg : t - y < 0 := by linarith
        rw [abs_of_neg hneg]
        have hyt : y - t0 = min (δ / 2) (y / 2) := by
          dsimp [t0]
          ring
        have hle' : min (δ / 2) (y / 2) ≤ δ / 2 := min_le_left _ _
        linarith
      have hft : c < f t := by
        apply hδ
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_ball] using hdist'
        · exact ⟨le_of_lt htpos, htt⟩
      linarith [ht.2]
    linarith
  have hzpos : 0 < z := by
    have hsub : Set.Icc (0 : ℝ) y ⊆ Set.Icc 0 T :=
      fun t ht => ⟨ht.1, le_trans ht.2 hy.2⟩
    have h0cont : ContinuousWithinAt f (Set.Icc 0 y) 0 :=
      (hf.mono hsub) 0 ⟨le_rfl, hy.1⟩
    have h0ev : ∀ᶠ t in 𝓝[Set.Icc 0 y] 0, f t < c :=
      h0cont.tendsto.eventually (isOpen_Iio.mem_nhds h0)
    rw [eventually_iff, Metric.mem_nhdsWithin_iff] at h0ev
    obtain ⟨δ, hδpos, hδ⟩ := h0ev
    let t1 : ℝ := min (δ / 2) (y / 2)
    have ht1pos : 0 < t1 := lt_min (half_pos hδpos) (half_pos hypos)
    have ht1lt : t1 < y := by
      dsimp [t1]
      have hle : min (δ / 2) (y / 2) ≤ y / 2 := min_le_right _ _
      linarith
    have hdist : dist t1 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht1pos]
      have hle : t1 ≤ δ / 2 := min_le_left _ _
      linarith
    have ht1S : t1 ∈ S := by
      refine ⟨⟨le_of_lt ht1pos, le_of_lt ht1lt⟩, ?_⟩
      have hft : f t1 < c := by
        apply hδ
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_ball] using hdist
        · exact ⟨le_of_lt ht1pos, le_of_lt ht1lt⟩
      exact le_of_lt hft
    have := le_csSup hSbdd ht1S
    linarith
  have hzT : z < T := lt_of_lt_of_le hzlt hy.2
  have hzcont : ContinuousAt f z :=
    hf.continuousAt (Icc_mem_nhds hzpos hzT)
  have hfz_le : f z ≤ c := by
    by_contra hgt
    push Not at hgt
    have hev : ∀ᶠ t in 𝓝 z, c < f t :=
      hzcont.tendsto.eventually (isOpen_Ioi.mem_nhds hgt)
    rw [eventually_iff, Metric.mem_nhds_iff] at hev
    obtain ⟨ε, hεpos, hε⟩ := hev
    obtain ⟨t, htS, hzt⟩ := exists_lt_of_lt_csSup hSne
      (show z - ε < z by linarith)
    have htz : t ≤ z := le_csSup hSbdd htS
    have hdist : dist t z < ε := by
      rw [Real.dist_eq]
      have hle : t - z ≤ 0 := by linarith
      rw [abs_of_nonpos hle]
      linarith
    have hft : c < f t := hε (by simpa [Metric.mem_ball] using hdist)
    linarith [htS.2]
  have hfz_ge : c ≤ f z := by
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ t in 𝓝 z, f t < c :=
      hzcont.tendsto.eventually (isOpen_Iio.mem_nhds hlt)
    rw [eventually_iff, Metric.mem_nhds_iff] at hev
    obtain ⟨ε, hεpos, hε⟩ := hev
    let t2 : ℝ := z + min (ε / 2) ((y - z) / 2)
    have hgap : 0 < y - z := by linarith
    have hminpos : 0 < min (ε / 2) ((y - z) / 2) :=
      lt_min (half_pos hεpos) (half_pos hgap)
    have ht2gt : z < t2 := by
      dsimp [t2]
      linarith
    have ht2lt : t2 < y := by
      have hle : min (ε / 2) ((y - z) / 2) ≤ (y - z) / 2 := min_le_right _ _
      dsimp [t2]
      linarith
    have hdist : dist t2 z < ε := by
      rw [Real.dist_eq]
      have hdiff : t2 - z = min (ε / 2) ((y - z) / 2) := by
        dsimp [t2]
        ring
      rw [hdiff, abs_of_pos hminpos]
      have hle : min (ε / 2) ((y - z) / 2) ≤ ε / 2 := min_le_left _ _
      linarith
    have hft2 : f t2 < c := hε (by simpa [Metric.mem_ball] using hdist)
    have ht2S : t2 ∈ S :=
      ⟨⟨le_of_lt (lt_trans hzpos ht2gt), le_of_lt ht2lt⟩, le_of_lt hft2⟩
    have := le_csSup hSbdd ht2S
    linarith
  have hfz : f z = c := le_antisymm hfz_le hfz_ge
  have hright : ∀ t ∈ Set.Ioo z y, c < f t := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S :=
      ⟨⟨le_of_lt (lt_trans hzpos ht.1), le_of_lt ht.2⟩, hle⟩
    have := le_csSup hSbdd htS
    linarith [ht.1]
  have hz0T : z ∈ Set.Ioo 0 T := ⟨hzpos, hzT⟩
  have hd := hderiv z hz0T
  have hslope_tend : Tendsto (slope f z) (𝓝[>] z) (𝓝 (f' z)) :=
    hd.tendsto_slope.mono_left
      (nhdsWithin_mono z (fun t (ht : z < t) => ne_of_gt ht))
  have hev_pos : ∀ᶠ t in 𝓝[>] z, 0 < slope f z t := by
    filter_upwards [Ioo_mem_nhdsGT hzlt] with t ht
    have hft : c < f t := hright t ht
    have hnum : 0 < f t - f z := by linarith [hfz]
    have hden : 0 < t - z := by linarith [ht.1]
    have : 0 < (t - z)⁻¹ * (f t - f z) := by positivity
    simpa [slope] using this
  have hnonneg : (0 : ℝ) ≤ f' z :=
    ge_of_tendsto hslope_tend (by filter_upwards [hev_pos] with t ht; linarith)
  have hnegz := hneg z hz0T hfz
  linarith

/-! ### `β` 的上障碍 -/

/-- 在 `[0,τ]` 上若 `η>0`，则 `β≤5/7`。 -/
lemma SensitivityData.beta_le_five_sevenths_on {s T : ℝ} {g : ℝ → ℝ}
    {r J η B : ℝ → ℝ} (h : SensitivityData s T g r J η B) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 T) (hηpos : ∀ t ∈ Set.Icc 0 τ, 0 < η t) :
    ∀ t ∈ Set.Icc 0 τ, B t / η t ≤ 5 / 7 := by
  have hcont : ContinuousOn (fun t => B t / η t) (Set.Icc 0 τ) := by
    have hBcont : ContinuousOn B (Set.Icc 0 τ) :=
      h.hB_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 hτ.2⟩)
    have hηcont : ContinuousOn η (Set.Icc 0 τ) :=
      h.heta_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 hτ.2⟩)
    exact hBcont.div hηcont (fun t ht => (hηpos t ht).ne')
  have hderiv : ∀ x ∈ Set.Ioo 0 τ, HasDerivAt (fun t => B t / η t)
      (uSmall (J x) (Hfun g x) *
        varL (r x) (J x) (Hfun g x) (B x / η x)) x := by
    intro x hx
    have hxT : x ∈ Set.Ioo 0 T := ⟨hx.1, lt_of_lt_of_le hx.2 hτ.2⟩
    have hxIccτ : x ∈ Set.Icc 0 τ := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    exact h.beta_hasDerivAt hxT (hηpos x hxIccτ).ne'
  have h0 : (fun t => B t / η t) 0 < 5 / 7 := by
    simpa using (h.beta_zero_bounds).2
  have hneg : ∀ x ∈ Set.Ioo 0 τ, (fun t => B t / η t) x = 5 / 7 →
      (uSmall (J x) (Hfun g x) *
        varL (r x) (J x) (Hfun g x) (B x / η x)) < 0 := by
    intro x hx hxeq
    have hxIccT : x ∈ Set.Icc 0 T :=
      ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hτ.2⟩
    have hu : 0 < uSmall (J x) (Hfun g x) := h.u_pos hxIccT
    have hL : varL (r x) (J x) (Hfun g x) (5 / 7) < 0 :=
      h.varL_lt_zero_at_five_sevenths hxIccT
    have hxeq' : B x / η x = 5 / 7 := hxeq
    rw [hxeq']
    exact mul_neg_of_pos_of_neg hu hL
  exact le_const_of_deriv_neg_at_eq (T := τ) (c := 5 / 7) hcont hderiv h0 hneg

/-! ### `η` 的指数下界 -/

/-- 若在 `[0,τ]` 上 `η>0` 且 `β≤5/7`，则 `η(τ)>exp(-5(R-1)/(7·0.869))`。 -/
lemma SensitivityData.eta_lower_sharp_of_beta_upper {s T : ℝ} {g : ℝ → ℝ}
    {r J η B : ℝ → ℝ} (h : SensitivityData s T g r J η B) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 T) (hηpos : ∀ t ∈ Set.Icc 0 τ, 0 < η t)
    (hbetale : ∀ t ∈ Set.Icc 0 τ, B t / η t ≤ 5 / 7) :
    Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000))) < η τ := by
  let d0 : ℝ := 869 / 1000
  have hd0pos : 0 < d0 := by norm_num [d0]
  let K : ℝ → ℝ := fun t => (5 / 7 : ℝ) * (r t - s) / d0
  let G : ℝ → ℝ := fun t => η t * Real.exp (K t)
  let f' : ℝ → ℝ := fun t => Real.exp (K t) *
    (varEtaDot (J t) (Hfun g t) (B t) +
      η t * ((5 / 7 : ℝ) * uSmall (J t) (Hfun g t) / d0))
  have hηcont : ContinuousOn η (Set.Icc 0 τ) :=
    h.heta_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 hτ.2⟩)
  have hrcont : ContinuousOn r (Set.Icc 0 τ) :=
    h.hpost.hr_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 hτ.2⟩)
  have hKcont : ContinuousOn K (Set.Icc 0 τ) := by
    unfold K
    have h1 : ContinuousOn (fun t : ℝ => (5 / 7 : ℝ) * (r t - s)) (Set.Icc 0 τ) :=
      continuousOn_const.mul (hrcont.sub continuousOn_const)
    exact h1.div_const d0
  have hGcont : ContinuousOn G (Set.Icc 0 τ) := by
    have hexpcont : ContinuousOn (fun t : ℝ => Real.exp (K t)) (Set.Icc 0 τ) :=
      Real.continuous_exp.comp_continuousOn hKcont
    exact hηcont.mul hexpcont
  have hGderiv : ∀ t ∈ Set.Ioo 0 τ, HasDerivAt G (f' t) t := by
    intro t ht
    have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 hτ.2⟩
    have htIco : t ∈ Set.Ico 0 T := ⟨le_of_lt ht.1, htT.2⟩
    have hηd : HasDerivAt η (varEtaDot (J t) (Hfun g t) (B t)) t :=
      (h.heta_ode t htT).hasDerivAt (Icc_mem_nhds ht.1 htT.2)
    have hrd : HasDerivAt r (uSmall (J t) (Hfun g t)) t :=
      (h.hpost.hr_ode t htIco).hasDerivAt (Icc_mem_nhds ht.1 htT.2)
    have hKd : HasDerivAt K ((5 / 7 : ℝ) * uSmall (J t) (Hfun g t) / d0) t := by
      unfold K
      have h1 := ((hrd.sub_const s).const_mul (5 / 7 : ℝ)).div_const d0
      exact h1
    have hExpd : HasDerivAt (fun t : ℝ => Real.exp (K t))
        (Real.exp (K t) * ((5 / 7 : ℝ) * uSmall (J t) (Hfun g t) / d0)) t :=
      hKd.exp
    have hGd := hηd.mul hExpd
    convert hGd using 1
    unfold f'
    ring
  have hGmono : MonotoneOn G (Set.Icc 0 τ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ) hGcont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hGderiv t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 hτ.2⟩
      have htIccT : t ∈ Set.Icc 0 T := ⟨le_of_lt ht.1, le_of_lt htT.2⟩
      have htIccτ : t ∈ Set.Icc 0 τ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hηt : 0 < η t := hηpos t htIccτ
      have hβ : B t / η t ≤ 5 / 7 := hbetale t htIccτ
      have hupos : 0 < uSmall (J t) (Hfun g t) := h.u_pos htIccT
      have hdpos : 0 < dDisc (J t) (Hfun g t) := h.d_pos htIccT
      have hd0le : d0 ≤ dDisc (J t) (Hfun g t) := by
        have hd := h.d_lower htIccT
        dsimp [d0]
        linarith
      have h1 : (B t / η t) / dDisc (J t) (Hfun g t) ≤
          (5 / 7 : ℝ) / dDisc (J t) (Hfun g t) :=
        div_le_div_of_nonneg_right hβ (le_of_lt hdpos)
      have h2 : (5 / 7 : ℝ) / dDisc (J t) (Hfun g t) ≤ (5 / 7 : ℝ) / d0 :=
        div_le_div_of_nonneg_left (by norm_num) hd0pos hd0le
      have hbracket : 0 ≤ (5 / 7 : ℝ) / d0 - (B t / η t) / dDisc (J t) (Hfun g t) := by
        linarith
      have hrew : f' t = Real.exp (K t) * η t * uSmall (J t) (Hfun g t) *
          ((5 / 7 : ℝ) / d0 - (B t / η t) / dDisc (J t) (Hfun g t)) := by
        unfold f' varEtaDot
        field_simp [hηt.ne', hdpos.ne', hd0pos.ne']
        ring
      rw [hrew]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos (K t))) (le_of_lt hηt))
          (le_of_lt hupos)) hbracket
  have hG0 : G 0 = 1 := by
    dsimp [G, K]
    rw [h.heta0, h.hpost.hr0]
    norm_num
  have hGle : G 0 ≤ G τ := hGmono ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ hτ.1
  have hprod : 1 ≤ η τ * Real.exp (K τ) := by
    rw [hG0] at hGle
    simpa [G] using hGle
  have hexp_le : Real.exp (-(K τ)) ≤ η τ := by
    have h1 : 1 / Real.exp (K τ) ≤ η τ :=
      (div_le_iff₀ (Real.exp_pos (K τ))).2 hprod
    have h2 : Real.exp (-(K τ)) = 1 / Real.exp (K τ) := by
      rw [Real.exp_neg, one_div]
    rw [h2]
    exact h1
  have hKlt : K τ < (5 / 7 : ℝ) * (R - 1) / d0 := by
    dsimp [K]
    have hrle : r τ ≤ R := h.r_le_R hτ
    have hs1 : 1 < s := h.hs.1
    have hnum : r τ - s < R - 1 := by linarith
    have h1 : (5 / 7 : ℝ) * (r τ - s) < (5 / 7) * (R - 1) :=
      mul_lt_mul_of_pos_left hnum (by norm_num)
    exact (div_lt_div_iff₀ hd0pos hd0pos).2 (mul_lt_mul_of_pos_right h1 hd0pos)
  have hExpLt : Real.exp (-((5 / 7 : ℝ) * (R - 1) / d0)) < Real.exp (-(K τ)) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have hMain : Real.exp (-((5 / 7 : ℝ) * (R - 1) / d0)) < η τ :=
    lt_of_lt_of_le hExpLt hexp_le
  simpa [d0] using hMain

/-! ### `η` 的正性 -/

/-- 由 `β≤5/7` 与初值 `η(0)=1`，变分量 `η` 在整段解上严格为正。 -/
lemma SensitivityData.eta_pos {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    0 < η τ := by
  have hno : ∀ u ∈ Set.Icc 0 T, η u ≠ 0 := by
    intro u hu hzero
    let Z : Set ℝ := {t | t ∈ Set.Icc 0 T ∧ η t = 0}
    have hZne : Z.Nonempty := ⟨u, hu, hzero⟩
    have hZbdd : BddBelow Z := ⟨0, fun t ht => ht.1.1⟩
    have hZclosed : IsClosed Z := by
      have h1 : IsClosed (Set.Icc 0 T ∩ η ⁻¹' {0}) :=
        h.heta_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      convert h1 using 1
      ext t
      simp [Z, and_comm]
    let z := sInf Z
    have hzZ : z ∈ Z := hZclosed.csInf_mem hZne hZbdd
    have hzIcc : z ∈ Set.Icc 0 T := hzZ.1
    have hzval : η z = 0 := hzZ.2
    have hzpos : 0 < z := by
      rcases lt_or_eq_of_le hzIcc.1 with hpos | heq
      · exact hpos
      · exfalso
        rw [← heq, h.heta0] at hzval
        norm_num at hzval
    have hpos_before : ∀ t ∈ Set.Icc 0 T, t < z → 0 < η t := by
      intro t ht htz
      have hne : η t ≠ 0 := by
        intro htzero
        have htZ : t ∈ Z := ⟨ht, htzero⟩
        have := csInf_le hZbdd htZ
        linarith
      have hnonneg : 0 ≤ η t := by
        by_contra hneg
        push Not at hneg
        have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T :=
          fun x hx => ⟨hx.1, le_trans hx.2 (le_trans (le_of_lt htz) hzIcc.2)⟩
        have hcont : ContinuousOn η (Set.Icc 0 t) := h.heta_cont.mono hsub
        have hmem : (0 : ℝ) ∈ Set.Icc (η t) (η 0) :=
          ⟨le_of_lt hneg, by rw [h.heta0]; norm_num⟩
        obtain ⟨c, hcIcc, hcval⟩ := (intermediate_value_Icc' ht.1 hcont) hmem
        have hcpos : 0 < c := by
          rcases eq_or_lt_of_le hcIcc.1 with heq | hgt
          · exfalso
            rw [← heq, h.heta0] at hcval
            norm_num at hcval
          · exact hgt
        have hcZ : c ∈ Z :=
          ⟨⟨le_of_lt hcpos, le_trans hcIcc.2 (le_trans (le_of_lt htz) hzIcc.2)⟩,
            by simpa using hcval⟩
        have := csInf_le hZbdd hcZ
        linarith [hcIcc.2, htz]
      exact lt_of_le_of_ne hnonneg (Ne.symm hne)
    have htend : Tendsto η (𝓝[<] z) (𝓝 (η z)) := by
      have hfilt : 𝓝[<] z ≤ 𝓝[Set.Icc 0 T] z := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT hzpos]
        exact nhdsWithin_mono z
          (fun x hx => ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hzIcc.2⟩)
      exact (h.heta_cont.continuousWithinAt hzIcc).mono_left hfilt
    have hev : ∀ᶠ t in 𝓝[<] z,
        Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000))) ≤ η t := by
      filter_upwards [Ioo_mem_nhdsLT hzpos] with t ht
      have htIccT : t ∈ Set.Icc 0 T :=
        ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hzIcc.2⟩
      have hηpos_t : ∀ x ∈ Set.Icc 0 t, 0 < η x := by
        intro x hx
        apply hpos_before x
        · exact ⟨hx.1, le_trans hx.2 (le_trans (le_of_lt ht.2) hzIcc.2)⟩
        · exact lt_of_le_of_lt hx.2 ht.2
      have hβle_t : ∀ x ∈ Set.Icc 0 t, B x / η x ≤ 5 / 7 :=
        h.beta_le_five_sevenths_on htIccT hηpos_t
      have hlow := h.eta_lower_sharp_of_beta_upper htIccT hηpos_t hβle_t
      exact le_of_lt hlow
    have hCpos : 0 < Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000))) :=
      Real.exp_pos _
    have hCge : Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000))) ≤ η z :=
      ge_of_tendsto htend hev
    linarith
  have hnonneg : 0 ≤ η τ := by
    by_contra hneg
    push Not at hneg
    have hsub : Set.Icc (0 : ℝ) τ ⊆ Set.Icc 0 T :=
      fun x hx => ⟨hx.1, le_trans hx.2 hτ.2⟩
    have hcont : ContinuousOn η (Set.Icc 0 τ) := h.heta_cont.mono hsub
    have hmem : (0 : ℝ) ∈ Set.Icc (η τ) (η 0) :=
      ⟨le_of_lt hneg, by rw [h.heta0]; norm_num⟩
    obtain ⟨c, hcIcc, hcval⟩ := (intermediate_value_Icc' hτ.1 hcont) hmem
    exact hno c ⟨hcIcc.1, le_trans hcIcc.2 hτ.2⟩ hcval
  exact lt_of_le_of_ne hnonneg (Ne.symm (hno τ hτ))

/-! ### 引理 2.2 的全局界 -/

/-- 在整段解上 `β≤5/7`。 -/
lemma SensitivityData.beta_upper {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    B τ / η τ ≤ 5 / 7 :=
  h.beta_le_five_sevenths_on hτ
    (fun _ ht => h.eta_pos ⟨ht.1, le_trans ht.2 hτ.2⟩)
    τ ⟨hτ.1, le_rfl⟩

/-- 在整段解上 `β>-4/5`。 -/
lemma SensitivityData.beta_lower {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    -(4 / 5 : ℝ) < B τ / η τ := by
  by_cases hτ0 : τ = 0
  · subst hτ0
    have h0 := (h.beta_zero_bounds).1
    linarith
  · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
    let Gβ : ℝ → ℝ := fun t => B t / η t + (24 / 5 : ℝ) * (r t - s)
    have hcontG : ContinuousOn Gβ (Set.Icc 0 τ) := by
      have hBcont : ContinuousOn B (Set.Icc 0 τ) :=
        h.hB_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 hτ.2⟩)
      have hηcont : ContinuousOn η (Set.Icc 0 τ) :=
        h.heta_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 hτ.2⟩)
      have hratio : ContinuousOn (fun t => B t / η t) (Set.Icc 0 τ) :=
        hBcont.div hηcont
          (fun t ht => (h.eta_pos ⟨ht.1, le_trans ht.2 hτ.2⟩).ne')
      have hrcont : ContinuousOn r (Set.Icc 0 τ) :=
        h.hpost.hr_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 hτ.2⟩)
      exact hratio.add (continuousOn_const.mul (hrcont.sub continuousOn_const))
    have hderivG : ∀ t ∈ Set.Ioo 0 τ, HasDerivAt Gβ
        (uSmall (J t) (Hfun g t) *
          (varL (r t) (J t) (Hfun g t) (B t / η t) + 24 / 5)) t := by
      intro t ht
      have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 hτ.2⟩
      have htIccT : t ∈ Set.Icc 0 T := ⟨le_of_lt ht.1, le_of_lt htT.2⟩
      have hβd : HasDerivAt (fun x => B x / η x)
          (uSmall (J t) (Hfun g t) *
            varL (r t) (J t) (Hfun g t) (B t / η t)) t :=
        h.beta_hasDerivAt htT (h.eta_pos htIccT).ne'
      have hrd : HasDerivAt r (uSmall (J t) (Hfun g t)) t :=
        (h.hpost.hr_ode t ⟨le_of_lt ht.1, htT.2⟩).hasDerivAt (Icc_mem_nhds ht.1 htT.2)
      have hGd := hβd.add ((hrd.sub_const s).const_mul (24 / 5 : ℝ))
      convert hGd using 1
      ring
    have hGstrict : StrictMonoOn Gβ (Set.Icc 0 τ) := by
      apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 τ) hcontG
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderivG t ht).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htT : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 hτ.2⟩
        have htIccT : t ∈ Set.Icc 0 T := ⟨le_of_lt ht.1, le_of_lt htT.2⟩
        have hu : 0 < uSmall (J t) (Hfun g t) := h.u_pos htIccT
        have hL : -(24 / 5 : ℝ) <
            varL (r t) (J t) (Hfun g t) (B t / η t) :=
          h.varL_gt_neg_24_over_5 htIccT (B t / η t)
        exact mul_pos hu (by linarith)
    have hGlt : Gβ 0 < Gβ τ :=
      hGstrict ⟨le_rfl, le_of_lt hτpos⟩ ⟨le_of_lt hτpos, le_rfl⟩ hτpos
    have hGlt' : B 0 / η 0 < B τ / η τ + (24 / 5 : ℝ) * (r τ - s) := by
      simpa [Gβ, h.hpost.hr0] using hGlt
    have h0 := (h.beta_zero_bounds).1
    have hrlt : r τ - s < R - 1 := by
      have hle := h.r_le_R hτ
      have hs := h.hs.1
      linarith
    have hdist : (24 / 5 : ℝ) * (r τ - s) < (24 / 5) * (R - 1) :=
      mul_lt_mul_of_pos_left hrlt (by norm_num)
    have hRval : (24 / 5 : ℝ) * (R - 1) = 6 / 5 := by norm_num [R]
    linarith

/-- 引理 2.2 中 `β` 的统一下上界。 -/
lemma SensitivityData.beta_bounds {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    -(4 / 5 : ℝ) < B τ / η τ ∧ B τ / η τ ≤ 5 / 7 :=
  ⟨h.beta_lower hτ, h.beta_upper hτ⟩

/-- 在整段解上 `η(τ)>exp(-5(R-1)/(7·0.869))`。 -/
lemma SensitivityData.eta_lower_sharp {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000))) < η τ :=
  h.eta_lower_sharp_of_beta_upper hτ
    (fun _ ht => h.eta_pos ⟨ht.1, le_trans ht.2 hτ.2⟩)
    (fun _ ht => h.beta_upper ⟨ht.1, le_trans ht.2 hτ.2⟩)

/-! ### 出口压力变化率的标量内核 -/

/-- `F=2W/r` 的下界 `F>2·1.489/R`。 -/
lemma SensitivityData.varF_gt {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    (2 * (1489 / 1000 : ℝ)) / R < varF (r τ) (J τ) (Hfun g τ) := by
  unfold varF
  have hrpos : 0 < r τ := h.r_pos hτ
  have hrle : r τ ≤ R := h.r_le_R hτ
  have hW := h.W_gt hτ
  rw [div_lt_div_iff₀ R_pos hrpos]
  have h1 : (1489 / 1000 : ℝ) * r τ ≤ (1489 / 1000) * R :=
    mul_le_mul_of_nonneg_left hrle (by norm_num)
  have h2 : (1489 / 1000 : ℝ) * R < varW (J τ) (Hfun g τ) * R :=
    mul_lt_mul_of_pos_right hW R_pos
  unfold varW at h2
  nlinarith

/-- `Λ=F-β>0`。 -/
lemma SensitivityData.Lambda_pos {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    0 < varF (r τ) (J τ) (Hfun g τ) - B τ / η τ := by
  have hF := h.varF_gt hτ
  have hFconst : (5 / 7 : ℝ) < (2 * (1489 / 1000 : ℝ)) / R := by norm_num [R]
  have hβ := h.beta_upper hτ
  linarith

/-- 式 (2.4.8) 的标量常数：`ηΛ>1.35=27/20`。 -/
lemma SensitivityData.eta_mul_Lambda_gt {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    (27 / 20 : ℝ) <
      η τ * (varF (r τ) (J τ) (Hfun g τ) - B τ / η τ) := by
  have hηlow := h.eta_lower_sharp hτ
  have hηpos : 0 < η τ := h.eta_pos hτ
  have hF := h.varF_gt hτ
  have hβ := h.beta_upper hτ
  have hApos : 0 < (2 * (1489 / 1000 : ℝ)) / R - 5 / 7 := by norm_num [R]
  have hΛ : (2 * (1489 / 1000 : ℝ)) / R - 5 / 7 <
      varF (r τ) (J τ) (Hfun g τ) - B τ / η τ := by linarith
  have hbase_nonneg :
      (0 : ℝ) ≤ 1 - ((5 / 7 : ℝ) * (R - 1) / (869 / 1000)) / 4 := by norm_num [R]
  have hbase :
      (1 - ((5 / 7 : ℝ) * (R - 1) / (869 / 1000)) / 4) ^ 4 ≤
        Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000))) := by
    have h := Real.add_one_le_exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000)) / 4)
    have h' : 1 - ((5 / 7 : ℝ) * (R - 1) / (869 / 1000)) / 4 ≤
        Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000)) / 4) := by
      linarith
    have hp := pow_le_pow_left₀ hbase_nonneg h' 4
    have hexp_pow :
        Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000)) / 4) ^ 4 =
          Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000))) := by
      rw [← Real.exp_nsmul]
      congr 1
      norm_num
    rwa [hexp_pow] at hp
  have hbase_val : (27 / 20 : ℝ) <
      (1 - ((5 / 7 : ℝ) * (R - 1) / (869 / 1000)) / 4) ^ 4 *
        ((2 * (1489 / 1000 : ℝ)) / R - 5 / 7) := by
    norm_num [R]
  have hprod_le :
      (1 - ((5 / 7 : ℝ) * (R - 1) / (869 / 1000)) / 4) ^ 4 *
          ((2 * (1489 / 1000 : ℝ)) / R - 5 / 7) ≤
        Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000))) *
          ((2 * (1489 / 1000 : ℝ)) / R - 5 / 7) :=
    mul_le_mul_of_nonneg_right hbase (le_of_lt hApos)
  have h3 : (27 / 20 : ℝ) <
      Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000))) *
        ((2 * (1489 / 1000 : ℝ)) / R - 5 / 7) :=
    lt_of_lt_of_le hbase_val hprod_le
  have h1 : Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000))) *
        ((2 * (1489 / 1000 : ℝ)) / R - 5 / 7) <
      η τ * ((2 * (1489 / 1000 : ℝ)) / R - 5 / 7) :=
    mul_lt_mul_of_pos_right hηlow hApos
  have h2 : η τ * ((2 * (1489 / 1000 : ℝ)) / R - 5 / 7) <
      η τ * (varF (r τ) (J τ) (Hfun g τ) - B τ / η τ) :=
    mul_lt_mul_of_pos_left hΛ hηpos
  linarith

/-! ### 出口时刻的导数 -/

/-- 出口时刻导数的候选值 `t_s=-η/u`。 -/
def exitTimeDeriv (ηv uv : ℝ) : ℝ := -ηv / uv

lemma exitTimeDeriv_neg {ηv uv : ℝ} (hη : 0 < ηv) (hu : 0 < uv) :
    exitTimeDeriv ηv uv < 0 := by
  unfold exitTimeDeriv
  have hdiv : 0 < ηv / uv := div_pos hη hu
  have hEq : -ηv / uv = -(ηv / uv) := by ring
  rw [hEq]
  exact neg_lt_zero.mpr hdiv

/-- 隐函数求导的链式法则内核：若 `r(T(s),s)=R`，则 `T'(s)=-η/u`。 -/
theorem deriv_exitTime_eq_neg_of_implicit
    {s0 Rval u ηv : ℝ} {Tfun : ℝ → ℝ} {r2 : ℝ × ℝ → ℝ}
    (hout : DifferentiableAt ℝ Tfun s0)
    (hdiff : DifferentiableAt ℝ r2 (Tfun s0, s0))
    (hconst : (fun s => r2 (Tfun s, s)) =ᶠ[𝓝 s0] fun _ => Rval)
    (hcurve : HasDerivAt (fun τ => r2 (τ, s0)) u (Tfun s0))
    (hs : HasDerivAt (fun s => r2 (Tfun s0, s)) ηv s0)
    (hη : 0 < ηv) (hu : 0 < u) :
    deriv Tfun s0 = exitTimeDeriv ηv u ∧ deriv Tfun s0 < 0 := by
  let L : ℝ := deriv Tfun s0
  have hT : HasDerivAt Tfun L s0 := by
    dsimp [L]
    exact hout.hasDerivAt
  let F := fderiv ℝ r2 (Tfun s0, s0)
  have hF : HasFDerivAt r2 F (Tfun s0, s0) := hdiff.hasFDerivAt
  have hF10 : F (1, 0) = u := by
    have hslice : HasDerivAt (fun τ : ℝ => ((τ, s0) : ℝ × ℝ))
        ((1, 0) : ℝ × ℝ) (Tfun s0) := by
      simpa using (hasDerivAt_id (Tfun s0)).prodMk (hasDerivAt_const (Tfun s0) s0)
    have hcomp := hF.comp_hasDerivAt (x := Tfun s0) hslice
    have hcomp' : HasDerivAt (fun τ : ℝ => r2 (τ, s0)) (F (1, 0)) (Tfun s0) := by
      simpa [Function.comp_def] using hcomp
    exact hcomp'.unique hcurve
  have hF01 : F (0, 1) = ηv := by
    have hslice : HasDerivAt (fun s : ℝ => ((Tfun s0, s) : ℝ × ℝ))
        ((0, 1) : ℝ × ℝ) s0 := by
      simpa using (hasDerivAt_const s0 (Tfun s0)).prodMk (hasDerivAt_id s0)
    have hcomp := hF.comp_hasDerivAt (x := s0) hslice
    have hcomp' : HasDerivAt (fun s : ℝ => r2 (Tfun s0, s)) (F (0, 1)) s0 := by
      simpa [Function.comp_def] using hcomp
    exact hcomp'.unique hs
  have hcurve2 : HasDerivAt (fun s : ℝ => ((Tfun s, s) : ℝ × ℝ)) (L, 1) s0 :=
    hT.prodMk (hasDerivAt_id s0)
  have hcomp := hF.comp_hasDerivAt_of_eq (x := s0) hcurve2 rfl
  have hcomp' : HasDerivAt (fun s : ℝ => r2 (Tfun s, s)) (F (L, 1)) s0 := by
    simpa [Function.comp_def] using hcomp
  have hzero : HasDerivAt (fun s : ℝ => r2 (Tfun s, s)) 0 s0 :=
    (hasDerivAt_const s0 Rval).congr_of_eventuallyEq hconst
  have hzero_eq : (0 : ℝ) = F (L, 1) := hzero.unique hcomp'
  have hlin : F (L, 1) = L * u + ηv := by
    have hdecomp : ((L, 1) : ℝ × ℝ) = L • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
      ext <;> norm_num
    calc
      F (L, 1) = F (L • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ)) := by rw [hdecomp]
      _ = L • F (1, 0) + F (0, 1) := by rw [map_add, map_smul]
      _ = L * u + ηv := by rw [hF10, hF01]; simp [smul_eq_mul]
  have hsum : L * u + ηv = 0 := by linarith
  have hL : L = -ηv / u := by
    rw [eq_div_iff (ne_of_gt hu)]
    linarith
  have hderiv : deriv Tfun s0 = L := rfl
  constructor
  · rw [hderiv, hL]
    unfold exitTimeDeriv
    rfl
  · rw [hderiv, hL]
    have hdiv : 0 < ηv / u := div_pos hη hu
    have hEq : -ηv / u = -(ηv / u) := by ring
    rw [hEq]
    exact neg_lt_zero.mpr hdiv

/-- 把出口条件代入：若固定 `s0` 的变分数据满足出口关系，则 `t'(s0)=-η(T)/u(T)<0`。 -/
theorem outletTime_deriv_neg_of_sensitivity
    {g : ℝ → ℝ} {s0 : ℝ} {r2 : ℝ × ℝ → ℝ} {J η B : ℝ → ℝ}
    (hS : SensitivityData s0 (outletTime g s0) g (fun τ => r2 (τ, s0)) J η B)
    (hout : DifferentiableAt ℝ (outletTime g) s0)
    (hdiff : DifferentiableAt ℝ r2 (outletTime g s0, s0))
    (hconst : (fun s => r2 (outletTime g s, s)) =ᶠ[𝓝 s0] fun _ => R)
    (hcurve : HasDerivAt (fun τ => r2 (τ, s0))
      (uSmall (J (outletTime g s0)) (Hfun g (outletTime g s0)))
      (outletTime g s0))
    (hs : HasDerivAt (fun s => r2 (outletTime g s0, s))
      (η (outletTime g s0)) s0) :
    deriv (outletTime g) s0 =
        exitTimeDeriv (η (outletTime g s0))
          (uSmall (J (outletTime g s0)) (Hfun g (outletTime g s0))) ∧
      deriv (outletTime g) s0 < 0 := by
  have hTmem : (outletTime g s0) ∈ Set.Icc 0 (outletTime g s0) :=
    ⟨hS.hT, le_rfl⟩
  have hη : 0 < η (outletTime g s0) := hS.eta_pos hTmem
  have hu : 0 < uSmall (J (outletTime g s0)) (Hfun g (outletTime g s0)) :=
    hS.u_pos hTmem
  exact deriv_exitTime_eq_neg_of_implicit hout hdiff hconst hcurve hs hη hu

/-- `exitTime` 版本的出口导数定理（与 `outletTime` 定义相同）。 -/
theorem exitTime_deriv_neg_of_sensitivity
    {g : ℝ → ℝ} {s0 : ℝ} {r2 : ℝ × ℝ → ℝ} {J η B : ℝ → ℝ}
    (hS : SensitivityData s0 (exitTime g s0) g (fun τ => r2 (τ, s0)) J η B)
    (hout : DifferentiableAt ℝ (exitTime g) s0)
    (hdiff : DifferentiableAt ℝ r2 (exitTime g s0, s0))
    (hconst : (fun s => r2 (exitTime g s, s)) =ᶠ[𝓝 s0] fun _ => R)
    (hcurve : HasDerivAt (fun τ => r2 (τ, s0))
      (uSmall (J (exitTime g s0)) (Hfun g (exitTime g s0)))
      (exitTime g s0))
    (hs : HasDerivAt (fun s => r2 (exitTime g s0, s))
      (η (exitTime g s0)) s0) :
    deriv (exitTime g) s0 =
        exitTimeDeriv (η (exitTime g s0))
          (uSmall (J (exitTime g s0)) (Hfun g (exitTime g s0))) ∧
    deriv (exitTime g) s0 < 0 := by
  exact outletTime_deriv_neg_of_sensitivity
    (g := g) (s0 := s0) (r2 := r2) (J := J) (η := η) (B := B)
    hS hout hdiff hconst hcurve hs

end TransonicReaction
