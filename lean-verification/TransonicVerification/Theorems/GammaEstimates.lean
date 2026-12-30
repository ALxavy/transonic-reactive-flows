import TransonicVerification.Model.ShortTimeBounds
import TransonicVerification.Model.SecondVariationInstance
import TransonicVerification.Model.ExitCurve

/-!
# 实际出口阈值 `Γ` 的标量估计

本模块把 `exitGamma` 在出口时刻的表达式与 `SensitivityData` 的短时/全局估计接起来。
覆盖出口参数 `s0 ∈ (1,R)` 的全部结果；端点 `s0=R` 与 `s0=1` 另由连续延拓处理。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

/-- 在任意内点 `s0 ∈ (1,R)` 上，`exitGamma` 等于出口时刻 `SensitivityData` 的标量表达式。 -/
theorem exitGamma_eq_sensitivity_expression {g : ℝ → ℝ} (hg : HeatBudget g) {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    exitGamma g s0 =
      (Hfun g (exitTime g s0) +
          uSmall (exitJ g s0 (exitTime g s0)) (Hfun g (exitTime g s0)) ^ 2 / 2) *
        (varF (exitR g s0 (exitTime g s0)) (exitJ g s0 (exitTime g s0))
            (Hfun g (exitTime g s0)) -
          exitParamB g s0 (exitTime g s0) / exitParamEta g s0 (exitTime g s0)) := by
  have hsIcc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hR : exitR g s0 (exitTime g s0) = R := by
    unfold exitR
    exact (exitTime_exitState_spec hsIcc hg).r_exit
  have heta := exitParamEta_at_exit (g := g) s0
  have hB := exitParamB_at_exit (g := g) s0
  unfold exitGamma exitF exitBeta
  rw [hR, heta, hB]
  simp only [outletH, outletJ, outletU, outletW, outletTime, exitF, varF,
    exitJ, exitR]
  rfl

/-- 内点处带统一余量的全局下界 `Γ>15/2+1/1000`。 -/
theorem exitGamma_gt_fifteen_halves_margin {g : ℝ → ℝ} (hg : HeatBudget g) {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    (15 / 2 + 1 / 1000 : ℝ) < exitGamma g s0 := by
  let T : ℝ := exitTime g s0
  have hTpos : 0 < T := exitTime_pos_of_mem_Ioo hs0 hg
  have hS := sensitivityData_at_exit (g := g) (s0 := s0) hs0 hg
  have hmem : T ∈ Icc 0 T := ⟨le_of_lt hTpos, le_rfl⟩
  have hH := (Hfun_bounds hg hTpos.le).1
  have hF := hS.varF_gt (τ := T) hmem
  have hβ := hS.beta_upper (τ := T) hmem
  have hsIcc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hR : exitR g s0 T = R := by
    dsimp [T]
    unfold exitR
    exact (exitTime_exitState_spec hsIcc hg).r_exit
  have heta := exitParamEta_at_exit (g := g) s0
  have hB := exitParamB_at_exit (g := g) s0
  have hvar : (2 * (1489 / 1000 : ℝ)) / R <
      varF (exitR g s0 T) (exitJ g s0 T) (Hfun g T) := by
    simpa [T] using hF
  have hbeta : exitParamB g s0 T / exitParamEta g s0 T ≤ (5 / 7 : ℝ) := by
    simpa [T] using hβ
  have hvarR : (2 * (1489 / 1000 : ℝ)) / R <
      varF R (exitJ g s0 T) (Hfun g T) := by
    simpa [hR] using hvar
  have hbeta' : exitParamB g s0 T / exitParamEta g s0 T = exitBeta g s0 := by
    unfold exitBeta
    dsimp [T]
    rw [heta, hB]
  let C : ℝ := (2 * (1489 / 1000 : ℝ)) / R - 5 / 7
  have hCpos : 0 < C := by
    unfold C
    norm_num [R]
  have hΛ : C < varF R (exitJ g s0 T) (Hfun g T) -
      exitParamB g s0 T / exitParamEta g s0 T := by
    dsimp [C]
    norm_num [R] at hvarR ⊢
    linarith
  have hΛpos : 0 < varF R (exitJ g s0 T) (Hfun g T) -
      exitParamB g s0 T / exitParamEta g s0 T := lt_of_lt_of_le hCpos (le_of_lt hΛ)
  let Ψ : ℝ := Hfun g T + uSmall (exitJ g s0 T) (Hfun g T) ^ 2 / 2
  have hΨge : (9 / 2 : ℝ) ≤ Ψ := by
    have hsq : 0 ≤ uSmall (exitJ g s0 T) (Hfun g T) ^ 2 := sq_nonneg _
    dsimp [Ψ]
    linarith
  have hΨpos : 0 < Ψ := lt_of_lt_of_le (by norm_num) hΨge
  have hprod : (9 / 2 : ℝ) * C < Ψ *
      (varF R (exitJ g s0 T) (Hfun g T) -
        exitParamB g s0 T / exitParamEta g s0 T) := by
    calc
      (9 / 2 : ℝ) * C ≤ Ψ * C :=
        mul_le_mul_of_nonneg_right hΨge hCpos.le
      _ < Ψ * (varF R (exitJ g s0 T) (Hfun g T) -
          exitParamB g s0 T / exitParamEta g s0 T) :=
        mul_lt_mul_of_pos_left hΛ hΨpos
  have hnum : (15 / 2 + 1 / 1000 : ℝ) < (9 / 2 : ℝ) * C := by
    unfold C
    norm_num [R]
  have hΓ := exitGamma_eq_sensitivity_expression (g := g) hg hs0
  rw [hΓ]
  have hβrewrite : Ψ * (varF (exitR g s0 T) (exitJ g s0 T) (Hfun g T) -
      exitParamB g s0 T / exitParamEta g s0 T) =
      Ψ * (varF R (exitJ g s0 T) (Hfun g T) -
        exitParamB g s0 T / exitParamEta g s0 T) := by
    rw [hR]
  rw [hβrewrite]
  dsimp [Ψ] at hprod
  norm_num [R] at hnum hprod ⊢
  exact lt_trans hnum hprod

/-- 内点处 `exitGamma` 的全局下界 `Γ>15/2`。 -/
theorem exitGamma_gt_fifteen_halves {g : ℝ → ℝ} (hg : HeatBudget g) {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    (15 / 2 : ℝ) < exitGamma g s0 :=
  lt_trans (by norm_num) (exitGamma_gt_fifteen_halves_margin hg hs0)


/-- 内点短时带统一余量的界：`101/10<Γ<152/10`。 -/
theorem exitGamma_short_bounds_strong {g : ℝ → ℝ} (hg : HeatBudget g) {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hTle : exitTime g s0 ≤ 1 / 50) :
    (101 / 10 : ℝ) < exitGamma g s0 ∧ exitGamma g s0 < (152 / 10 : ℝ) := by
  let T : ℝ := exitTime g s0
  have hTpos : 0 < T := exitTime_pos_of_mem_Ioo hs0 hg
  have hS := sensitivityData_at_exit (g := g) (s0 := s0) hs0 hg
  have hsIcc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hR : exitR g s0 T = R := by
    dsimp [T]
    unfold exitR
    exact (exitTime_exitState_spec hsIcc hg).r_exit
  have hJlo : (248 / 100 : ℝ) < exitJ g s0 T := by
    simpa [exitJ, T] using hS.J_T_gt_248_of_short (T := T) hTle hR
  have hJhi : exitJ g s0 T < 260 / 100 := by
    simpa [exitJ, T] using hS.J_T_lt_260_of_short (T := T) hTle hR
  have hH := Hfun_bounds hg hTpos.le
  have hbox := short_box_bounds hJlo hJhi hH.1 hH.2
  obtain ⟨hdlo, hdhi, hulo, huhi, hWlo, hWhi⟩ := hbox
  have hΛbounds : (9 / 4 : ℝ) < varF (exitR g s0 T) (exitJ g s0 T) (Hfun g T) -
        exitParamB g s0 T / exitParamEta g s0 T ∧
      varF (exitR g s0 T) (exitJ g s0 T) (Hfun g T) -
        exitParamB g s0 T / exitParamEta g s0 T < 143 / 50 := by
    simpa [exitR, exitJ, T] using hS.Lambda_short_bounds (T := T) hTle hR
  let Ψ : ℝ := Hfun g T + uSmall (exitJ g s0 T) (Hfun g T) ^ 2 / 2
  let Λ : ℝ := varF (exitR g s0 T) (exitJ g s0 T) (Hfun g T) -
    exitParamB g s0 T / exitParamEta g s0 T
  have hΛlo : (9 / 4 : ℝ) < Λ := by simpa [Λ] using hΛbounds.1
  have hΛhi : Λ < 143 / 50 := by simpa [Λ] using hΛbounds.2
  have hΨlo : (9 / 2 : ℝ) ≤ Ψ := by
    have hsq : 0 ≤ uSmall (exitJ g s0 T) (Hfun g T) ^ 2 := sq_nonneg _
    dsimp [Ψ]
    linarith [hH.1, hsq]
  have hΨhi : Ψ < 26 / 5 := by
    have hsq : uSmall (exitJ g s0 T) (Hfun g T) ^ 2 < (77 / 100 : ℝ) ^ 2 := by
      nlinarith [hulo, huhi]
    dsimp [Ψ]
    nlinarith [hH.2, hsq]
  have hΨpos : 0 < Ψ := lt_of_lt_of_le (by norm_num) hΨlo
  have hprodLo : (101 / 10 : ℝ) < Ψ * Λ := by
    have h1 : (9 / 2 : ℝ) * (9 / 4) ≤ Ψ * (9 / 4) :=
      mul_le_mul_of_nonneg_right hΨlo (by norm_num)
    have h2 : Ψ * (9 / 4) < Ψ * Λ := mul_lt_mul_of_pos_left hΛlo hΨpos
    have hrat : (101 / 10 : ℝ) < (9 / 2 : ℝ) * (9 / 4) := by norm_num
    linarith
  have hprodHi : Ψ * Λ < (152 / 10 : ℝ) := by
    have h1 : Ψ * Λ < Ψ * (143 / 50) := mul_lt_mul_of_pos_left hΛhi hΨpos
    have h2 : Ψ * (143 / 50) < (26 / 5 : ℝ) * (143 / 50) :=
      mul_lt_mul_of_pos_right hΨhi (by norm_num)
    have hrat : (26 / 5 : ℝ) * (143 / 50) < 152 / 10 := by norm_num
    linarith
  have hΓ := exitGamma_eq_sensitivity_expression (g := g) hg hs0
  rw [hΓ]
  dsimp [Ψ, Λ] at hprodLo hprodHi ⊢
  exact ⟨hprodLo, hprodHi⟩

/-- 内点处短时 `10<Γ<153/10`。 -/
theorem exitGamma_short_bounds {g : ℝ → ℝ} (hg : HeatBudget g) {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hTle : exitTime g s0 ≤ 1 / 50) :
    (10 : ℝ) < exitGamma g s0 ∧ exitGamma g s0 < 153 / 10 := by
  have h := exitGamma_short_bounds_strong hg hs0 hTle
  constructor <;> linarith

end TransonicReaction
