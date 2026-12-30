import TransonicVerification.Basic

/-!
# Rankine–Hugoniot 熵条件

本模块形式化式 (2.2.4) 后的密度比、压强比，以及
`d/dx log(K_+/K_-)` 的精确表达式与正性。
-/

noncomputable section

namespace TransonicReaction

open Real
open Filter
open scoped Topology

/-- 密度比 `ρ₊/ρ₋ = (γ+1)x/(2+(γ-1)x)`，在 `γ=7/5` 时化简为 `6x/(x+5)`。 -/
def rhoRatio (x : ℝ) : ℝ := 6 * x / (x + 5)

/-- 压强比 `p₊/p₋ = (2γx-γ+1)/(γ+1)`，在 `γ=7/5` 时化简为 `(7x-1)/6`。 -/
def pRatio (x : ℝ) : ℝ := (7 * x - 1) / 6

/-- `K_+/K_-`，其中 `K=p/ρ^γ`。 -/
def Kratio (x : ℝ) : ℝ := pRatio x / (rhoRatio x) ^ gamma

lemma rhoRatio_eq_paper (x : ℝ) (hx : x + 5 ≠ 0) :
    rhoRatio x = ((gamma + 1) * x) / (2 + (gamma - 1) * x) := by
  have h2 : 2 + (gamma - 1) * x = 2 * (x + 5) / 5 := by
    unfold gamma
    ring
  rw [h2]
  unfold rhoRatio gamma
  field_simp [hx]
  ring

lemma pRatio_eq_paper (x : ℝ) :
    pRatio x = (2 * gamma * x - gamma + 1) / (gamma + 1) := by
  unfold pRatio gamma
  norm_num
  ring

lemma pRatio_pos {x : ℝ} (hx : 1 < x) : 0 < pRatio x := by
  unfold pRatio
  nlinarith

lemma rhoRatio_pos {x : ℝ} (hx : 1 < x) : 0 < rhoRatio x := by
  unfold rhoRatio
  have hx0 : 0 < x := by linarith
  positivity

lemma Kratio_pos {x : ℝ} (hx : 1 < x) : 0 < Kratio x := by
  unfold Kratio
  exact div_pos (pRatio_pos hx) (Real.rpow_pos_of_pos (rhoRatio_pos hx) gamma)

lemma pRatio_hasDerivAt (x : ℝ) : HasDerivAt pRatio (7 / 6) x := by
  unfold pRatio
  have h1 : HasDerivAt (fun z : ℝ => 7 * z) 7 x := by
    simpa using (hasDerivAt_id x).const_mul (7 : ℝ)
  have h2 : HasDerivAt (fun z : ℝ => 7 * z - 1) 7 x := by
    simpa using h1.sub_const 1
  simpa using h2.div_const 6

lemma rhoRatio_hasDerivAt (x : ℝ) (hx : x + 5 ≠ 0) :
    HasDerivAt rhoRatio (30 / (x + 5) ^ 2) x := by
  unfold rhoRatio
  have hnum : HasDerivAt (fun z : ℝ => 6 * z) 6 x := by
    simpa using (hasDerivAt_id x).const_mul (6 : ℝ)
  have hden : HasDerivAt (fun z : ℝ => z + 5) 1 x := by
    simpa using (hasDerivAt_id x).add_const 5
  have hq := hnum.div hden hx
  convert hq using 1
  field_simp [hx]
  ring

/-- 式 (2.2.4) 之后的熵条件核心导数（按 `γ=7/5` 化简后的形式）：
`d/dx log(K_+/K_-) = 7(x-1)² / ((7x-1)x(x+5))`。 -/
lemma entropy_log_deriv (x : ℝ) (hx : 1 < x) :
    HasDerivAt (fun z : ℝ => Real.log (Kratio z))
      (7 * (x - 1) ^ 2 / ((7 * x - 1) * x * (x + 5))) x := by
  have hx0 : 0 < x := by linarith
  have hxp5 : x + 5 ≠ 0 := by linarith
  have hp : HasDerivAt pRatio (7 / 6) x := pRatio_hasDerivAt x
  have hr : HasDerivAt rhoRatio (30 / (x + 5) ^ 2) x := rhoRatio_hasDerivAt x hxp5
  have hp0 : pRatio x ≠ 0 := (pRatio_pos hx).ne'
  have hr0 : rhoRatio x ≠ 0 := (rhoRatio_pos hx).ne'
  have hlogp := hp.log hp0
  have hlogr := hr.log hr0
  have hd := hlogp.sub (hlogr.const_mul gamma)
  have heq : (fun z : ℝ => Real.log (Kratio z)) =ᶠ[𝓝 x]
      (fun z : ℝ => Real.log (pRatio z) - gamma * Real.log (rhoRatio z)) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    unfold Kratio
    rw [Real.log_div (pRatio_pos hz).ne'
      (Real.rpow_pos_of_pos (rhoRatio_pos hz) gamma).ne',
      Real.log_rpow (rhoRatio_pos hz)]
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold pRatio rhoRatio gamma
  have h7 : -1 + x * 7 ≠ 0 := by nlinarith
  field_simp [hx0.ne', hxp5, h7]
  ring_nf
  field_simp [h7]
  ring

/-- 同一导数的论文原表达式（经 `pRatio_eq_paper`、`rhoRatio_eq_paper` 化简前的形式）。 -/
lemma entropy_log_deriv_paper (x : ℝ) (hx : 1 < x) :
    HasDerivAt (fun z : ℝ => Real.log (Kratio z))
      (2 * gamma * (gamma - 1) * (x - 1) ^ 2 /
        ((2 * gamma * x - gamma + 1) * x * (2 + (gamma - 1) * x))) x := by
  have hx0 : 0 < x := by linarith
  have hxp5 : x + 5 ≠ 0 := by linarith
  convert entropy_log_deriv x hx using 1
  have h7 : -1 + x * 7 ≠ 0 := by nlinarith
  have hnum : 2 * gamma * (gamma - 1) = (28 / 25 : ℝ) := by
    unfold gamma
    ring
  have hden1 : 2 * gamma * x - gamma + 1 = (2 / 5 : ℝ) * (7 * x - 1) := by
    unfold gamma
    ring
  have hden2 : 2 + (gamma - 1) * x = (2 / 5 : ℝ) * (x + 5) := by
    unfold gamma
    ring
  rw [hnum, hden1, hden2]
  field_simp [h7]
  ring

/-- 对 `x>1`，论文熵条件中的对数导数严格为正。 -/
lemma entropy_log_deriv_pos (x : ℝ) (hx : 1 < x) :
    0 < 7 * (x - 1) ^ 2 / ((7 * x - 1) * x * (x + 5)) := by
  have hx0 : 0 < x := by linarith
  have hnum : 0 < 7 * x - 1 := by linarith
  have hden : 0 < x + 5 := by linarith
  have hsquare : 0 < (x - 1) ^ 2 := by positivity
  positivity

end TransonicReaction
