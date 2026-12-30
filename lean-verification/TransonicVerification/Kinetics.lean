import TransonicVerification.Construct

/-!
# 两条链的组分闭式、ODE 满足性与总放热率

本模块验证式 (3.1.2) 的动力学内核：
`Y_A=w e^{-t/t_i}`、`Y_B=w(t/t_i)e^{-t/t_i}` 满足一阶链式反应方程，
以及代入两步放热后得到 `g_i(t)=(δ+80t/t_i)e^{-t/t_i}`。
这里验证的是显式解及其导数，不声称已形式化唯一性/整体长时间存在定理。
-/

noncomputable section

namespace TransonicReaction

open Real

/-- 一级链的速率常数 `k=1/t₀`。 -/
def kRate (t0 : ℝ) : ℝ := 1 / t0

/-- `Y_A = w e^{-k t}`。 -/
def YA (w t0 t : ℝ) : ℝ := w * Real.exp (-(kRate t0) * t)

/-- `Y_B = w (k t) e^{-k t}`。 -/
def YB (w t0 t : ℝ) : ℝ := w * (kRate t0 * t) * Real.exp (-(kRate t0) * t)

lemma YA_eq_paper (w t0 t : ℝ) (ht0 : t0 ≠ 0) :
    YA w t0 t = w * Real.exp (-t / t0) := by
  unfold YA kRate
  congr 2
  field_simp [ht0]

lemma YB_eq_paper (w t0 t : ℝ) (ht0 : t0 ≠ 0) :
    YB w t0 t = w * (t / t0) * Real.exp (-t / t0) := by
  unfold YB kRate
  congr 2
  · field_simp [ht0]
  · field_simp [ht0]

/-- `Y_A' = -k Y_A`。 -/
lemma YA_hasDerivAt (w t0 t : ℝ) :
    HasDerivAt (fun s : ℝ => YA w t0 s) (-(kRate t0) * YA w t0 t) t := by
  unfold YA
  have hlin0 := (hasDerivAt_id t).const_mul (-(kRate t0))
  have hlin1 : HasDerivAt (fun s : ℝ => -(kRate t0) * s)
      (-(kRate t0) * 1) t :=
    hlin0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro s; rfl))
  have hlin : HasDerivAt (fun s : ℝ => -(kRate t0) * s) (-(kRate t0)) t :=
    hlin1.congr_deriv (by ring)
  have hexp0 := (Real.hasDerivAt_exp (-(kRate t0) * t)).comp t hlin
  have hexp1 : HasDerivAt (fun s : ℝ => Real.exp (-(kRate t0) * s))
      (Real.exp (-(kRate t0) * t) * (-(kRate t0))) t :=
    hexp0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro s; rfl))
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(kRate t0) * s))
      (-(kRate t0) * Real.exp (-(kRate t0) * t)) t :=
    hexp1.congr_deriv (by ring)
  have hA0 := hexp.const_mul w
  have hA1 : HasDerivAt (fun s : ℝ => w * Real.exp (-(kRate t0) * s))
      (w * (-(kRate t0) * Real.exp (-(kRate t0) * t))) t :=
    hA0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro s; rfl))
  exact hA1.congr_deriv (by ring)

/-- `Y_B' = k Y_A - k Y_B`。 -/
lemma YB_hasDerivAt (w t0 t : ℝ) :
    HasDerivAt (fun s : ℝ => YB w t0 s)
      (kRate t0 * YA w t0 t - kRate t0 * YB w t0 t) t := by
  have hlin0 := (hasDerivAt_id t).const_mul (kRate t0)
  have hlin1 : HasDerivAt (fun s : ℝ => kRate t0 * s) (kRate t0 * 1) t :=
    hlin0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro s; rfl))
  have hlin : HasDerivAt (fun s : ℝ => kRate t0 * s) (kRate t0) t :=
    hlin1.congr_deriv (by ring)
  have hA0 := (YA_hasDerivAt w t0 t)
  have hlinExp0 := hlin.mul hA0
  have hlinExp : HasDerivAt
      (fun s : ℝ => (kRate t0 * s) * YA w t0 s)
      (kRate t0 * YA w t0 t + (kRate t0 * t) * (-(kRate t0) * YA w t0 t)) t :=
    hlinExp0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro s; rfl))
  have hfun : (fun s : ℝ => YB w t0 s) =
      (fun s : ℝ => (kRate t0 * s) * YA w t0 s) := by
    funext s
    unfold YA YB
    ring
  have hB1 : HasDerivAt (fun s : ℝ => YB w t0 s)
      (kRate t0 * YA w t0 t + (kRate t0 * t) * (-(kRate t0) * YA w t0 t)) t :=
    hlinExp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (by intro s; exact congrFun hfun s))
  refine hB1.congr_deriv ?_
  unfold YA YB
  ring

lemma twoStepTime_pos {n i : ℕ} (hn : 0 < n) (_hi : i < n) :
    0 < twoStepTime n i := by
  unfold twoStepTime
  have hδ : 0 < delta n := delta_pos hn
  have hD : 0 < timeDenom n := timeDenom_pos hn
  have h80 : 0 < 80 + delta n := by linarith
  positivity

/-- 式 (3.1.2)：把一条链的显式组分代入两步放热率，
得到 `g_i(t)=(δ+80t/t_i)e^{-t/t_i}`。 -/
lemma heatRate_chain {n i : ℕ} (hn : 0 < n) (hi : i < n) (t : ℝ) :
    let ti := twoStepTime n i
    let T := ∑ j ∈ Finset.range n, twoStepTime n j
    (eA - eB n) * kRate ti * YA (ti / T) ti t +
        eB n * kRate ti * YB (ti / T) ti t =
      (delta n + 80 * t / ti) * Real.exp (-t / ti) := by
  dsimp only
  have hδ : 0 < delta n := delta_pos hn
  have h80pos : 0 < 80 + delta n := by linarith
  have hti : twoStepTime n i ≠ 0 := (twoStepTime_pos hn hi).ne'
  unfold eA eB YA YB kRate
  rw [show (∑ j ∈ Finset.range n, twoStepTime n j) =
      (2 / 5) / (80 + delta n) from sum_twoStepTime hn]
  have h80 : 80 + delta n ≠ 0 := h80pos.ne'
  have h2 : (2 / 5 : ℝ) ≠ 0 := by norm_num
  field_simp [hδ.ne', h80, hti, h2]
  ring

end TransonicReaction
