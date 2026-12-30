import TransonicVerification.Model.SecondVariationIdentification
import TransonicVerification.Model.LocalExtendedFlow

set_option maxHeartbeats 8000000

/-!
# 出口 `β_e` 的导数与真实二阶变分

本模块把 `SecondVariationIdentification` 的二阶变分识别与
`LocalExtendedFlow` 的跨出口四维局部流拼接起来，证明
`exitBetaDerivative_of_realFlow`：
`∂ₛ β_e = η_e (E_e - 𝓛_e)`，其中 `E_e = secondVariationE g s0 (exitTime g s0)`。
由此通过 `exitGammaData_of_exitBetaDerivative` 得到真实 `ExitGammaData`
（推论 `actual_exitGammaData`）。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter Function MeasureTheory
open scoped Topology NNReal

/-- 出口之前，真实四维状态与出口数据 `(exitR,exitJ,exitParamEta,exitParamB)` 一致。 -/
private lemma realState_eq_exitData_of_lt_exit {g : ℝ → ℝ} {s t : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 ≤ t) (ht : t < exitTime g s) :
    realState g s t =
      (exitR g s t, exitJ g s t, exitParamEta g s t, exitParamB g s t) := by
  have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  unfold realState exitR exitJ
  rw [globalState_eq_exitState hsIcc hg t ⟨ht0, le_of_lt ht⟩,
    exitParamEta_eq_of_ne (ne_of_lt ht), exitParamB_eq_of_ne (ne_of_lt ht)]

private noncomputable def exitDataShift (g : ℝ → ℝ) (s0 t0 : ℝ) : ℝ → Vec4 :=
  fun τ =>
    (exitR g s0 (t0 + τ), exitJ g s0 (t0 + τ), exitParamEta g s0 (t0 + τ),
      exitParamB g s0 (t0 + τ))

private lemma hasDerivAt_comp_add {F : ℝ → Vec4} {D : Vec4} {c x : ℝ}
    (h : HasDerivAt F D (c + x)) :
    HasDerivAt (fun y : ℝ => F (c + y)) D x := by
  have hshift : HasDerivAt (fun y : ℝ => c + y) (1 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_add c
  have hcomp := (h.hasFDerivAt).comp_hasDerivAt x hshift
  simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using hcomp

/-- 出口之前，出口数据的三维状态落在 `flowDomain3`。 -/
private lemma exitData_mem_flowDomain3 {g : ℝ → ℝ} {s t : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 ≤ t) (ht : t < exitTime g s) :
    (exitR g s t, exitJ g s t, Hfun g t) ∈ flowDomain3 := by
  have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hbox := globalState_three_mem_flowBox3K (g := g) (s := s) hsIcc hg
    (t := t) ⟨ht0, le_of_lt ht⟩
  have hEq := globalState_eq_exitState hsIcc hg t ⟨ht0, le_of_lt ht⟩
  have hbox' : (exitR g s t, exitJ g s t, Hfun g t) ∈ flowBox3K := by
    simpa [exitR, exitJ, hEq] using hbox
  exact flowBox3K_subset_flowDomain3 hbox'

/-- 移位后的出口数据轨道上，`variationRatio` 满足二阶变分线性方程。 -/
private lemma variationRatio_exitDataShift_hasDerivAt {g : ℝ → ℝ} {s0 t0 τ0 τ : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 < t0)
    (hτle : τ0 ≤ exitTime g s0 - t0) (hτ : τ ∈ Ioo 0 τ0)
    {V : ℝ → Vec4}
    (hVode : HasDerivAt V
      (fderiv ℝ (extendedVec g (t0 + τ)) (exitDataShift g s0 t0 τ) (V τ)) τ)
    (hza : (V τ).1 = (exitDataShift g s0 t0 τ).2.2.1)
    (hzb : (V τ).2.1 = (exitDataShift g s0 t0 τ).2.2.2) :
    HasDerivAt (fun τ => variationRatio (exitDataShift g s0 t0) V τ)
      (secondVariationCoeffA g s0 (t0 + τ) *
          variationRatio (exitDataShift g s0 t0) V τ +
        secondVariationCoeffC g s0 (t0 + τ)) τ := by
  have hlt : t0 + τ < exitTime g s0 := by linarith [hτ.2, hτle]
  have hpos : 0 < t0 + τ := by linarith [hτ.1, ht0]
  have hXode : HasDerivAt (exitDataShift g s0 t0)
      (extendedVec g (t0 + τ) (exitDataShift g s0 t0 τ)) τ := by
    have hbase := hasDerivAt_exitData_orbit (g := g) (s0 := s0)
      (T := exitTime g s0) hs0 hg le_rfl (t0 + τ)
      ⟨hpos, hlt⟩
    have hcompD := hasDerivAt_comp_add hbase
    change HasDerivAt (exitDataShift g s0 t0)
      (extendedVec g (t0 + τ) (exitDataShift g s0 t0 τ)) τ
    exact hcompD
  have hdom : ((exitDataShift g s0 t0 τ).1, (exitDataShift g s0 t0 τ).2.1,
      Hfun g (t0 + τ)) ∈ flowDomain3 := by
    simpa [exitDataShift] using
      exitData_mem_flowDomain3 (g := g) (s := s0) (t := t0 + τ)
        hs0 hg (le_of_lt hpos) hlt
  have hη : (exitDataShift g s0 t0 τ).2.2.1 ≠ 0 := by
    have hS := sensitivityData_at_exit (g := g) (s0 := s0) hs0 hg
    have hposE := hS.eta_pos (τ := t0 + τ)
      ⟨le_of_lt hpos, le_of_lt hlt⟩
    simpa [exitDataShift] using hposE.ne'
  let T : ℝ := t0 + τ
  let Xs : ℝ → Vec4 := fun t => exitDataShift g s0 t0 (t - t0)
  let Zs : ℝ → Vec4 := fun t => V (t - t0)
  have hX : HasDerivAt Xs (extendedVec g T (Xs T)) T := by
    have hshift : HasDerivAt (fun t : ℝ => t - t0) (1 : ℝ) T := by
      simpa using (hasDerivAt_id T).sub_const t0
    have hF1 := hXode.hasFDerivAt
    have hF2 := hshift.hasFDerivAt
    have hF1' : HasFDerivAt (exitDataShift g s0 t0)
        (ContinuousLinearMap.toSpanSingleton ℝ
          (extendedVec g (t0 + τ) (exitDataShift g s0 t0 τ))) (T - t0) := by
      have hpoint : T - t0 = τ := by dsimp [T]; ring
      simpa only [hpoint] using hF1
    have hc := hF1'.comp T hF2
    have hd := hc.hasDerivAt
    simpa [Xs, T, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using hd
  have hZ : HasDerivAt Zs (fderiv ℝ (extendedVec g T) (Xs T) (Zs T)) T := by
    have hshift : HasDerivAt (fun t : ℝ => t - t0) (1 : ℝ) T := by
      simpa using (hasDerivAt_id T).sub_const t0
    have hF1 := hVode.hasFDerivAt
    have hF2 := hshift.hasFDerivAt
    have hF1' : HasFDerivAt V
        (ContinuousLinearMap.toSpanSingleton ℝ
          ((fderiv ℝ (extendedVec g (t0 + τ)) (exitDataShift g s0 t0 τ)) (V τ)))
        (T - t0) := by
      have hpoint : T - t0 = τ := by dsimp [T]; ring
      simpa only [hpoint] using hF1
    have hc := hF1'.comp T hF2
    have hd := hc.hasDerivAt
    simpa [Zs, Xs, T, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using hd
  have hzT : ((Xs T).1, (Xs T).2.1, Hfun g T) ∈ flowDomain3 := by
    simpa [Xs, T] using hdom
  have hηT : (Xs T).2.2.1 ≠ 0 := by simpa [Xs, T] using hη
  have hzaT : (Zs T).1 = (Xs T).2.2.1 := by simpa [Zs, Xs, T] using hza
  have hzbT : (Zs T).2.1 = (Xs T).2.2.2 := by simpa [Zs, Xs, T] using hzb
  have hratioT := @hasDerivAt_variationRatio g Xs Zs T hX hZ hzT hηT hzaT hzbT
  have hτshift : HasDerivAt (fun τ : ℝ => t0 + τ) (1 : ℝ) τ := by
    simpa using (hasDerivAt_id τ).const_add t0
  have hF1 := hratioT.hasFDerivAt
  have hF2 := hτshift.hasFDerivAt
  have hc := hF1.comp τ hF2
  have hd := hc.hasDerivAt
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
  have hfun : (fun x : ℝ => variationRatio Xs Zs (t0 + x)) =
      (fun x : ℝ => variationRatio (exitDataShift g s0 t0) V x) := by
    funext x
    have hx : Xs (t0 + x) = exitDataShift g s0 t0 x := by
      dsimp [Xs]
      congr 1
      ring
    have hz : Zs (t0 + x) = V x := by
      dsimp [Zs]
      congr 1
      ring
    simp [variationRatio, hx, hz]
  rw [hfun] at hd
  have hXsτ : Xs (t0 + τ) = exitDataShift g s0 t0 τ := by
    dsimp [Xs]
    congr 1
    ring
  have hZsτ : Zs (t0 + τ) = V τ := by
    dsimp [Zs]
    congr 1
    ring
  have hratioτ : variationRatio Xs Zs (t0 + τ) =
      variationRatio (exitDataShift g s0 t0) V τ := by
    simp [variationRatio, hXsτ, hZsτ]
  have hraw : HasDerivAt (fun τ => variationRatio (exitDataShift g s0 t0) V τ)
      (secondVariationDot (exitDataShift g s0 t0 τ).1
        (exitDataShift g s0 t0 τ).2.1 (Hfun g (t0 + τ))
        ((exitDataShift g s0 t0 τ).2.2.2 / (exitDataShift g s0 t0 τ).2.2.1)
        (variationRatio (exitDataShift g s0 t0) V τ)) τ := by
    simpa [T, hXsτ, hZsτ, hratioτ] using hd
  have hEq : secondVariationDot (exitDataShift g s0 t0 τ).1
      (exitDataShift g s0 t0 τ).2.1 (Hfun g (t0 + τ))
      ((exitDataShift g s0 t0 τ).2.2.2 / (exitDataShift g s0 t0 τ).2.2.1)
      (variationRatio (exitDataShift g s0 t0) V τ) =
    secondVariationCoeffA g s0 (t0 + τ) *
        variationRatio (exitDataShift g s0 t0) V τ +
      secondVariationCoeffC g s0 (t0 + τ) := by
    exact secondVariationDot_eq_coeff (g := g) (s0 := s0) (τ := t0 + τ)
      (E := variationRatio (exitDataShift g s0 t0) V τ)
  exact hraw.congr_deriv hEq


/-- 出口数据在 `0` 处的值。 -/
private lemma exitData_zero {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    (exitR g s0 0, exitJ g s0 0, exitParamEta g s0 0, exitParamB g s0 0) =
      (s0, jUp s0, (1 : ℝ), deriv jUp s0) := by
  have hsIcc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hTpos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  have h0 : exitState g s0 0 = (s0, jUp s0) := by
    have hEq := globalState_eq_exitState hsIcc hg 0 ⟨le_rfl, le_of_lt hTpos⟩
    rw [← hEq]
    exact globalState_zero hsIcc hg
  simp [exitR, exitJ, h0, exitParamEta_zero hs0 hg, exitParamB_zero hs0 hg]

/-- 若 `Z` 是 `s ↦ realState g s t` 在 `s0` 处的导数，则其前两个分量
恰好是 `exitParamEta`、`exitParamB`。 -/
private lemma realState_deriv_components {g : ℝ → ℝ} {s0 t : ℝ} {Z : Vec4}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 < t) (ht : t < exitTime g s0)
    (hZ : HasDerivAt (fun s => realState g s t) Z s0) :
    Z.1 = exitParamEta g s0 t ∧ Z.2.1 = exitParamB g s0 t := by
  constructor
  · have hZfst : HasDerivAt (fun s => (realState g s t).1) Z.1 s0 := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        using hZ.hasFDerivAt.fst.hasDerivAt
    have hG := globalState_hasDerivAt_fst hs0 hg (le_of_lt ht0) ht
    have hEq := hZfst.unique hG
    rw [hEq, exitParamEta_eq_of_ne (ne_of_lt ht)]
  · have hZsnd : HasDerivAt (fun s => (realState g s t).2.1) Z.2.1 s0 := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        using hZ.hasFDerivAt.snd.fst.hasDerivAt
    have hG := globalState_hasDerivAt_snd hs0 hg (le_of_lt ht0) ht
    have hEq := hZsnd.unique hG
    rw [hEq, exitParamB_eq_of_ne (ne_of_lt ht)]

private lemma abs_third_sub_le_norm4 (z w : Vec4) :
    |z.2.2.1 - w.2.2.1| ≤ ‖z - w‖ := by
  have h1 : ‖(z - w).2.2‖ ≤ ‖z - w‖ :=
    le_trans (norm_snd_le ((z - w).2)) (norm_snd_le (z - w))
  have h3 : |z.2.2.1 - w.2.2.1| ≤ ‖(z - w).2.2‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le ((z - w).2.2)
  exact le_trans h3 h1

private lemma abs_fourth_sub_le_norm4 (z w : Vec4) :
    |z.2.2.2 - w.2.2.2| ≤ ‖z - w‖ := by
  have h1 : ‖(z - w).2.2‖ ≤ ‖z - w‖ :=
    le_trans (norm_snd_le ((z - w).2)) (norm_snd_le (z - w))
  have h3 : |z.2.2.2 - w.2.2.2| ≤ ‖(z - w).2.2‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le ((z - w).2.2)
  exact le_trans h3 h1

private lemma extendedVec_third_eq_varEtaDot (g : ℝ → ℝ) (t : ℝ) (z : Vec4) :
    (extendedVec g t z).2.2.1 = varEtaDot z.2.1 (Hfun g t) z.2.2.2 := by
  simp [extendedVec, flowJac, flowJacFst, varEtaDot]

private lemma extendedVec_fourth_eq_varBDot {g : ℝ → ℝ} {t : ℝ} {z : Vec4}
    (hz : (z.1, z.2.1, Hfun g t) ∈ flowDomain3) :
    (extendedVec g t z).2.2.2 =
      varBDot z.1 z.2.1 (Hfun g t) z.2.2.1 z.2.2.2 := by
  have hrpos : 0 < z.1 := by linarith [hz.1.1]
  have hrad : 0 < z.2.1 ^ 2 - 4 * A * b * Hfun g t :=
    radicand_pos_big (mem_Jbig_of_mem_flowDomain3 hz) (mem_Hbig_of_mem_flowDomain3 hz)
  rw [extendedVec, flowJac_apply_formula hrpos hrad]
  simp [varBDot, varA1, varF, varW]
  ring

private lemma varBDot_mul_sub_varEtaDot {r J H η B : ℝ}
    (hr : r ≠ 0) (hη : η ≠ 0) :
    varBDot r J H η B * η - B * varEtaDot J H B =
      uSmall J H * varL r J H (B / η) * η ^ 2 := by
  unfold varBDot varEtaDot varL varA1 varF varW
  field_simp [hr, hη]
  ring

private lemma exitBetaDerivative_algebra {η B u L d3 d4 Vη VB E : ℝ}
    (hη : η ≠ 0) (hu : u ≠ 0)
    (hLid : d4 * η - B * d3 = u * L * η ^ 2)
    (hE : E = (VB * η - B * Vη) / η ^ 3) :
    ((VB + d4 * (-(η / u))) * η - B * (Vη + d3 * (-(η / u)))) / η ^ 2 =
      η * (E - L) := by
  field_simp [hη, hu]
  rw [hE]
  field_simp [hη]
  ring_nf
  linear_combination -η * hLid

/-- 在任意严格位于出口之前的区间 `[0,T]` 上，真实出口数据上的二阶变分比
与 `secondVariationE` 相等。 -/
private lemma exitData_identification {g : ℝ → ℝ} {s0 T : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T ∈ Ioo (0 : ℝ) (exitTime g s0)) :
    ∃ Z : ℝ → Vec4,
      Z 0 = (1, deriv jUp s0, (0 : ℝ), jUpSecondDeriv s0) ∧
      ContinuousOn Z (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt (fun s => realState g s t) (Z t) s0) ∧
      (∀ t ∈ Ioo 0 T,
        HasDerivAt Z (fderiv ℝ (extendedVec g t) (realState g s0 t) (Z t)) t) ∧
      (∀ t ∈ Icc 0 T,
        variationRatio
          (fun τ => (exitR g s0 τ, exitJ g s0 τ, exitParamEta g s0 τ,
            exitParamB g s0 τ)) Z t = secondVariationE g s0 t) := by
  obtain ⟨Z, hZ0, hZcont, hZs, hZode, _⟩ :=
    exists_secondVariation_derivative_real hs0 hg hT
  refine ⟨Z, hZ0, hZcont, hZs, hZode, ?_⟩
  have hTle : T ≤ exitTime g s0 := le_of_lt hT.2
  have hXode := hasDerivAt_exitData_orbit (g := g) (s0 := s0) (T := T) hs0 hg hTle
  have hZode' : ∀ t ∈ Ioo 0 T,
      HasDerivAt Z
        (fderiv ℝ (extendedVec g t)
          (exitR g s0 t, exitJ g s0 t, exitParamEta g s0 t,
            exitParamB g s0 t) (Z t)) t := by
    intro t ht
    have h := hZode t ht
    have hEq := realState_eq_exitData_of_lt_exit (g := g) (s := s0) (t := t)
      hs0 hg (le_of_lt ht.1) (lt_of_lt_of_le ht.2 hTle)
    rwa [hEq] at h
  have hdom : ∀ t ∈ Ioo 0 T,
      ((exitR g s0 t, exitJ g s0 t, exitParamEta g s0 t,
          exitParamB g s0 t).1,
        (exitR g s0 t, exitJ g s0 t, exitParamEta g s0 t,
          exitParamB g s0 t).2.1, Hfun g t) ∈ flowDomain3 := by
    intro t ht
    exact exitData_mem_flowDomain3 (g := g) (s := s0) (t := t)
      hs0 hg (le_of_lt ht.1) (lt_of_lt_of_le ht.2 hTle)
  have hη : ∀ t ∈ Ioo 0 T,
      (exitR g s0 t, exitJ g s0 t, exitParamEta g s0 t,
        exitParamB g s0 t).2.2.1 ≠ 0 := by
    intro t ht
    have hS := sensitivityData_at_exit (g := g) (s0 := s0) hs0 hg
    have htIcc : t ∈ Icc 0 (exitTime g s0) :=
      ⟨le_of_lt ht.1, le_of_lt (lt_of_lt_of_le ht.2 hTle)⟩
    exact (hS.eta_pos htIcc).ne'
  have hza : ∀ t ∈ Ioo 0 T,
      (Z t).1 = (exitR g s0 t, exitJ g s0 t, exitParamEta g s0 t,
        exitParamB g s0 t).2.2.1 := by
    intro t ht
    have htIcc : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have htexit : t < exitTime g s0 := lt_of_lt_of_le ht.2 hTle
    have hcomp := (realState_deriv_components hs0 hg ht.1 htexit (hZs t htIcc)).1
    simpa [hcomp]
  have hzb : ∀ t ∈ Ioo 0 T,
      (Z t).2.1 = (exitR g s0 t, exitJ g s0 t, exitParamEta g s0 t,
        exitParamB g s0 t).2.2.2 := by
    intro t ht
    have htIcc : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have htexit : t < exitTime g s0 := lt_of_lt_of_le ht.2 hTle
    have hcomp := (realState_deriv_components hs0 hg ht.1 htexit (hZs t htIcc)).2
    simpa [hcomp]
  have hE0 : variationRatio
      (fun τ => (exitR g s0 τ, exitJ g s0 τ, exitParamEta g s0 τ,
        exitParamB g s0 τ)) Z 0 = jUpSecondDeriv s0 := by
    have hX0 := exitData_zero (g := g) (s0 := s0) hs0 hg
    simp [variationRatio, hZ0, hX0, exitParamEta_zero hs0 hg, exitParamB_zero hs0 hg]
  exact variationRatio_eq_secondVariationE (g := g) (s0 := s0) (T := T)
    hs0 hg (le_of_lt hT.1) hTle
    (X := fun τ => (exitR g s0 τ, exitJ g s0 τ, exitParamEta g s0 τ, exitParamB g s0 τ))
    (Z := Z) (fun t ht => rfl) hZcont hXode hZode' hdom hη hza hzb hE0

/-- 把 `LocalExtendedFlow.exists_localExtendedFlow_state` 的状态流与
`ODESensitivity.exists_uniform_variational_derivative` 拼成带一阶参数变分
`V` 与统一差商估计的完整局部四维流。 -/
private theorem exists_localExtendedFlow_full {g : ℝ → ℝ} (hg : HeatBudget g)
    {s0 t0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R)
    (ht0 : 0 < t0) (ht0_exit : t0 < exitTime g s0) :
    ∃ E : ℝ, ∃ δ : ℝ, ∃ C : ℝ, ∃ Y : ℝ → ℝ → Vec4, ∃ V : ℝ → Vec4,
      exitTime g s0 - t0 < E ∧ 0 < δ ∧ 0 ≤ C ∧
      (∀ s ∈ Ioo (s0 - δ) (s0 + δ),
        Y s 0 = realState g s t0) ∧
      (∀ s ∈ Ioo (s0 - δ) (s0 + δ),
        ContinuousOn (Y s) (Icc 0 E)) ∧
      (∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
        HasDerivWithinAt (Y s) (extendedVec g (t0 + τ) (Y s τ))
          (Icc 0 E) τ) ∧
      (∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
        Y s τ ∈ fourBox C) ∧
      (∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
        t0 + τ < exitTime g s → Y s τ = realState g s (t0 + τ)) ∧
      (∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
        t0 + τ = exitTime g s →
          Y s τ =
            ((exitState g s (exitTime g s)).1,
              (exitState g s (exitTime g s)).2, exitEta g s, exitB g s)) ∧
      (∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
        t0 + τ ≤ exitTime g s →
          (Y s τ).1 = (realState g s (t0 + τ)).1 ∧
          (Y s τ).2.1 = (realState g s (t0 + τ)).2.1) ∧
      HasDerivAt (fun s => realState g s t0) (V 0) s0 ∧
      ContinuousOn V (Icc 0 E) ∧
      (∀ τ ∈ Icc 0 E, HasDerivAt (fun s => Y s τ) (V τ) s0) ∧
      (∀ τ ∈ Ioo 0 E,
        HasDerivAt V (fderiv ℝ (extendedVec g (t0 + τ)) (Y s0 τ) (V τ)) τ) ∧
      (∀ ε > 0, ∃ ρ > 0, ∀ h : ℝ, h ≠ 0 → |h| < ρ →
        s0 + h ∈ Ioo (s0 - δ) (s0 + δ) ∧ ∀ τ ∈ Icc 0 E,
          ‖h⁻¹ • (Y (s0 + h) τ - Y s0 τ) - V τ‖ < ε) := by
  classical
  obtain ⟨E0, hE0gt, δ, hδpos, C, hC, Y, hY0, hYcont, hYode, hYmem,
    hYeq, hYbd, hYfirst⟩ :=
    exists_localExtendedFlow_state (g := g) hg hs0 ht0 ht0_exit
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hT0ltTmax : exitTime g s0 < Tmax := by
    have hle := FirstExitSolution.T_div_three_le hg
      (exitTime_exitState_spec hs0Icc hg)
    have hTmaxVal : Tmax = 3 / 4 := rfl
    have hRval : R = 5 / 4 := rfl
    have hT0le : exitTime g s0 ≤ 3 * (R - s0) := by linarith [hle]
    rw [hTmaxVal]
    linarith [hT0le, hs0.1, hRval]
  let E : ℝ := min E0 (Tmax - t0)
  have hE_gt : exitTime g s0 - t0 < E := by
    dsimp [E]
    exact lt_min hE0gt (by linarith)
  have hEpos : 0 < E := lt_of_lt_of_le (by linarith) (le_of_lt hE_gt)
  have hE_le_E0 : E ≤ E0 := min_le_left _ _
  have hE_le_Tmax : E ≤ Tmax - t0 := min_le_right _ _
  have hEmax : t0 + E ≤ Tmax := by linarith
  have hsubE : Icc (0 : ℝ) E ⊆ Icc 0 E0 := Icc_subset_Icc_right hE_le_E0
  have hYcontE : ∀ s ∈ Ioo (s0 - δ) (s0 + δ),
      ContinuousOn (Y s) (Icc 0 E) :=
    fun s hs => (hYcont s hs).mono hsubE
  have hYodeE : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
      HasDerivWithinAt (Y s) (extendedVec g (t0 + τ) (Y s τ))
        (Icc 0 E) τ := by
    intro s hs τ hτ
    exact (hYode s hs τ (hsubE hτ)).mono hsubE
  have hYmemE : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
      Y s τ ∈ fourBox C :=
    fun s hs τ hτ => hYmem s hs τ (hsubE hτ)
  have hYeqE : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
      t0 + τ < exitTime g s → Y s τ = realState g s (t0 + τ) :=
    fun s hs τ hτ => hYeq s hs τ (hsubE hτ)
  have hYbdE : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
      t0 + τ = exitTime g s →
        Y s τ =
          ((exitState g s (exitTime g s)).1,
            (exitState g s (exitTime g s)).2, exitEta g s, exitB g s) :=
    fun s hs τ hτ => hYbd s hs τ (hsubE hτ)
  have hYfirstE : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ τ ∈ Icc 0 E,
      t0 + τ ≤ exitTime g s →
        (Y s τ).1 = (realState g s (t0 + τ)).1 ∧
        (Y s τ).2.1 = (realState g s (t0 + τ)).2.1 :=
    fun s hs τ hτ => hYfirst s hs τ (hsubE hτ)
  obtain ⟨V0, hV0⟩ := exists_realState_hasDerivAt (g := g) (s0 := s0)
    (t := t0) hs0 hg (le_of_lt ht0) ht0_exit
  obtain ⟨M0, L0, hM0, hL0, hMb, hLb⟩ :=
    extendedVec_fderiv_bounds (g := g) hg (C := C)
  let Mn : ℝ≥0 := ⟨M0, hM0⟩
  have hdiff : ∀ τ ∈ Icc 0 E, ∀ z ∈ fourBox C,
      DifferentiableAt ℝ (extendedVec g (t0 + τ)) z := by
    intro τ hτ z hz
    have htmax : t0 + τ ∈ Icc 0 Tmax :=
      ⟨by linarith [ht0, hτ.1], by linarith [hτ.2, hEmax]⟩
    have hbox : (z.1, z.2.1, Hfun g (t0 + τ)) ∈ flowBox3K :=
      ⟨hz.1, hz.2.1, Hfun_bounds hg htmax.1⟩
    exact differentiableAt_extendedVec (g := g) (t := t0 + τ) (z := z)
      (flowBox3K_subset_flowDomain3 hbox)
  have hAbound : ∀ τ ∈ Icc 0 E, ∀ z ∈ fourBox C,
      ‖fderiv ℝ (extendedVec g (t0 + τ)) z‖ ≤ (Mn : ℝ) := by
    intro τ hτ z hz
    have htmax : t0 + τ ∈ Icc 0 Tmax :=
      ⟨by linarith [ht0, hτ.1], by linarith [hτ.2, hEmax]⟩
    have h := hMb (t0 + τ) htmax z hz
    change ‖fderiv ℝ (extendedVec g (t0 + τ)) z‖ ≤ M0
    exact h
  have hAlip : ∀ τ ∈ Icc 0 E, ∀ z ∈ fourBox C, ∀ w ∈ fourBox C,
      ‖fderiv ℝ (extendedVec g (t0 + τ)) z -
          fderiv ℝ (extendedVec g (t0 + τ)) w‖ ≤
        L0 * ‖z - w‖ := by
    intro τ hτ z hz w hw
    have htmax : t0 + τ ∈ Icc 0 Tmax :=
      ⟨by linarith [ht0, hτ.1], by linarith [hτ.2, hEmax]⟩
    exact hLb (t0 + τ) htmax z w hz hw
  obtain ⟨V, hV0eq, hVcont, hVs, hVode, hVunif⟩ :=
    exists_uniform_variational_derivative
      (f := fun τ => extendedVec g (t0 + τ)) (x := Y)
      (φ := fun s => realState g s t0) (v0 := V0)
      (s0 := s0) (T := E) (δ := δ) (K := fourBox C)
      Mn L0 hL0 hδpos (le_of_lt hEpos) (convex_fourBox C)
      hY0 hYodeE hYmemE hV0 hdiff hAbound hAlip
  have hV0der : HasDerivAt (fun s => realState g s t0) (V 0) s0 := by
    rw [hV0eq]
    exact hV0
  refine ⟨E, δ, C, Y, V, hE_gt, hδpos, hC, hY0, hYcontE, hYodeE, hYmemE,
    hYeqE, hYbdE, hYfirstE, hV0der, hVcont, hVs, hVode, ?_⟩
  simpa using hVunif

/-- **出口 `β_e` 的参数导数**：真实参数流满足
`∂ₛ β_e = η_e (E_e - 𝓛_e)`，其中 `E_e = secondVariationE g s0 (exitTime g s0)`。 -/
theorem exitBetaDerivative_of_realFlow {g : ℝ → ℝ} (hg : HeatBudget g) {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    ExitBetaDerivative g s0 (secondVariationE g s0) := by
  classical
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  let T0 : ℝ := exitTime g s0
  have hT0pos : 0 < T0 := by
    dsimp [T0]
    exact exitTime_pos_of_mem_Ioo hs0 hg
  let t0 : ℝ := T0 / 2
  have ht0pos : 0 < t0 := by dsimp [t0]; linarith
  have ht0ltT0 : t0 < T0 := by dsimp [t0]; linarith
  have ht0ltExit : t0 < exitTime g s0 := by simpa [T0] using ht0ltT0
  let T : ℝ := 3 * T0 / 4
  have hTpos : 0 < T := by dsimp [T]; linarith
  have hTltT0 : T < T0 := by dsimp [T]; linarith
  have ht0ltT : t0 < T := by dsimp [t0, T]; linarith
  have hTltExit : T < exitTime g s0 := by simpa [T0] using hTltT0
  -- 在严格早于出口的区间上，把真实二阶变分识别为 `secondVariationE`
  obtain ⟨Z0, hZ00, hZ0cont, hZ0s, hZ0ode, hZ0Eeq⟩ :=
    exitData_identification (g := g) (s0 := s0) (T := T) hs0 hg
      ⟨hTpos, hTltExit⟩
  -- 跨出口的局部四维流及其参数变分
  obtain ⟨E, δ, C, Y, V, hEgt, hδpos, hC, hY0, hYcont, hYode, hYmem,
    hYeq, hYbd, hYfirst, hV0der, hVcont, hVs, hVode, hVunif⟩ :=
    exists_localExtendedFlow_full (g := g) hg hs0 ht0pos ht0ltExit
  let τ0 : ℝ := T0 - t0
  have hτ0pos : 0 < τ0 := by dsimp [τ0]; linarith
  have hτ0ltE : τ0 < E := by
    have h := hEgt
    dsimp [τ0, T0]
    exact h
  have hEpos : 0 < E := lt_of_lt_of_le hτ0pos (le_of_lt hτ0ltE)
  have hτ0IccE : τ0 ∈ Icc 0 E := ⟨le_of_lt hτ0pos, le_of_lt hτ0ltE⟩
  have hτ0IooE : τ0 ∈ Ioo 0 E := ⟨hτ0pos, hτ0ltE⟩
  have hs0mem : s0 ∈ Ioo (s0 - δ) (s0 + δ) :=
    ⟨by linarith [hδpos], by linarith [hδpos]⟩
  have ht0τ0 : t0 + τ0 = exitTime g s0 := by dsimp [τ0, T0]; ring
  have hτ0eq : t0 + τ0 = T0 := by dsimp [τ0]; ring
  -- 初值变分与全局二阶变分在 `t0` 处一致
  have hY0eq : (fun s => Y s 0) =ᶠ[𝓝 s0] (fun s => realState g s t0) := by
    have hmem : Ioo (s0 - δ) (s0 + δ) ∈ 𝓝 s0 :=
      Ioo_mem_nhds (by linarith [hδpos]) (by linarith [hδpos])
    filter_upwards [hmem] with s hs
    exact hY0 s hs
  have hV0_eq_Z0 : V 0 = Z0 t0 := by
    have hYder0 := hVs 0 ⟨le_rfl, le_of_lt hEpos⟩
    have hreald := hYder0.congr_of_eventuallyEq hY0eq.symm
    have hZ0s_t0 := hZ0s t0 ⟨le_of_lt ht0pos, le_of_lt ht0ltT⟩
    exact hreald.unique hZ0s_t0
  let Xs : ℝ → Vec4 := exitDataShift g s0 t0
  let E1 : ℝ → ℝ := fun τ => variationRatio Xs V τ
  let E2 : ℝ → ℝ := fun τ => secondVariationE g s0 (t0 + τ)
  -- 移位后的变分满足线性化系统
  have hZode_shift : ∀ τ ∈ Ioo 0 τ0,
      HasDerivAt V (fderiv ℝ (extendedVec g (t0 + τ)) (Xs τ) (V τ)) τ := by
    intro τ hτ
    have hτE : τ ∈ Ioo 0 E := ⟨hτ.1, lt_trans hτ.2 hτ0ltE⟩
    have h := hVode τ hτE
    have hlt : t0 + τ < exitTime g s0 := by
      have hτ0' : τ0 = exitTime g s0 - t0 := by dsimp [τ0, T0]
      linarith [hτ.2, hτ0']
    have hYeqs0 : Y s0 τ = Xs τ := by
      have hY := hYeq s0 hs0mem τ
        ⟨le_of_lt hτ.1, le_of_lt (lt_trans hτ.2 hτ0ltE)⟩ hlt
      rw [hY]
      exact realState_eq_exitData_of_lt_exit (g := g) (s := s0) (t := t0 + τ)
        hs0 hg (by linarith [ht0pos, hτ.1]) hlt
    rwa [hYeqs0] at h
  -- 线性化分量与出口数据的对齐
  have hYfun_event : ∀ τ ∈ Ioo 0 τ0,
      (fun s => Y s τ) =ᶠ[𝓝 s0] (fun s => realState g s (t0 + τ)) := by
    intro τ hτ
    have hlt : t0 + τ < exitTime g s0 := by
      have hτ0' : τ0 = exitTime g s0 - t0 := by dsimp [τ0, T0]
      linarith [hτ.2, hτ0']
    have hτIccE : τ ∈ Icc 0 E :=
      ⟨le_of_lt hτ.1, le_of_lt (lt_trans hτ.2 hτ0ltE)⟩
    have hmem : Ioo (s0 - δ) (s0 + δ) ∈ 𝓝 s0 :=
      Ioo_mem_nhds (by linarith [hδpos]) (by linarith [hδpos])
    have hevlt : ∀ᶠ s in 𝓝 s0, t0 + τ < exitTime g s :=
      (exitTime_hasDerivAt hs0 hg).continuousAt.eventually (Ioi_mem_nhds hlt)
    filter_upwards [hmem, hevlt] with s hs hst
    exact hYeq s hs τ hτIccE hst
  have hV_components : ∀ τ ∈ Ioo 0 τ0,
      (V τ).1 = exitParamEta g s0 (t0 + τ) ∧
        (V τ).2.1 = exitParamB g s0 (t0 + τ) := by
    intro τ hτ
    have hlt : t0 + τ < exitTime g s0 := by
      have hτ0' : τ0 = exitTime g s0 - t0 := by dsimp [τ0, T0]
      linarith [hτ.2, hτ0']
    have ht0τpos : 0 < t0 + τ := by linarith [ht0pos, hτ.1]
    have hτIccE : τ ∈ Icc 0 E :=
      ⟨le_of_lt hτ.1, le_of_lt (lt_trans hτ.2 hτ0ltE)⟩
    obtain ⟨Zt, hZt⟩ := exists_realState_hasDerivAt (g := g) (s0 := s0)
      (t := t0 + τ) hs0 hg (le_of_lt ht0τpos) hlt
    have hYder := hVs τ hτIccE
    have hZt' : HasDerivAt (fun s => Y s τ) Zt s0 :=
      hZt.congr_of_eventuallyEq (hYfun_event τ hτ)
    have hVeq : V τ = Zt := hYder.unique hZt'
    obtain ⟨hC1, hC2⟩ :=
      realState_deriv_components (g := g) (s0 := s0) (t := t0 + τ)
        hs0 hg ht0τpos hlt hZt
    exact ⟨by rw [hVeq, hC1], by rw [hVeq, hC2]⟩
  have hza_shift : ∀ τ ∈ Ioo 0 τ0, (V τ).1 = (Xs τ).2.2.1 := by
    intro τ hτ
    have hc := (hV_components τ hτ).1
    simpa [Xs, exitDataShift] using hc
  have hzb_shift : ∀ τ ∈ Ioo 0 τ0, (V τ).2.1 = (Xs τ).2.2.2 := by
    intro τ hτ
    have hc := (hV_components τ hτ).2
    simpa [Xs, exitDataShift] using hc
  -- 移位后的 `E` 的连续性与线性方程
  have hshiftcont : ContinuousOn (fun τ : ℝ => t0 + τ) (Icc 0 τ0) :=
    continuousOn_const.add continuousOn_id
  have hmaps : MapsTo (fun τ : ℝ => t0 + τ) (Icc 0 τ0) (Icc 0 (exitTime g s0)) := by
    intro τ hτ
    have hτ0' : τ0 = exitTime g s0 - t0 := by dsimp [τ0, T0]
    constructor
    · linarith [ht0pos, hτ.1]
    · linarith [hτ.2, hτ0']
  have hXcont : ContinuousOn Xs (Icc 0 τ0) := by
    have hS := sensitivityData_at_exit (g := g) (s0 := s0) hs0 hg
    have hExitCont : ContinuousOn
        (fun u => (exitR g s0 u, exitJ g s0 u, exitParamEta g s0 u,
          exitParamB g s0 u)) (Icc 0 (exitTime g s0)) :=
      hS.hpost.hr_cont.prodMk (hS.hpost.hJ_cont.prodMk
        (hS.heta_cont.prodMk hS.hB_cont))
    have hcomp := hExitCont.comp hshiftcont hmaps
    have hcomp' : ContinuousOn
        (fun x : ℝ => (exitR g s0 (t0 + x), exitJ g s0 (t0 + x),
          exitParamEta g s0 (t0 + x), exitParamB g s0 (t0 + x)))
        (Icc 0 τ0) := by
      simpa [Function.comp_def] using hcomp
    change ContinuousOn
      (fun x : ℝ => (exitR g s0 (t0 + x), exitJ g s0 (t0 + x),
        exitParamEta g s0 (t0 + x), exitParamB g s0 (t0 + x))) (Icc 0 τ0)
    exact hcomp'
  have hE1cont : ContinuousOn E1 (Icc 0 τ0) := by
    have hVcont' : ContinuousOn V (Icc 0 τ0) :=
      hVcont.mono (Icc_subset_Icc_right (le_of_lt hτ0ltE))
    have hXη : ContinuousOn (fun τ => (Xs τ).2.2.1) (Icc 0 τ0) := by
      simpa using hXcont.snd.snd.fst
    have hXB : ContinuousOn (fun τ => (Xs τ).2.2.2) (Icc 0 τ0) := by
      simpa using hXcont.snd.snd.snd
    have hZη : ContinuousOn (fun τ => (V τ).2.2.1) (Icc 0 τ0) := by
      simpa using hVcont'.snd.snd.fst
    have hZB : ContinuousOn (fun τ => (V τ).2.2.2) (Icc 0 τ0) := by
      simpa using hVcont'.snd.snd.snd
    have hnum : ContinuousOn
        (fun τ => (V τ).2.2.2 * (Xs τ).2.2.1 - (Xs τ).2.2.2 * (V τ).2.2.1)
        (Icc 0 τ0) :=
      (hZB.mul hXη).sub (hXB.mul hZη)
    have hden : ContinuousOn (fun τ => ((Xs τ).2.2.1) ^ 3) (Icc 0 τ0) :=
      hXη.pow 3
    have hdenne : ∀ τ ∈ Icc 0 τ0, ((Xs τ).2.2.1) ^ 3 ≠ 0 := by
      intro τ hτ
      have hS := sensitivityData_at_exit (g := g) (s0 := s0) hs0 hg
      have hpos := hS.eta_pos (hmaps hτ)
      have hXηval : (Xs τ).2.2.1 = exitParamEta g s0 (t0 + τ) := rfl
      rw [hXηval]
      exact pow_ne_zero 3 hpos.ne'
    have hdiv := hnum.div hden hdenne
    exact hdiv.congr (fun τ _ => rfl)
  have hE2cont : ContinuousOn E2 (Icc 0 τ0) := by
    have hcomp := (continuousOn_secondVariationE hs0 hg).comp hshiftcont hmaps
    simpa [E2, Function.comp_def] using hcomp
  have hE1der : ∀ τ ∈ Ioo 0 τ0,
      HasDerivAt E1
        (secondVariationCoeffA g s0 (t0 + τ) * E1 τ +
          secondVariationCoeffC g s0 (t0 + τ)) τ := by
    intro τ hτ
    have hτle : τ0 ≤ exitTime g s0 - t0 := by
      have hτ0' : τ0 = exitTime g s0 - t0 := by dsimp [τ0, T0]
      linarith [hτ0']
    have h := variationRatio_exitDataShift_hasDerivAt (g := g) (s0 := s0)
      (t0 := t0) (τ0 := τ0) (τ := τ) hs0 hg ht0pos hτle hτ
      (V := V) (hZode_shift τ hτ) (hza_shift τ hτ) (hzb_shift τ hτ)
    simpa [E1, Xs] using h
  have hE2der : ∀ τ ∈ Ioo 0 τ0,
      HasDerivAt E2
        (secondVariationCoeffA g s0 (t0 + τ) * E2 τ +
          secondVariationCoeffC g s0 (t0 + τ)) τ := by
    intro τ hτ
    have hlt : t0 + τ < exitTime g s0 := by
      have hτ0' : τ0 = exitTime g s0 - t0 := by dsimp [τ0, T0]
      linarith [hτ.2, hτ0']
    have hpos : 0 < t0 + τ := by linarith [ht0pos, hτ.1]
    have habs := secondVariationE_hasDerivAt (g := g) (s0 := s0)
      (t := t0 + τ) hs0 hg hpos hlt
    have hshift : HasDerivAt (fun τ : ℝ => t0 + τ) (1 : ℝ) τ := by
      simpa using (hasDerivAt_id τ).const_add t0
    have hcomp := habs.comp τ hshift
    refine hcomp.congr_deriv ?_
    simp [E2, secondVariationDot_eq_coeff]
  have hE1zero : E1 0 = E2 0 := by
    have hratio : E1 0 =
        variationRatio
          (fun τ => (exitR g s0 τ, exitJ g s0 τ, exitParamEta g s0 τ,
            exitParamB g s0 τ)) Z0 t0 := by
      simp [E1, variationRatio, Xs, exitDataShift, hV0_eq_Z0]
    have hZ0E := hZ0Eeq t0 ⟨le_of_lt ht0pos, le_of_lt ht0ltT⟩
    rw [hratio, hZ0E]
    simp [E2]
  have ha_cont : ContinuousOn
      (fun τ : ℝ => secondVariationCoeffA g s0 (t0 + τ)) (Icc 0 τ0) := by
    have hcomp := ((continuousOn_secondVariationCoeff hs0 hg).1).comp
      hshiftcont hmaps
    simpa [Function.comp_def] using hcomp
  have hc_cont : ContinuousOn
      (fun τ : ℝ => secondVariationCoeffC g s0 (t0 + τ)) (Icc 0 τ0) := by
    have hcomp := ((continuousOn_secondVariationCoeff hs0 hg).2).comp
      hshiftcont hmaps
    simpa [Function.comp_def] using hcomp
  have hEshift : ∀ τ ∈ Icc 0 τ0, E1 τ = E2 τ :=
    linear_ode_unique (a := fun τ : ℝ => secondVariationCoeffA g s0 (t0 + τ))
      (c := fun τ : ℝ => secondVariationCoeffC g s0 (t0 + τ))
      (E1 := E1) (E2 := E2) hτ0pos ha_cont hE1cont hE2cont hE1der hE2der hE1zero
  have hE_at_exit : variationRatio Xs V τ0 =
      secondVariationE g s0 (exitTime g s0) := by
    have h := hEshift τ0 ⟨le_of_lt hτ0pos, le_rfl⟩
    simpa [E1, E2, ht0τ0] using h
  -- 出口极限点与边界导数
  have hYexit : Y s0 τ0 = (R, outletJ g s0, exitEta g s0, exitB g s0) := by
    have hbd := hYbd s0 hs0mem τ0 hτ0IccE (by dsimp [τ0, T0]; ring)
    rw [hbd]
    simp [outletJ, outletState, outletTime, exitState_r_exit hs0Icc hg]
  have hmemExit : (R, outletJ g s0, exitEta g s0, exitB g s0) ∈ fourBox C := by
    have hm := hYmem s0 hs0mem τ0 hτ0IccE
    rwa [hYexit] at hm
  have hdomExit : (R, outletJ g s0, Hfun g T0) ∈ flowDomain3 := by
    have hbox : (R, outletJ g s0, Hfun g T0) ∈ flowBox3K :=
      ⟨hmemExit.1, hmemExit.2.1, Hfun_bounds (g := g) hg (le_of_lt hT0pos)⟩
    exact flowBox3K_subset_flowDomain3 hbox
  have hd3 : (extendedVec g T0 (Y s0 τ0)).2.2.1 =
      varEtaDot (outletJ g s0) (outletH g s0) (exitB g s0) := by
    rw [hYexit, extendedVec_third_eq_varEtaDot]
    simp [outletH, outletTime, T0]
  have hd4 : (extendedVec g T0 (Y s0 τ0)).2.2.2 =
      varBDot R (outletJ g s0) (outletH g s0) (exitEta g s0) (exitB g s0) := by
    rw [hYexit]
    have h := extendedVec_fourth_eq_varBDot (g := g) (t := T0)
      (z := (R, outletJ g s0, exitEta g s0, exitB g s0)) hdomExit
    rw [h]
    simp [outletH, outletTime, T0]
  have hYode_s0 := (hYode s0 hs0mem τ0 hτ0IccE).hasDerivAt
    (Icc_mem_nhds hτ0pos hτ0ltE)
  have hsumT : t0 + τ0 = T0 := by dsimp [τ0]; ring
  have hYode_s0' : HasDerivAt (Y s0) (extendedVec g T0 (Y s0 τ0)) τ0 := by
    simpa [hsumT] using hYode_s0
  have hFderiv3 : HasDerivAt (fun t => (Y s0 t).2.2.1)
      ((extendedVec g T0 (Y s0 τ0)).2.2.1) τ0 := by
    have h := hYode_s0'.hasFDerivAt.snd.snd.fst.hasDerivAt
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] using h
  have hFderiv4 : HasDerivAt (fun t => (Y s0 t).2.2.2)
      ((extendedVec g T0 (Y s0 τ0)).2.2.2) τ0 := by
    have h := hYode_s0'.hasFDerivAt.snd.snd.snd.hasDerivAt
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] using h
  have hVcontAt := hVcont.continuousAt (Icc_mem_nhds hτ0pos hτ0ltE)
  have hηcont3 : ContinuousAt (fun t => (V t).2.2.1) τ0 := by
    simpa using hVcontAt.snd.snd.fst
  have hηcont4 : ContinuousAt (fun t => (V t).2.2.2) τ0 := by
    simpa using hVcontAt.snd.snd.snd
  -- 移动边界 `s ↦ exitTime g s - t0` 的导数
  let τs : ℝ → ℝ := fun s => exitTime g s - t0
  have hτeq : τs s0 = τ0 := by dsimp [τs, τ0, T0]
  have hflowU : flowU g s0 (exitTime g s0) = outletU g s0 := by
    unfold flowU outletU outletJ outletH outletState outletTime
    rw [globalState_eq_exitState hs0Icc hg (exitTime g s0)
      ⟨exitTime_nonneg_of_mem hs0Icc hg, le_rfl⟩]
  have hτderiv : HasDerivAt τs (-(exitEta g s0) / outletU g s0) s0 := by
    have h := (exitTime_hasDerivAt hs0 hg).sub_const t0
    rw [hflowU] at h
    simpa [τs] using h
  have hOutletUpos : 0 < outletU g s0 := by
    have h := (outlet_bounds hs0Icc hg).2.2.2.1
    linarith
  have hτ'ne : (-(exitEta g s0) / outletU g s0) ≠ 0 := by
    apply div_ne_zero
    · exact neg_ne_zero.mpr (exitEta_pos hs0 hg).ne'
    · exact ne_of_gt hOutletUpos
  have hτcont : ContinuousAt τs s0 := hτderiv.continuousAt
  -- 标量一致差商估计（从四维范数估计投影）
  let ρ2 : ℝ := min (τ0 / 2) ((E - τ0) / 2)
  have hρ2pos : 0 < ρ2 := lt_min (by positivity) (by linarith [hτ0ltE])
  have hρ2_le1 : ρ2 ≤ τ0 / 2 := min_le_left _ _
  have hρ2_le2 : ρ2 ≤ (E - τ0) / 2 := min_le_right _ _
  have huniform3 : ∀ ε > 0, ∃ ρ > 0, ∀ h : ℝ, h ≠ 0 → |h| < ρ →
      ∀ t : ℝ, |t - τ0| < ρ2 →
        |((Y (s0 + h) t).2.2.1 - (Y s0 t).2.2.1) / h - (V t).2.2.1| < ε := by
    intro ε hε
    obtain ⟨ρ, hρpos, hρ⟩ := hVunif ε hε
    refine ⟨ρ, hρpos, ?_⟩
    intro h hh hhr t ht
    have htIcc : t ∈ Icc 0 E := by
      have habs := abs_lt.mp ht
      constructor
      · linarith [habs.1, hρ2_le1]
      · linarith [habs.2, hρ2_le2]
    have hbound := (hρ h hh hhr).2 t htIcc
    have heq : ((Y (s0 + h) t).2.2.1 - (Y s0 t).2.2.1) / h - (V t).2.2.1 =
        (h⁻¹ • (Y (s0 + h) t - Y s0 t) - V t).2.2.1 := by
      simp [div_eq_mul_inv]
      ring
    rw [heq]
    exact lt_of_le_of_lt (abs_third_sub_le_norm4 _ _) hbound
  have huniform4 : ∀ ε > 0, ∃ ρ > 0, ∀ h : ℝ, h ≠ 0 → |h| < ρ →
      ∀ t : ℝ, |t - τ0| < ρ2 →
        |((Y (s0 + h) t).2.2.2 - (Y s0 t).2.2.2) / h - (V t).2.2.2| < ε := by
    intro ε hε
    obtain ⟨ρ, hρpos, hρ⟩ := hVunif ε hε
    refine ⟨ρ, hρpos, ?_⟩
    intro h hh hhr t ht
    have htIcc : t ∈ Icc 0 E := by
      have habs := abs_lt.mp ht
      constructor
      · linarith [habs.1, hρ2_le1]
      · linarith [habs.2, hρ2_le2]
    have hbound := (hρ h hh hhr).2 t htIcc
    have heq : ((Y (s0 + h) t).2.2.2 - (Y s0 t).2.2.2) / h - (V t).2.2.2 =
        (h⁻¹ • (Y (s0 + h) t - Y s0 t) - V t).2.2.2 := by
      simp [div_eq_mul_inv]
      ring
    rw [heq]
    exact lt_of_le_of_lt (abs_fourth_sub_le_norm4 _ _) hbound
  -- 移动边界上的链式法则
  have hAη_raw := hasDerivAt_comp_of_uniform_sderiv
    (F := fun s t => (Y s t).2.2.1) (τ := τs) (s0 := s0) (τ0 := τ0)
    (τ' := -(exitEta g s0) / outletU g s0)
    (d := (extendedVec g T0 (Y s0 τ0)).2.2.1)
    (η := fun t => (V t).2.2.1)
    hτeq hτcont hτderiv hτ'ne hFderiv3 hηcont3 hρ2pos huniform3
  have hAB_raw := hasDerivAt_comp_of_uniform_sderiv
    (F := fun s t => (Y s t).2.2.2) (τ := τs) (s0 := s0) (τ0 := τ0)
    (τ' := -(exitEta g s0) / outletU g s0)
    (d := (extendedVec g T0 (Y s0 τ0)).2.2.2)
    (η := fun t => (V t).2.2.2)
    hτeq hτcont hτderiv hτ'ne hFderiv4 hηcont4 hρ2pos huniform4
  have hevτ : ∀ᶠ s in 𝓝 s0, τs s ∈ Icc 0 E := by
    have hmem : Icc 0 E ∈ 𝓝 (τs s0) := by rw [hτeq]; exact Icc_mem_nhds hτ0pos hτ0ltE
    exact hτcont.eventually hmem
  have hevent : ∀ᶠ s in 𝓝 s0,
      (Y s (τs s)).2.2.1 = exitEta g s ∧ (Y s (τs s)).2.2.2 = exitB g s := by
    have hmem : Ioo (s0 - δ) (s0 + δ) ∈ 𝓝 s0 :=
      Ioo_mem_nhds (by linarith [hδpos]) (by linarith [hδpos])
    filter_upwards [hmem, hevτ] with s hs hτmem
    have hsum : t0 + τs s = exitTime g s := by dsimp [τs]; ring
    have hbd := hYbd s hs (τs s) hτmem hsum
    constructor <;> simp [hbd]
  have hAη_eq : (fun s => (Y s (τs s)).2.2.1) =ᶠ[𝓝 s0]
      (fun s => exitEta g s) := by
    filter_upwards [hevent] with s hs
    exact hs.1
  have hAB_eq : (fun s => (Y s (τs s)).2.2.2) =ᶠ[𝓝 s0]
      (fun s => exitB g s) := by
    filter_upwards [hevent] with s hs
    exact hs.2
  have hEta_has : HasDerivAt (fun s => exitEta g s)
      ((V τ0).2.2.1 +
        (extendedVec g T0 (Y s0 τ0)).2.2.1 *
          (-(exitEta g s0) / outletU g s0)) s0 :=
    hAη_raw.congr_of_eventuallyEq hAη_eq.symm
  have hB_has : HasDerivAt (fun s => exitB g s)
      ((V τ0).2.2.2 +
        (extendedVec g T0 (Y s0 τ0)).2.2.2 *
          (-(exitEta g s0) / outletU g s0)) s0 :=
    hAB_raw.congr_of_eventuallyEq hAB_eq.symm
  have hη_exit : exitEta g s0 ≠ 0 := (exitEta_pos hs0 hg).ne'
  have hBeta_der := hB_has.div hEta_has hη_exit
  -- 代数化简
  have hLid : varBDot R (outletJ g s0) (outletH g s0) (exitEta g s0) (exitB g s0) *
        exitEta g s0 -
      exitB g s0 * varEtaDot (outletJ g s0) (outletH g s0) (exitB g s0) =
      outletU g s0 * varL R (outletJ g s0) (outletH g s0)
        (exitB g s0 / exitEta g s0) * (exitEta g s0) ^ 2 := by
    have h := varBDot_mul_sub_varEtaDot (r := R)
      (J := outletJ g s0) (H := outletH g s0)
      (η := exitEta g s0) (B := exitB g s0)
      (by norm_num [R]) hη_exit
    simpa [outletU] using h
  have hXexit : Xs τ0 = (R, outletJ g s0, exitEta g s0, exitB g s0) := by
    have hsum : t0 + τ0 = exitTime g s0 := ht0τ0
    simp [Xs, exitDataShift, hsum, exitParamEta_at_exit, exitParamB_at_exit,
      exitState_r_exit hs0Icc hg, outletJ, outletState, outletTime]
  have hEshape : variationRatio Xs V τ0 =
      ((V τ0).2.2.2 * exitEta g s0 - exitB g s0 * (V τ0).2.2.1) /
        (exitEta g s0) ^ 3 := by
    simp [variationRatio, hXexit]
  refine hBeta_der.congr_deriv ?_
  rw [hd3, hd4, ← hE_at_exit, hEshape]
  rw [neg_div]
  exact @exitBetaDerivative_algebra (exitEta g s0) (exitB g s0)
    (outletU g s0)
    (varL R (outletJ g s0) (outletH g s0) (exitB g s0 / exitEta g s0))
    (varEtaDot (outletJ g s0) (outletH g s0) (exitB g s0))
    (varBDot R (outletJ g s0) (outletH g s0) (exitEta g s0) (exitB g s0))
    ((V τ0).2.2.1) ((V τ0).2.2.2)
    (((V τ0).2.2.2 * exitEta g s0 - exitB g s0 * (V τ0).2.2.1) /
      (exitEta g s0) ^ 3)
    hη_exit hOutletUpos.ne' hLid rfl

/-- 推论：真实参数流的出口 `Γ` 数据（把 `secondVariationE` 的无条件
`ExitBetaDerivative` 代入 `exitGammaData_of_exitBetaDerivative`）。 -/
theorem actual_exitGammaData {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ExitGammaData g s0 (exitTime g s0) (exitR g s0) (exitJ g s0)
      (exitParamEta g s0) (exitParamB g s0) (secondVariationE g s0) :=
  exitGammaData_of_exitBetaDerivative hs0 hg
    (exitBetaDerivative_of_realFlow hg hs0)

end TransonicReaction
