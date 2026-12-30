import TransonicVerification.Model.ParametricFlow
import TransonicVerification.Model.VariationBounds

/-!
# 将参数变分识别为 `SensitivityData`

本模块把 `ParametricFlow` 中已经证明的 `paramEta`、`paramB`
与 `VariationBounds` 使用的条件结构连接起来。
-/

noncomputable section

namespace TransonicReaction

open Real Set

/-- 把引理 2.1 的解谓词限制到较短的终端时间。 -/
lemma PostshockSolution.mono_T {s T T' : ℝ} {r J H g : ℝ → ℝ}
    (h : PostshockSolution s T' r J H g) (hT0 : 0 ≤ T) (hTT' : T ≤ T') :
    PostshockSolution s T r J H g := by
  have hsub : Set.Icc 0 T ⊆ Set.Icc 0 T' := Set.Icc_subset_Icc_right hTT'
  refine
    { hs := h.hs
      hT := hT0
      hg_cont := h.hg_cont
      hg_nonneg := h.hg_nonneg
      hH_cont := h.hH_cont.mono hsub
      hH_deriv := by
        intro τ hτ
        exact h.hH_deriv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hTT'⟩
      hH0 := h.hH0
      hH_upper := by
        intro τ hτ
        exact h.hH_upper τ (hsub hτ)
      hr_cont := h.hr_cont.mono hsub
      hJ_cont := h.hJ_cont.mono hsub
      hr0 := h.hr0
      hJ0 := h.hJ0
      hr_upper := by
        intro τ hτ
        exact h.hr_upper τ (hsub hτ)
      hr_ode := by
        intro τ hτ
        exact (h.hr_ode τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hTT'⟩).mono hsub
      hJ_ode := by
        intro τ hτ
        exact (h.hJ_ode τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hTT'⟩).mono hsub }

/-- 对 `T < exitTime g s`，参数变分就是 `VariationBounds` 所需的 `SensitivityData`。 -/
theorem sensitivityData_of_lt_exit {g : ℝ → ℝ} {s T : ℝ}
    (hs : s ∈ Set.Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T ∈ Set.Ioo (0 : ℝ) (exitTime g s)) :
    SensitivityData s T g
      (fun τ => (exitState g s τ).1)
      (fun τ => (exitState g s τ).2)
      (paramEta g s) (paramB g s) := by
  have hsIcc : s ∈ Set.Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hpost : PostshockSolution s T
      (fun τ => (exitState g s τ).1) (fun τ => (exitState g s τ).2)
      (Hfun g) g :=
    (exitSolution_postshock hsIcc hg).mono_T (le_of_lt hT.1) (le_of_lt hT.2)
  obtain ⟨y, hy0, hycont, hys, hyode, hyunif⟩ :=
    globalState_param_deriv hs hg hT
  have hglobal_eq : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      globalState g s τ = exitState g s τ := by
    intro τ hτ
    exact globalState_eq_exitState hsIcc hg τ
      ⟨hτ.1, le_trans hτ.2 (le_of_lt hT.2)⟩
  have heta_eq : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      paramEta g s τ = (y τ).1 := by
    intro τ hτ
    have hfst : HasDerivAt (fun s' => (globalState g s' τ).1) (y τ).1 s := by
      simpa using (hys τ hτ).hasFDerivAt.fst.hasDerivAt
    dsimp [paramEta]
    exact hfst.deriv
  have hB_eq : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      paramB g s τ = (y τ).2 := by
    intro τ hτ
    have hsnd : HasDerivAt (fun s' => (globalState g s' τ).2) (y τ).2 s := by
      simpa using (hys τ hτ).hasFDerivAt.snd.hasDerivAt
    dsimp [paramB]
    exact hsnd.deriv
  have heta_cont : ContinuousOn (paramEta g s) (Set.Icc 0 T) :=
    (hycont.fst).congr heta_eq
  have hB_cont : ContinuousOn (paramB g s) (Set.Icc 0 T) :=
    (hycont.snd).congr hB_eq
  refine
    { hs := hs
      hT := le_of_lt hT.1
      hg := hg
      hpost := hpost
      heta0 := paramEta_zero hs hg
      hB0 := paramB_zero hs hg
      heta_cont := heta_cont
      hB_cont := hB_cont
      heta_ode := by
        intro τ hτ
        have hder := paramEta_hasDerivAt hs hg hτ.1 (lt_trans hτ.2 hT.2)
        have hglob := hglobal_eq τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
        have hder' : HasDerivWithinAt (paramEta g s)
            (-(uSmall (exitState g s τ).2 (Hfun g τ) /
                dDisc (exitState g s τ).2 (Hfun g τ)) * paramB g s τ)
            (Set.Icc 0 T) τ := by
          convert hder.hasDerivWithinAt (s := Set.Icc 0 T) using 1
          rw [show flowU g s τ = uSmall (exitState g s τ).2 (Hfun g τ) by
            unfold flowU
            rw [hglob],
            show flowD g s τ = dDisc (exitState g s τ).2 (Hfun g τ) by
            unfold flowD
            rw [hglob]]
        exact hder'
      hB_ode := by
        intro τ hτ
        have hder := paramB_hasDerivAt hs hg hτ.1 (lt_trans hτ.2 hT.2)
        have hglob := hglobal_eq τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
        have hdeq :
            flowU g s τ * flowA1 g s τ * paramB g s τ -
                flowU g s τ * flowF g s τ * paramEta g s τ /
                  (exitState g s τ).1 =
              varBDot (exitState g s τ).1 (exitState g s τ).2 (Hfun g τ)
                (paramEta g s τ) (paramB g s τ) := by
          unfold varBDot varA1 varF
          unfold flowA1 flowF flowW flowD flowU
          rw [hglob]
          ring
        simpa [hdeq, globalState_eq_exitState hsIcc hg τ
          ⟨le_of_lt hτ.1, le_of_lt (lt_trans hτ.2 hT.2)⟩]
          using hder.hasDerivWithinAt (s := Set.Icc 0 T) }

end TransonicReaction
