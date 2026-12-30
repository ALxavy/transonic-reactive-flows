import Mathlib

/-!
# 极值次序与内点解数

本模块抽离论文第 3 章“压力极值与解数公式”的纯序/单调性内核，不依赖常微分方程。
设 `t` 是严格递增的断点序列，`P` 在相邻断点间交替严格单调。记
`N(p) = ncard {τ ∈ Ioo 0 1 | P τ = p}`；端点不计，内部极值点只计一次。

主要结果：
* `rootCount_decomposition`：把解数分解为各分支开区间内的根与内部断点根之和；
* `rootCount_formula_of_heightOrder`：在“谷值低于 `P 0`、峰值高于 `P 0`”的次序下，
  化为定理 3.3 的示性函数公式；
* `rootCount_formula_of_extremumOrder`：上述次序的直接推论，其中 `extremumOrder`
  还包含论文式 (3.1.1) 的谷值严格递减、峰值严格递增条件。
* `rootCount_formula`：以端点值 `P 0`、`P 1` 书写的最终形式。

所有结论均经 Lean 4 内核检查，未使用占位证明或额外公理声明。
-/

noncomputable section

open scoped Classical

namespace TransonicReaction

/-- 命题的 `ℕ`-值示性函数。 -/
def indicator (q : Prop) : ℕ :=
  if q then 1 else 0

@[simp]
lemma indicator_true {q : Prop} (h : q) : indicator q = 1 := by
  simp [indicator, h]

@[simp]
lemma indicator_false {q : Prop} (h : ¬q) : indicator q = 0 := by
  simp [indicator, h]

/-- 线性序中 `[a,p]` 的示性计数：左闭区间由开区间与右端点组成。 -/
private lemma indicator_le_eq_lt_add_eq (a b : ℝ) :
    indicator (a ≤ b) = indicator (a < b) + indicator (b = a) := by
  by_cases h : a < b
  · have hne : b ≠ a := ne_of_gt h
    simp [indicator, h, h.le, hne]
  · have hle : a ≤ b ↔ b = a := by
      constructor
      · intro hab
        exact le_antisymm (le_of_not_gt h) hab
      · rintro rfl
        exact le_rfl
    by_cases heq : b = a
    · have hle' : a ≤ b := hle.mpr heq
      rw [indicator_true hle', indicator_false h, indicator_true heq]
    · have hle' : ¬a ≤ b := fun hab ↦ heq (hle.mp hab)
      rw [indicator_false hle', indicator_false h, indicator_false heq]

/-- 上述拆分也可把端点写在左边，便于合并谷值项。 -/
private lemma indicator_le_eq_lt_add_eq_right (a b : ℝ) :
    indicator (a ≤ b) = indicator (a < b) + indicator (a = b) := by
  rw [indicator_le_eq_lt_add_eq a b]
  congr 1
  by_cases h : a = b
  · have h' : b = a := h.symm
    rw [indicator_true h', indicator_true h]
  · have h' : ¬b = a := fun hba ↦ h hba.symm
    rw [indicator_false h', indicator_false h]

/-- 展开 `indicator` 后可直接重写右端点的 `if` 形式。 -/
private lemma ite_le_eq_lt_add_eq_right (a b : ℝ) :
    (if a ≤ b then (1 : ℕ) else 0) =
      (if a < b then 1 else 0) + (if a = b then 1 else 0) :=
  indicator_le_eq_lt_add_eq_right a b

/-- 第 `i+1` 个内部极大值 `A_{i+1} = P(t(2i+1))`（`i = 0,…,n-1`）。 -/
def peakValue (P : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  P (t (2 * i + 1))

/-- 第 `i+1` 个内部极小值 `B_{i+1} = P(t(2i+2))`（`i = 0,…,n-1`）。 -/
def valleyValue (P : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  P (t (2 * i + 2))

/-- 分支 `[t k, t(k+1)]` 的开区间根数（无全局次序假设）。 -/
def openBranchCount (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ) (k : ℕ) : ℕ :=
  if Even k then
    indicator (P (t k) < p ∧ p < P (t (k + 1)))
  else
    indicator (P (t (k + 1)) < p ∧ p < P (t k))

/-- 严格递增分支的开区间根集有限，且根数为对应开区间指示。 -/
private lemma branch_roots_strictMonoOn
    (f : ℝ → ℝ) (a b p : ℝ) (hab : a < b)
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hfmono : StrictMonoOn f (Set.Icc a b)) :
    ({x ∈ Set.Ioo a b | f x = p}.Finite) ∧
      ({x ∈ Set.Ioo a b | f x = p}.ncard =
        indicator (f a < p ∧ p < f b)) := by
  by_cases hp : f a < p ∧ p < f b
  · obtain ⟨x, hxIcc, hxp⟩ :=
      intermediate_value_Icc hab.le hfcont (show p ∈ Set.Icc (f a) (f b) from
        ⟨hp.1.le, hp.2.le⟩)
    have hxIoo : x ∈ Set.Ioo a b := by
      have hneA : x ≠ a := by
        intro hxa
        have hfa : f a = p := by
          rw [← hxa]
          exact hxp
        exact (ne_of_lt hp.1) hfa
      have hneB : x ≠ b := by
        intro hxb
        have hfb : f b = p := by
          rw [← hxb]
          exact hxp
        exact (ne_of_gt hp.2) hfb
      refine ⟨?_, ?_⟩
      · exact lt_of_le_of_ne hxIcc.1 hneA.symm
      · exact lt_of_le_of_ne hxIcc.2 hneB
    have hset : {x ∈ Set.Ioo a b | f x = p} = {x} := by
      ext y
      constructor
      · rintro ⟨hyIoo, hyp⟩
        have hyMem : y ∈ Set.Icc a b := ⟨le_of_lt hyIoo.1, le_of_lt hyIoo.2⟩
        have hxMem : x ∈ Set.Icc a b := ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩
        exact hfmono.injOn hyMem hxMem (by rw [hyp, hxp])
      · rintro rfl
        exact ⟨hxIoo, hxp⟩
    constructor
    · rw [hset]
      exact Set.finite_singleton x
    · rw [hset]
      simp [indicator, hp]
  · have hempty : {x ∈ Set.Ioo a b | f x = p} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hyIoo, hyp⟩
      apply hp
      have hyMem : y ∈ Set.Icc a b := ⟨le_of_lt hyIoo.1, le_of_lt hyIoo.2⟩
      have haMem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
      have hbMem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
      rw [← hyp]
      exact ⟨hfmono haMem hyMem hyIoo.1, hfmono hyMem hbMem hyIoo.2⟩
    constructor
    · rw [hempty]
      exact Set.finite_empty
    · rw [hempty, Set.ncard_empty]
      simp [indicator, hp]

/-- 严格递减分支的开区间根集有限，且根数为对应开区间指示。 -/
private lemma branch_roots_strictAntiOn
    (f : ℝ → ℝ) (a b p : ℝ) (hab : a < b)
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hfanti : StrictAntiOn f (Set.Icc a b)) :
    ({x ∈ Set.Ioo a b | f x = p}.Finite) ∧
      ({x ∈ Set.Ioo a b | f x = p}.ncard =
        indicator (f b < p ∧ p < f a)) := by
  by_cases hp : f b < p ∧ p < f a
  · obtain ⟨x, hxIcc, hxp⟩ :=
      intermediate_value_Icc' hab.le hfcont (show p ∈ Set.Icc (f b) (f a) from
        ⟨hp.1.le, hp.2.le⟩)
    have hxIoo : x ∈ Set.Ioo a b := by
      have hneA : x ≠ a := by
        intro hxa
        have hfa : f a = p := by
          rw [← hxa]
          exact hxp
        exact (ne_of_gt hp.2) hfa
      have hneB : x ≠ b := by
        intro hxb
        have hfb : f b = p := by
          rw [← hxb]
          exact hxp
        exact (ne_of_lt hp.1) hfb
      refine ⟨?_, ?_⟩
      · exact lt_of_le_of_ne hxIcc.1 hneA.symm
      · exact lt_of_le_of_ne hxIcc.2 hneB
    have hset : {x ∈ Set.Ioo a b | f x = p} = {x} := by
      ext y
      constructor
      · rintro ⟨hyIoo, hyp⟩
        have hyMem : y ∈ Set.Icc a b := ⟨le_of_lt hyIoo.1, le_of_lt hyIoo.2⟩
        have hxMem : x ∈ Set.Icc a b := ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩
        exact hfanti.injOn hyMem hxMem (by rw [hyp, hxp])
      · rintro rfl
        exact ⟨hxIoo, hxp⟩
    constructor
    · rw [hset]
      exact Set.finite_singleton x
    · rw [hset]
      simp [indicator, hp]
  · have hempty : {x ∈ Set.Ioo a b | f x = p} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hyIoo, hyp⟩
      apply hp
      have hyMem : y ∈ Set.Icc a b := ⟨le_of_lt hyIoo.1, le_of_lt hyIoo.2⟩
      have haMem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
      have hbMem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
      rw [← hyp]
      exact ⟨hfanti hyMem hbMem hyIoo.2, hfanti haMem hyMem hyIoo.1⟩
    constructor
    · rw [hempty]
      exact Set.finite_empty
    · rw [hempty, Set.ncard_empty]
      simp [indicator, hp]

/-- 在严格递增断点处切开开区间：左右开区间根与切点根互斥。 -/
private lemma ncard_roots_Ioo_split
    (f : ℝ → ℝ) (a c b p : ℝ) (hac : a < c) (hcb : c < b)
    (hfinL : ({x ∈ Set.Ioo a c | f x = p}).Finite)
    (hfinR : ({x ∈ Set.Ioo c b | f x = p}).Finite) :
    ({x ∈ Set.Ioo a b | f x = p}).Finite ∧
      ({x ∈ Set.Ioo a b | f x = p}.ncard =
        ({x ∈ Set.Ioo a c | f x = p}).ncard +
          indicator (f c = p) +
          ({x ∈ Set.Ioo c b | f x = p}).ncard) := by
  let L : Set ℝ := {x ∈ Set.Ioo a c | f x = p}
  let M : Set ℝ := if f c = p then {c} else ∅
  let R : Set ℝ := {x ∈ Set.Ioo c b | f x = p}
  have hMfin : M.Finite := by
    by_cases hfc : f c = p
    · simp [M, hfc]
    · simp [M, hfc]
  have hset : {x ∈ Set.Ioo a b | f x = p} = L ∪ (M ∪ R) := by
    ext x
    constructor
    · rintro ⟨hxIoo, hxp⟩
      rcases lt_trichotomy x c with hxc | hxeq | hxc
      · exact Or.inl ⟨⟨hxIoo.1, hxc⟩, hxp⟩
      · refine Or.inr (Or.inl ?_)
        have hfc : f c = p := by
          rw [← hxeq]
          exact hxp
        simpa [M, hfc] using hxeq
      · exact Or.inr (Or.inr ⟨⟨hxc, hxIoo.2⟩, hxp⟩)
    · rintro (hxL | hxMid | hxR)
      · exact ⟨⟨hxL.1.1, hxL.1.2.trans hcb⟩, hxL.2⟩
      · by_cases hfc : f c = p
        · have hxc : x = c := by simpa [M, hfc] using hxMid
          rw [hxc]
          exact ⟨⟨hac, hcb⟩, hfc⟩
        · simp [M, hfc] at hxMid
      · exact ⟨⟨hac.trans hxR.1.1, hxR.1.2⟩, hxR.2⟩
  have hdisjLR : Disjoint L R := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    exact (lt_asymm hxL.1.2 hxR.1.1)
  have hdisjLM : Disjoint L M := by
    rw [Set.disjoint_left]
    intro x hxL hxM
    by_cases hfc : f c = p
    · have hxc : x = c := by simpa [M, hfc] using hxM
      rw [hxc] at hxL
      exact (lt_irrefl c) hxL.1.2
    · simp [M, hfc] at hxM
  have hdisjMR : Disjoint M R := by
    rw [Set.disjoint_left]
    intro x hxM hxR
    by_cases hfc : f c = p
    · have hxc : x = c := by simpa [M, hfc] using hxM
      rw [hxc] at hxR
      exact (lt_irrefl c) hxR.1.1
    · simp [M, hfc] at hxM
  have hdisjLMR : Disjoint L (M ∪ R) := by
    rw [Set.disjoint_left]
    intro x hxL hxMR
    rcases hxMR with hxM | hxR
    · exact (Set.disjoint_left.mp hdisjLM hxL) hxM
    · exact (Set.disjoint_left.mp hdisjLR hxL) hxR
  have hMcard : M.ncard = indicator (f c = p) := by
    by_cases hfc : f c = p <;> simp [M, indicator, hfc]
  have hfinTotal : ({x ∈ Set.Ioo a b | f x = p}).Finite := by
    rw [hset]
    exact hfinL.union (hMfin.union hfinR)
  refine ⟨hfinTotal, ?_⟩
  rw [hset, Set.ncard_union_eq hdisjLMR hfinL (hMfin.union hfinR),
    Set.ncard_union_eq hdisjMR hMfin hfinR, hMcard]
  dsimp [L, R]
  omega

/-- 有限严格递增断点链上的根数分解。 -/
private lemma rootCount_chain_aux
    (M : ℕ) (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ)
    (ht : StrictMono t)
    (hcont : ContinuousOn P (Set.Icc (t 0) (t M)))
    (heven : ∀ k < M, Even k → StrictMonoOn P (Set.Icc (t k) (t (k + 1))))
    (hodd : ∀ k < M, Odd k → StrictAntiOn P (Set.Icc (t k) (t (k + 1)))) :
    ({x ∈ Set.Ioo (t 0) (t M) | P x = p}.Finite) ∧
      (Set.ncard {x ∈ Set.Ioo (t 0) (t M) | P x = p} =
        (∑ k ∈ Finset.range M, openBranchCount P t p k) +
          ∑ j ∈ Finset.Ico 1 M, indicator (P (t j) = p)) := by
  induction M with
  | zero =>
      simp
  | succ M ih =>
      by_cases hM0 : M = 0
      · subst M
        have hcont0 : ContinuousOn P (Set.Icc (t 0) (t 1)) := by simpa using hcont
        have hmono0 : StrictMonoOn P (Set.Icc (t 0) (t 1)) :=
          heven 0 (by omega) (by norm_num)
        have hb := branch_roots_strictMonoOn P (t 0) (t 1) p (ht (Nat.lt_succ_self 0))
          hcont0 hmono0
        constructor
        · exact hb.1
        · rw [hb.2]
          simp [openBranchCount]
      · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
        have hcontM : ContinuousOn P (Set.Icc (t 0) (t M)) := by
          refine hcont.mono (Set.Icc_subset_Icc_right ?_)
          exact (ht.monotone (Nat.le_succ M))
        have hevenM : ∀ k < M, Even k → StrictMonoOn P (Set.Icc (t k) (t (k + 1))) := by
          intro k hk hkEven
          exact heven k (Nat.lt_trans hk (Nat.lt_succ_self M)) hkEven
        have hoddM : ∀ k < M, Odd k → StrictAntiOn P (Set.Icc (t k) (t (k + 1))) := by
          intro k hk hkOdd
          exact hodd k (Nat.lt_trans hk (Nat.lt_succ_self M)) hkOdd
        obtain ⟨hfinOld, hcardOld⟩ := ih hcontM hevenM hoddM
        have hcontBranch : ContinuousOn P (Set.Icc (t M) (t (M + 1))) := by
          refine hcont.mono (Set.Icc_subset_Icc ?_ le_rfl)
          exact ht.monotone (Nat.zero_le M)
        have hbranchM :
            ({x ∈ Set.Ioo (t M) (t (M + 1)) | P x = p}.Finite) ∧
              ({x ∈ Set.Ioo (t M) (t (M + 1)) | P x = p}.ncard =
                openBranchCount P t p M) := by
          rcases Nat.even_or_odd M with hEven | hOdd
          · have hb := branch_roots_strictMonoOn P (t M) (t (M + 1)) p
              (ht (Nat.lt_succ_self M)) hcontBranch
              (heven M (Nat.lt_succ_self M) hEven)
            simpa [openBranchCount, hEven] using hb
          · have hnot : ¬ Even M := Nat.not_even_iff_odd.mpr hOdd
            have hb := branch_roots_strictAntiOn P (t M) (t (M + 1)) p
              (ht (Nat.lt_succ_self M)) hcontBranch
              (hodd M (Nat.lt_succ_self M) hOdd)
            simpa [openBranchCount, hnot] using hb
        obtain ⟨hfinNew, hcardNew⟩ := ncard_roots_Ioo_split P (t 0) (t M) (t (M + 1)) p
          (ht hMpos) (ht (Nat.lt_succ_self M)) hfinOld hbranchM.1
        refine ⟨hfinNew, ?_⟩
        have hsumBranch :
            (∑ k ∈ Finset.range (M + 1), openBranchCount P t p k) =
              (∑ k ∈ Finset.range M, openBranchCount P t p k) +
                openBranchCount P t p M := by
          exact Finset.sum_range_succ (fun k ↦ openBranchCount P t p k) M
        have hsumPoints :
            (∑ j ∈ Finset.Ico 1 (M + 1), indicator (P (t j) = p)) =
              (∑ j ∈ Finset.Ico 1 M, indicator (P (t j) = p)) +
                indicator (P (t M) = p) := by
          rw [show M + 1 = M + 1 by rfl,
            Finset.sum_Ico_succ_top (show 1 ≤ M by omega)]
        rw [hcardNew, hcardOld, hbranchM.2, hsumBranch, hsumPoints]
        simp only [Nat.add_assoc]
        omega

/-- 任意严格递增断点链上的压力水平集有限。 -/
theorem rootCount_chain_finite
    (M : ℕ) (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ)
    (ht : StrictMono t)
    (hcont : ContinuousOn P (Set.Icc (t 0) (t M)))
    (heven : ∀ k < M, Even k → StrictMonoOn P (Set.Icc (t k) (t (k + 1))))
    (hodd : ∀ k < M, Odd k → StrictAntiOn P (Set.Icc (t k) (t (k + 1)))) :
    {x ∈ Set.Ioo (t 0) (t M) | P x = p}.Finite :=
  (rootCount_chain_aux M P t p ht hcont heven hodd).1

/-- 任意严格递增断点链上的根数分解（不假设全局极值高度次序）。 -/
theorem rootCount_chain
    (M : ℕ) (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ)
    (ht : StrictMono t)
    (hcont : ContinuousOn P (Set.Icc (t 0) (t M)))
    (heven : ∀ k < M, Even k → StrictMonoOn P (Set.Icc (t k) (t (k + 1))))
    (hodd : ∀ k < M, Odd k → StrictAntiOn P (Set.Icc (t k) (t (k + 1)))) :
    Set.ncard {x ∈ Set.Ioo (t 0) (t M) | P x = p} =
      (∑ k ∈ Finset.range M, openBranchCount P t p k) +
        ∑ j ∈ Finset.Ico 1 M, indicator (P (t j) = p) :=
  (rootCount_chain_aux M P t p ht hcont heven hodd).2

/-- 第 3 章所用的端点规范化断点链上的“分支开区间 + 内部断点”分解。 -/
theorem rootCount_decomposition
    (n : ℕ) (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ)
    (ht : StrictMono t) (ht0 : t 0 = 0) (htN : t (2 * n + 1) = 1)
    (hcont : ContinuousOn P (Set.Icc 0 1))
    (heven : ∀ k < 2 * n + 1, Even k →
      StrictMonoOn P (Set.Icc (t k) (t (k + 1))))
    (hodd : ∀ k < 2 * n + 1, Odd k →
      StrictAntiOn P (Set.Icc (t k) (t (k + 1)))) :
    Set.ncard {x ∈ Set.Ioo 0 1 | P x = p} =
      (∑ k ∈ Finset.range (2 * n + 1), openBranchCount P t p k) +
        ∑ j ∈ Finset.Ico 1 (2 * n + 1), indicator (P (t j) = p) := by
  have hcont' : ContinuousOn P (Set.Icc (t 0) (t (2 * n + 1))) := by
    simpa [ht0, htN] using hcont
  have hchain := rootCount_chain (2 * n + 1) P t p ht hcont' heven hodd
  simpa [ht0, htN] using hchain

/-- 定理 3.3 化简实际所需的弱高度次序：所有谷值在起点值下方，所有峰值在上方，
且起点值严格小于终点值。 -/
def HeightOrder (n : ℕ) (P : ℝ → ℝ) (t : ℕ → ℝ) : Prop :=
  P (t 0) < P (t (2 * n + 1)) ∧
    (∀ i ∈ Finset.range n, valleyValue P t i < P (t 0)) ∧
    (∀ i ∈ Finset.range n, P (t 0) < peakValue P t i)

/-- 论文式 (3.1.1) 的完整极值次序。在 `HeightOrder` 之外，还要求谷值随指标严格递减、
峰值随指标严格递增，并保留端点处的正性 `0 < B_n`（`n=0` 时即 `0 < P_f`）。 -/
def ExtremumOrder (n : ℕ) (P : ℝ → ℝ) (t : ℕ → ℝ) : Prop :=
  HeightOrder n P t ∧
    0 < P (t (2 * n)) ∧
    (∀ i j, i ∈ Finset.range n → j ∈ Finset.range n → i < j →
      valleyValue P t j < valleyValue P t i) ∧
    (∀ i j, i ∈ Finset.range n → j ∈ Finset.range n → i < j →
      peakValue P t i < peakValue P t j) ∧
    (∀ i ∈ Finset.range n, peakValue P t i < P (t (2 * n + 1)))

/-- 把 `2n+1` 个分支按“首分支 + 下降/上升成对”重排。 -/
private lemma sum_range_branch_pairs (n : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ Finset.range (2 * n + 1), f k) =
      f 0 + ∑ i ∈ Finset.range n, (f (2 * i + 1) + f (2 * i + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rw [Finset.sum_range_succ]
      omega

/-- 把 `2n` 个内部断点按峰/谷成对重排。 -/
private lemma sum_Ico_point_pairs (n : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.Ico 1 (2 * n + 1), f j) =
      ∑ i ∈ Finset.range n, (f (2 * i + 1) + f (2 * i + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 3) by omega]
      rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega,
        Finset.sum_Ico_succ_top (show 1 ≤ 2 * n + 2 by omega)]
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega,
        Finset.sum_Ico_succ_top (show 1 ≤ 2 * n + 1 by omega)]
      rw [ih, Finset.sum_range_succ]
      have harg : 2 * n + 1 + 1 = 2 * n + 2 := by omega
      rw [harg]
      omega

/-- 奇数编号的下降分支的开区间根数。 -/
private lemma openBranchCount_odd_pair (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ) (i : ℕ) :
    openBranchCount P t p (2 * i + 1) =
      indicator (valleyValue P t i < p ∧ p < peakValue P t i) := by
  have hodd : Odd (2 * i + 1) := ⟨i, rfl⟩
  have hnot : ¬ Even (2 * i + 1) := Nat.not_even_iff_odd.mpr hodd
  simp [openBranchCount, hnot, valleyValue, peakValue]

/-- 偶数编号的上升分支的开区间根数。 -/
private lemma openBranchCount_even_pair (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ) (i : ℕ) :
    openBranchCount P t p (2 * i + 2) =
      indicator (valleyValue P t i < p ∧ p < P (t (2 * i + 3))) := by
  have heven : Even (2 * i + 2) := ⟨i + 1, by omega⟩
  simp [openBranchCount, heven, valleyValue]

/-- 弱高度次序下的定理 3.3 解数公式。这里 `peakValue P t i`、`valleyValue P t i`
分别代表论文中的 `A_{i+1}`、`B_{i+1}`（`i=0,…,n-1`）。 -/
theorem rootCount_formula_of_heightOrder
    (n : ℕ) (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ)
    (ht : StrictMono t) (ht0 : t 0 = 0) (htN : t (2 * n + 1) = 1)
    (hcont : ContinuousOn P (Set.Icc 0 1))
    (heven : ∀ k < 2 * n + 1, Even k →
      StrictMonoOn P (Set.Icc (t k) (t (k + 1))))
    (hodd : ∀ k < 2 * n + 1, Odd k →
      StrictAntiOn P (Set.Icc (t k) (t (k + 1))))
    (horder : HeightOrder n P t) :
    Set.ncard {x ∈ Set.Ioo 0 1 | P x = p} =
      indicator (P (t 0) < p ∧ p < P (t (2 * n + 1))) +
        ∑ i ∈ Finset.range n,
          (indicator (valleyValue P t i < p ∧ p < peakValue P t i) +
            indicator (valleyValue P t i ≤ p ∧ p ≤ peakValue P t i)) := by
  have hdecomp := rootCount_decomposition n P t p ht ht0 htN hcont heven hodd
  rw [hdecomp, sum_range_branch_pairs, sum_Ico_point_pairs]
  have hbc0 : openBranchCount P t p 0 =
      indicator (P (t 0) < p ∧ p < P (t 1)) := by
    simp [openBranchCount]
  rw [hbc0]
  by_cases hn0 : n = 0
  · subst n
    simp
  · rcases horder with ⟨hstartEnd, hvalley, hpeak⟩
    have hnext : ∀ i ∈ Finset.range n, P (t 0) < P (t (2 * i + 3)) := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      by_cases h : i + 1 < n
      · have hP := hpeak (i + 1) (Finset.mem_range.mpr h)
        have heq : 2 * (i + 1) + 1 = 2 * i + 3 := by omega
        change P (t 0) < peakValue P t (i + 1) at hP
        rw [peakValue] at hP
        rw [heq] at hP
        exact hP
      · have heq : 2 * i + 3 = 2 * n + 1 := by omega
        simpa [heq] using hstartEnd
    by_cases hp : p ≤ P (t 0)
    · have hI0 : indicator (P (t 0) < p ∧ p < P (t 1)) = 0 := by
        simp [indicator, not_lt.mpr hp]
      have hE0 : indicator (P (t 0) < p ∧ p < P (t (2 * n + 1))) = 0 := by
        simp [indicator, not_lt.mpr hp]
      rw [hI0, hE0]
      simp only [zero_add]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hB := hvalley i hi
      have hA := hpeak i hi
      have hnexti := hnext i hi
      have hpA : p < peakValue P t i := lt_of_le_of_lt hp hA
      have hpA_le : p ≤ peakValue P t i := le_of_lt hpA
      have hpNext : p < P (t (2 * i + 3)) := lt_of_le_of_lt hp hnexti
      have hneA : peakValue P t i ≠ p := ne_of_gt hpA
      have hnePeak : P (t (2 * i + 1)) ≠ p := by
        simpa [peakValue] using hneA
      rw [openBranchCount_odd_pair, openBranchCount_even_pair]
      simp [indicator, hpA, hpA_le, hpNext, hnePeak]
      rw [ite_le_eq_lt_add_eq_right]
      simp only [valleyValue]
      ac_rfl
    · have hpf : P (t 0) < p := lt_of_not_ge hp
      have hEh : indicator (P (t 0) < p ∧ p < P (t (2 * n + 1))) =
          indicator (p < P (t (2 * n + 1))) := by
        simp [indicator, hpf]
      have hb0h : indicator (P (t 0) < p ∧ p < P (t 1)) =
          indicator (p < peakValue P t 0) := by
        simp [indicator, hpf, peakValue]
      have hSbranch :
          (∑ i ∈ Finset.range n,
              (openBranchCount P t p (2 * i + 1) + openBranchCount P t p (2 * i + 2))) =
            ∑ i ∈ Finset.range n,
              (indicator (p < peakValue P t i) + indicator (p < P (t (2 * i + 3)))) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hBp : valleyValue P t i < p := lt_trans (hvalley i hi) hpf
        rw [openBranchCount_odd_pair, openBranchCount_even_pair]
        simp [indicator, hBp]
      have hSpoint :
          (∑ i ∈ Finset.range n,
              (indicator (P (t (2 * i + 1)) = p) +
                indicator (P (t (2 * i + 2)) = p))) =
            ∑ i ∈ Finset.range n, indicator (peakValue P t i = p) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hBp : valleyValue P t i < p := lt_trans (hvalley i hi) hpf
        have hBne : valleyValue P t i ≠ p := ne_of_lt hBp
        change indicator (peakValue P t i = p) + indicator (valleyValue P t i = p) =
          indicator (peakValue P t i = p)
        simp [indicator, hBne]
      have hTarget :
          (∑ i ∈ Finset.range n,
              (indicator (valleyValue P t i < p ∧ p < peakValue P t i) +
                indicator (valleyValue P t i ≤ p ∧ p ≤ peakValue P t i))) =
            ∑ i ∈ Finset.range n,
              (indicator (p < peakValue P t i) + indicator (p ≤ peakValue P t i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hBp : valleyValue P t i < p := lt_trans (hvalley i hi) hpf
        simp [indicator, hBp, le_of_lt hBp]
      have hpeakSum :
          (∑ i ∈ Finset.range n, indicator (p < peakValue P t i)) =
            (∑ i ∈ Finset.range (n - 1), indicator (p < peakValue P t (i + 1))) +
              indicator (p < peakValue P t 0) := by
        conv_lhs =>
          rw [show n = (n - 1) + 1 by omega]
        rw [Finset.sum_range_succ']
      have hnextSum :
          (∑ i ∈ Finset.range n, indicator (p < P (t (2 * i + 3)))) =
            (∑ i ∈ Finset.range (n - 1), indicator (p < peakValue P t (i + 1))) +
              indicator (p < P (t (2 * n + 1))) := by
        conv_lhs =>
          rw [show n = (n - 1) + 1 by omega]
        rw [Finset.sum_range_succ]
        have hsumEq :
            (∑ i ∈ Finset.range (n - 1), indicator (p < P (t (2 * i + 3)))) =
              ∑ i ∈ Finset.range (n - 1), indicator (p < peakValue P t (i + 1)) := by
          apply Finset.sum_congr rfl
          intro i hi
          congr 1
        have hend :
            indicator (p < P (t (2 * (n - 1) + 3))) =
              indicator (p < P (t (2 * n + 1))) := by
          have heq : 2 * (n - 1) + 3 = 2 * n + 1 := by omega
          rw [heq]
        rw [hsumEq, hend]
      rw [hb0h, hEh, hSbranch, hSpoint, hTarget]
      simp_rw [indicator_le_eq_lt_add_eq]
      simp_rw [Finset.sum_add_distrib]
      rw [hpeakSum, hnextSum]
      omega

/-- 论文式 (3.1.1) 完整极值次序下的定理 3.3 解数公式。 -/
theorem rootCount_formula_of_extremumOrder
    (n : ℕ) (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ)
    (ht : StrictMono t) (ht0 : t 0 = 0) (htN : t (2 * n + 1) = 1)
    (hcont : ContinuousOn P (Set.Icc 0 1))
    (heven : ∀ k < 2 * n + 1, Even k →
      StrictMonoOn P (Set.Icc (t k) (t (k + 1))))
    (hodd : ∀ k < 2 * n + 1, Odd k →
      StrictAntiOn P (Set.Icc (t k) (t (k + 1))))
    (horder : ExtremumOrder n P t) :
    Set.ncard {x ∈ Set.Ioo 0 1 | P x = p} =
      indicator (P (t 0) < p ∧ p < P (t (2 * n + 1))) +
        ∑ i ∈ Finset.range n,
          (indicator (valleyValue P t i < p ∧ p < peakValue P t i) +
            indicator (valleyValue P t i ≤ p ∧ p ≤ peakValue P t i)) :=
  rootCount_formula_of_heightOrder n P t p ht ht0 htN hcont heven hodd horder.1

/-- 定理 3.3 解数公式（以端点值 `P 0`、`P 1` 及 `i=0,…,n-1` 的峰谷值书写）。 -/
theorem rootCount_formula
    (n : ℕ) (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ)
    (ht : StrictMono t) (ht0 : t 0 = 0) (htN : t (2 * n + 1) = 1)
    (hcont : ContinuousOn P (Set.Icc 0 1))
    (heven : ∀ k < 2 * n + 1, Even k →
      StrictMonoOn P (Set.Icc (t k) (t (k + 1))))
    (hodd : ∀ k < 2 * n + 1, Odd k →
      StrictAntiOn P (Set.Icc (t k) (t (k + 1))))
    (horder : ExtremumOrder n P t) :
    Set.ncard {x ∈ Set.Ioo 0 1 | P x = p} =
      indicator (P 0 < p ∧ p < P 1) +
        ∑ i ∈ Finset.range n,
          (indicator (valleyValue P t i < p ∧ p < peakValue P t i) +
            indicator (valleyValue P t i ≤ p ∧ p ≤ peakValue P t i)) := by
  have h := rootCount_formula_of_extremumOrder n P t p ht ht0 htN hcont heven hodd horder
  simpa [ht0, htN] using h

end TransonicReaction
