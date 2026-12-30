import TransonicVerification.Analysis.FiniteZeros
import TransonicVerification.Theorems.FiniteBoundExtension

/-!
# 实解析函数水平集的统一基数上界

本模块证明：实解析函数在紧区间上的所有水平集共享同一个基数上界（只依赖于函数与区间，
不依赖于水平值 `y`）。这是把“对每个背压，水平集有限”加强为“存在对全部背压统一的 `M`”。

主要结果：

* `fiber_ncard_le_critical_ncard_add_two`：纯实数分析引理。若 `f` 在 `[a,b]` 上连续，
  且 `[a,b]` 内临界点集 `C = {x ∈ [a,b] | deriv f x = 0}` 有限，则对每个 `y`，水平集
  `{x ∈ [a,b] | f x = y}` 可单射地映入有限集 `{a,b} ∪ C`，因此其基数至多为
  `C.ncard + 2`（比粗略的 `2 * C.ncard + 3` 更紧）。
  单射的构造：不在 `{a,b} ∪ C` 中的水平集点 `x` 映到 `{a,b} ∪ C` 中大于 `x` 的最小点。
  若 `x < z` 是两个水平集点，Rolle 定理在 `(x,z)` 内给出临界点 `c`，于是该映射在水平集上
  严格单调，从而单射。
* `uniform_fiber_bound_of_analyticOnNhd`：若 `f` 在包含 `[a,b]` 的连通开集 `U` 上解析且
  `f a ≠ f b`，则存在统一的 `M : ℕ`（可取 `C.ncard + 2`，其中 `C` 为 `[a,b]` 内的临界点集），
  使得对任意 `y : ℝ`，`{x ∈ [a,b] | f x = y}.ncard ≤ M`。`f a ≠ f b` 保证 `deriv f` 不在 `U`
  上恒为零，从而临界点集有限。
* `uniform_outletPressure_fiber_bound_of_analytic_extension`：对固定管道出口压力 `outletPressure g`
  （`HeatBudget g`）的任意与物理区间一致的解析延拓，得到全体背压的统一有限上界。
* `uniform_network_outletPressure_fiber_bound_of_analytic_extension`：固定有限网络、热预算
  `networkTotalHeat net ≤ 2 / 5` 时的统一上界版本。

所有结论均经 Lean 4 内核检查，未使用占位证明或额外公理声明。
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TransonicReaction

/-- 纯实数分析引理：若 `f` 在 `[a,b]` 上连续且 `[a,b]` 内临界点集有限，则每个水平集的
基数不超过临界点数加 `2`。 -/
theorem fiber_ncard_le_critical_ncard_add_two
    {f : ℝ → ℝ} {a b y : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hcrit : {x : ℝ | x ∈ Icc a b ∧ deriv f x = 0}.Finite) :
    {x : ℝ | x ∈ Icc a b ∧ f x = y}.ncard ≤
      {x : ℝ | x ∈ Icc a b ∧ deriv f x = 0}.ncard + 2 := by
  classical
  set C : Set ℝ := {x : ℝ | x ∈ Icc a b ∧ deriv f x = 0} with hC
  set T : Set ℝ := {x : ℝ | x ∈ Icc a b ∧ f x = y} with hT
  have hCfin : C.Finite := hcrit
  set B : Set ℝ := insert a (insert b C) with hB
  have haB : a ∈ B := by simp [hB]
  have hbB : b ∈ B := by simp [hB]
  have hBfin : B.Finite := by
    rw [hB]
    exact (hCfin.insert b).insert a
  have hCB : C ⊆ B := by
    intro x hx
    simp [hB, hx]
  have hBcard : B.ncard ≤ C.ncard + 2 := by
    have h1 : B.ncard ≤ (insert b C).ncard + 1 := by
      simpa [hB] using Set.ncard_insert_le a (insert b C)
    have h2 : (insert b C).ncard ≤ C.ncard + 1 := Set.ncard_insert_le b C
    omega
  let Bf : Finset ℝ := hBfin.toFinset
  have hBf_mem : ∀ x : ℝ, x ∈ Bf ↔ x ∈ B := fun x => hBfin.mem_toFinset
  let S : ℝ → Finset ℝ := fun x => Bf.filter (fun z => x < z)
  let nextB : ℝ → ℝ := fun x => if h : (S x).Nonempty then (S x).min' h else b
  have hnext_mem : ∀ {x : ℝ}, (S x).Nonempty → nextB x ∈ B ∧ x < nextB x := by
    intro x hx
    have hmem : nextB x ∈ S x := by
      dsimp only [nextB]
      rw [dite_eq_left hx]
      exact Finset.min'_mem (S x) hx
    simp only [S, Finset.mem_filter, hBf_mem] at hmem
    exact ⟨hmem.1, hmem.2⟩
  have hnext_le : ∀ {x z : ℝ}, z ∈ B → x < z → nextB x ≤ z := by
    intro x z hz hxz
    have hSxz : z ∈ S x := by
      simp only [S, Finset.mem_filter, hBf_mem]
      exact ⟨hz, hxz⟩
    have hne : (S x).Nonempty := ⟨z, hSxz⟩
    dsimp only [nextB]
    rw [dite_eq_left hne]
    exact Finset.min'_le (S x) z hSxz
  let F : ℝ → ℝ := fun x => if x ∈ B then x else nextB x
  have hF_mem : ∀ x ∈ T, F x ∈ B := by
    intro x hx
    by_cases hxB : x ∈ B
    · simp [F, hxB]
    · have hxI : x ∈ Icc a b := hx.1
      have hxb : x < b := lt_of_le_of_ne hxI.2 (fun h => hxB (h ▸ hbB))
      have hne : (S x).Nonempty := ⟨b, by
        simp only [S, Finset.mem_filter, hBf_mem]
        exact ⟨hbB, hxb⟩⟩
      have hmem : nextB x ∈ B := (hnext_mem hne).1
      simpa [F, hxB] using hmem
  have hF_lt : ∀ x ∈ T, ∀ z ∈ T, x < z → F x < F z := by
    intro x hx z hz hxz
    have hxI : x ∈ Icc a b := hx.1
    have hzI : z ∈ Icc a b := hz.1
    have hcont' : ContinuousOn f (Icc x z) :=
      hcont.mono (Set.Icc_subset_Icc hxI.1 hzI.2)
    have hfxz : f x = f z := hx.2.trans hz.2.symm
    obtain ⟨c, hc, hcderiv⟩ := exists_deriv_eq_zero hxz hcont' hfxz
    have hcC : c ∈ C := by
      refine ⟨⟨le_trans hxI.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hzI.2⟩, hcderiv⟩
    have hcB : c ∈ B := hCB hcC
    have hleft : F x ≤ c := by
      by_cases hxB : x ∈ B
      · simp [F, hxB]
        exact le_of_lt hc.1
      · have hSne : (S x).Nonempty := ⟨c, by
          simp only [S, Finset.mem_filter, hBf_mem]
          exact ⟨hcB, hc.1⟩⟩
        have hle : nextB x ≤ c := hnext_le hcB hc.1
        simpa [F, hxB] using hle
    have hright : c < F z := by
      by_cases hzB : z ∈ B
      · simp [F, hzB]
        exact hc.2
      · have hzb : z < b := lt_of_le_of_ne hzI.2 (fun h => hzB (h ▸ hbB))
        have hSne : (S z).Nonempty := ⟨b, by
          simp only [S, Finset.mem_filter, hBf_mem]
          exact ⟨hbB, hzb⟩⟩
        have hgt : z < nextB z := (hnext_mem hSne).2
        have hlt : c < nextB z := lt_trans hc.2 hgt
        simpa [F, hzB] using hlt
    linarith
  have hF_inj : InjOn F T := by
    intro x hx z hz hFxz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (hF_lt x hx z hz hlt)) hFxz
    · exact (ne_of_gt (hF_lt z hz x hx hgt)) hFxz
  have hle : T.ncard ≤ B.ncard :=
    Set.ncard_le_ncard_of_injOn (s := T) (t := B) F hF_mem hF_inj hBfin
  exact hle.trans hBcard

/-- **统一纤维基数上界**：实解析函数在包含紧区间 `[a,b]` 的连通开集上解析、且两端取值不同，
则所有水平集具有统一基数上界，且可取 `M = [a,b] 内临界点数 + 2`。 -/
theorem uniform_fiber_bound_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Icc a b ⊆ U) (hf : AnalyticOnNhd ℝ f U)
    (hne : f a ≠ f b) :
    ∃ M : ℕ, ∀ y : ℝ, {x : ℝ | x ∈ Icc a b ∧ f x = y}.ncard ≤ M := by
  have habne : a ≠ b := by
    intro hab
    exact hne (by rw [hab])
  by_cases hab : a < b
  · have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hderiv_ne : ¬ EqOn (deriv f) 0 U := by
      intro hzero
      have hdiff : DifferentiableOn ℝ f U := hf.differentiableOn
      exact hne (hUopen.is_const_of_deriv_eq_zero hUconn hdiff hzero (hsub haI) (hsub hbI))
    have hcrit : {x : ℝ | x ∈ Icc a b ∧ deriv f x = 0}.Finite :=
      finite_criticalPoints_of_analyticOnNhd_of_analytic hUopen hUconn hsub hf hderiv_ne
    have hcont : ContinuousOn f (Icc a b) := hf.continuousOn.mono hsub
    refine ⟨{x : ℝ | x ∈ Icc a b ∧ deriv f x = 0}.ncard + 2, fun y => ?_⟩
    exact fiber_ncard_le_critical_ncard_add_two hcont hcrit
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm habne)
    refine ⟨0, fun y => ?_⟩
    have hempty : {x : ℝ | x ∈ Icc a b ∧ f x = y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxa : a ≤ x := hx.1.1
      have hxb : x ≤ b := hx.1.2
      linarith
    rw [hempty]
    simp

/-- 管道出口压力解析延拓的统一纤维上界：与真实压力在物理区间 `[1,R]` 上一致的解析延拓，
给出对所有背压 `p` 统一的水平集基数上界。 -/
theorem uniform_outletPressure_fiber_bound_of_analytic_extension
    {g f : ℝ → ℝ} {U : Set ℝ} (hg : HeatBudget g)
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Icc (1 : ℝ) R ⊆ U) (hf : AnalyticOnNhd ℝ f U)
    (heq : EqOn f (outletPressure g) (Icc (1 : ℝ) R)) :
    ∃ M : ℕ, ∀ p : ℝ,
      {s : ℝ | s ∈ Icc (1 : ℝ) R ∧ outletPressure g s = p}.ncard ≤ M := by
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, one_lt_R.le⟩
  have hR : R ∈ Icc (1 : ℝ) R := ⟨one_lt_R.le, le_rfl⟩
  have hdiff : f 1 ≠ f R := by
    rw [heq h1, heq hR]
    exact outletPressure_one_ne_at_R_of_heatBudget hg
  obtain ⟨M, hM⟩ :=
    uniform_fiber_bound_of_analyticOnNhd hUopen hUconn hsub hf hdiff
  refine ⟨M, fun p => ?_⟩
  have hset : {s : ℝ | s ∈ Icc (1 : ℝ) R ∧ outletPressure g s = p} =
      {s : ℝ | s ∈ Icc (1 : ℝ) R ∧ f s = p} := by
    ext s
    constructor
    · rintro ⟨hs, hsp⟩
      exact ⟨hs, by rw [heq hs, hsp]⟩
    · rintro ⟨hs, hsp⟩
      exact ⟨hs, by rw [← heq hs, hsp]⟩
  rw [hset]
  exact hM p

/-- 一般有限网络、热预算下的统一纤维上界版本。 -/
theorem uniform_network_outletPressure_fiber_bound_of_analytic_extension
    {N : ℕ} (net : LinearNetwork N) {f : ℝ → ℝ} {U : Set ℝ}
    (hbudget : networkTotalHeat net ≤ 2 / 5)
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Icc (1 : ℝ) R ⊆ U) (hf : AnalyticOnNhd ℝ f U)
    (heq : EqOn f (outletPressure (networkG net)) (Icc (1 : ℝ) R)) :
    ∃ M : ℕ, ∀ p : ℝ,
      {s : ℝ | s ∈ Icc (1 : ℝ) R ∧
        outletPressure (networkG net) s = p}.ncard ≤ M :=
  uniform_outletPressure_fiber_bound_of_analytic_extension
    ((networkG_heatBudget_iff net).2 hbudget) hUopen hUconn hsub hf heq

/-- 逐点局部解析延拓同时给出每个水平集的有限性及对所有水平统一的基数上界。 -/
theorem uniform_network_outletPressure_finite_and_bounded_of_local_extensions
    {N : ℕ} (net : LinearNetwork N)
    (hbudget : networkTotalHeat net ≤ 2 / 5)
    (hlocal : ∀ s ∈ Icc (1 : ℝ) R, ∃ f : ℝ → ℝ,
      AnalyticAt ℝ f s ∧
        f =ᶠ[𝓝[Icc (1 : ℝ) R] s] outletPressure (networkG net)) :
    ∃ M : ℕ, ∀ p : ℝ,
      {s : ℝ | s ∈ Icc (1 : ℝ) R ∧
        outletPressure (networkG net) s = p}.Finite ∧
      {s : ℝ | s ∈ Icc (1 : ℝ) R ∧
        outletPressure (networkG net) s = p}.ncard ≤ M := by
  obtain ⟨f, U, hUopen, hUconn, hsub, hf, heq⟩ :=
    analytic_extension_of_local_extensions one_lt_R (outletPressure (networkG net)) hlocal
  obtain ⟨M, hM⟩ :=
    uniform_network_outletPressure_fiber_bound_of_analytic_extension
      net hbudget hUopen hUconn hsub hf heq
  refine ⟨M, fun p => ⟨?_, hM p⟩⟩
  exact finite_network_outletPressure_levelSet_of_analytic_extension
    net hbudget hUopen hUconn hsub hf heq p

end TransonicReaction

#print axioms TransonicReaction.fiber_ncard_le_critical_ncard_add_two
#print axioms TransonicReaction.uniform_fiber_bound_of_analyticOnNhd
#print axioms TransonicReaction.uniform_outletPressure_fiber_bound_of_analytic_extension
#print axioms TransonicReaction.uniform_network_outletPressure_fiber_bound_of_analytic_extension
#print axioms TransonicReaction.uniform_network_outletPressure_finite_and_bounded_of_local_extensions
