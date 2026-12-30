import Mathlib

/-!
# 实解析函数在紧区间上的有限零点

本模块给出“实解析函数在紧区间上的零点有限，除非恒为零”的可复用定理，用于后续
固定网络的有限临界点/有限解数论证。解析性采用 Mathlib 的 `AnalyticOnNhd`：
函数在集合 `U` 的每一点的一个邻域上解析。

主要结果：

* `finite_zeros_of_analyticOnNhd`：若 `f` 在连通集合 `U` 上解析，`Icc a b ⊆ U`，
  且 `f` 不在 `U` 上恒为零，则 `Icc a b` 内的零点集有限。这里 `hUopen` 保留在
  假设中以匹配常用接口；证明本身只需要 `IsPreconnected U`。
* `finite_zeros_of_analyticOnNhd_of_preconnected`：上述结论去掉 `IsOpen U` 的强化版。
* `finite_zeros_Ioo_of_analyticOnNhd`：开区间 `(a,b)` 内零点有限；并给出以
  “开凸集”与“区间内有非零点”为假设的便利推论。
* `isClosed_zeroSet_of_analyticOnNhd`：非零解析函数的零点集在定义域 `U` 内相对闭。
* `eventually_ne_zero_nhdsNE_of_analyticOnNhd`：非零解析函数的零点在 `U` 内孤立：
  每个零点的去心邻域上函数最终非零。
* `finite_criticalPoints_of_analyticOnNhd`：若 `deriv f` 在 `U` 上解析且不恒为零，
  则临界点集 `{x ∈ Icc a b | deriv f x = 0}` 有限；另给出仅假设 `f` 解析的版本
  （此时 `deriv f` 自动解析）。

证明策略：若紧区间内的零点集无限，Bolzano–Weierstrass 型结论
（`Set.Infinite.exists_accPt_of_subset_isCompact`）给出一个定义域内的聚点；
解析函数的零点在该聚点附近频繁出现，由 Mathlib 的恒等定理
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` 推出函数在整个
连通定义域上恒为零，与假设矛盾。

所有结论均经 Lean 4 内核检查，未使用占位证明或额外公理声明。
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TransonicReaction

/-- 解析函数在紧区间上的零点有限，除非它在所在连通集合上恒为零。
假设 `hUopen` 便于直接套用“开集上的解析函数”接口；证明只需要 `IsPreconnected U`。 -/
theorem finite_zeros_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Set.Icc a b ⊆ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hnot : ¬ Set.EqOn f 0 U) :
    {x : ℝ | x ∈ Set.Icc a b ∧ f x = 0}.Finite := by
  have _ := hUopen
  by_contra hfin
  have hSinf : {x : ℝ | x ∈ Set.Icc a b ∧ f x = 0}.Infinite := hfin
  obtain ⟨x, hxIcc, hxacc⟩ :=
    hSinf.exists_accPt_of_subset_isCompact isCompact_Icc (fun y hy => hy.1)
  have hxU : x ∈ U := hsub hxIcc
  have hfreq : ∃ᶠ y in 𝓝[≠] x, f y = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hxacc).mono (fun y hy => hy.2)
  exact hnot (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hUconn hxU hfreq)

/-- 上述有限零点定理的强化形式：不需要定义域是开集，只要求它是预连通集。 -/
theorem finite_zeros_of_analyticOnNhd_of_preconnected
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hUconn : IsPreconnected U)
    (hsub : Set.Icc a b ⊆ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hnot : ¬ Set.EqOn f 0 U) :
    {x : ℝ | x ∈ Set.Icc a b ∧ f x = 0}.Finite := by
  by_contra hfin
  have hSinf : {x : ℝ | x ∈ Set.Icc a b ∧ f x = 0}.Infinite := hfin
  obtain ⟨x, hxIcc, hxacc⟩ :=
    hSinf.exists_accPt_of_subset_isCompact isCompact_Icc (fun y hy => hy.1)
  have hxU : x ∈ U := hsub hxIcc
  have hfreq : ∃ᶠ y in 𝓝[≠] x, f y = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hxacc).mono (fun y hy => hy.2)
  exact hnot (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hUconn hxU hfreq)

/-- 开区间 `(a,b)` 内的零点有限：只需 `f` 在包含 `[a,b]` 的预连通开集上解析且不恒为零。 -/
theorem finite_zeros_Ioo_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Set.Icc a b ⊆ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hnot : ¬ Set.EqOn f 0 U) :
    {x : ℝ | x ∈ Set.Ioo a b ∧ f x = 0}.Finite := by
  have hfin := finite_zeros_of_analyticOnNhd hUopen hUconn hsub hf hnot
  exact hfin.subset (by
    rintro x ⟨hxIoo, hfx⟩
    exact ⟨⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩, hfx⟩)

/-- 包含 `[a,b]` 的开凸集上的解析函数，只要不恒为零，`(a,b)` 内零点有限。 -/
theorem finite_zeros_Ioo_of_analyticOnNhd_of_convex
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (hsub : Set.Icc a b ⊆ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hnot : ¬ Set.EqOn f 0 U) :
    {x : ℝ | x ∈ Set.Ioo a b ∧ f x = 0}.Finite :=
  finite_zeros_Ioo_of_analyticOnNhd hUopen hUconv.isPreconnected hsub hf hnot

/-- 若解析函数在开区间 `(a,b)` 内某点非零，则 `(a,b)` 内零点有限。
这里不需要事先假设函数在整个定义域上不恒为零：由恒等定理，区间内一点非零即推出
定义域上不恒为零。 -/
theorem finite_zeros_Ioo_of_analyticOnNhd_of_ne_zero
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Set.Icc a b ⊆ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hne : ∃ x ∈ Set.Ioo a b, f x ≠ 0) :
    {x : ℝ | x ∈ Set.Ioo a b ∧ f x = 0}.Finite := by
  refine finite_zeros_Ioo_of_analyticOnNhd hUopen hUconn hsub hf ?_
  intro hzero
  rcases hne with ⟨x, hxIoo, hfx⟩
  apply hfx
  exact hzero (hsub ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩)

/-- 同一结论的开凸集版本，只需区间内有非零点。 -/
theorem finite_zeros_Ioo_of_analyticOnNhd_of_convex_of_ne_zero
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (hsub : Set.Icc a b ⊆ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hne : ∃ x ∈ Set.Ioo a b, f x ≠ 0) :
    {x : ℝ | x ∈ Set.Ioo a b ∧ f x = 0}.Finite :=
  finite_zeros_Ioo_of_analyticOnNhd_of_ne_zero hUopen hUconv.isPreconnected hsub hf hne

/-- 解析函数的零点集在定义域内相对闭。这里把定义域视为子类型 `U`，
所以结论是子空间拓扑中的闭性。 -/
theorem isClosed_zeroSet_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ} (hf : AnalyticOnNhd ℝ f U) :
    IsClosed {x : U | f (x : ℝ) = 0} := by
  have hcont : Continuous (U.domRestrict f) := hf.continuousOn.domRestrict
  have hclosed : IsClosed ((U.domRestrict f) ⁻¹' ({0} : Set ℝ)) :=
    isClosed_singleton.preimage hcont
  simpa [Set.domRestrict_eq, Set.preimage, Set.mem_ofPred_eq] using hclosed

/-- 非零解析函数的零点在定义域内孤立：在每个定义域点的去心邻域上函数最终非零。 -/
theorem eventually_ne_zero_nhdsNE_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ}
    (hUconn : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hnot : ¬ Set.EqOn f 0 U)
    {x : ℝ} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
  rcases (hf x hx).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exact absurd (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn hx hzero) hnot
  · exact hne

/-- 非零解析函数的零点集在定义域内是“余离散”的。 -/
theorem eventually_ne_zero_codiscreteWithin_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ}
    (hUconn : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hnot : ¬ Set.EqOn f 0 U) :
    ∀ᶠ x in codiscreteWithin U, f x ≠ 0 :=
  (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hUconn).resolve_left hnot

/-- 解析函数 `f` 的临界点（`deriv f` 的零点）在紧区间内有限，
除非 `deriv f` 在定义域上恒为零。 -/
theorem finite_criticalPoints_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Set.Icc a b ⊆ U)
    (hf : AnalyticOnNhd ℝ (deriv f) U)
    (hnot : ¬ Set.EqOn (deriv f) 0 U) :
    {x : ℝ | x ∈ Set.Icc a b ∧ deriv f x = 0}.Finite :=
  finite_zeros_of_analyticOnNhd hUopen hUconn hsub hf hnot

/-- 只需假设 `f` 在定义域上解析：`deriv f` 自动解析，于是临界点在紧区间内有限，
除非 `deriv f` 在定义域上恒为零（当定义域是开连通集时，这等价于 `f` 在定义域上为常数）。 -/
theorem finite_criticalPoints_of_analyticOnNhd_of_analytic
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Set.Icc a b ⊆ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hnot : ¬ Set.EqOn (deriv f) 0 U) :
    {x : ℝ | x ∈ Set.Icc a b ∧ deriv f x = 0}.Finite :=
  finite_criticalPoints_of_analyticOnNhd hUopen hUconn hsub hf.deriv hnot

/-- 开区间 `(a,b)` 内临界点有限（`f` 解析且 `deriv f` 不恒为零）。 -/
theorem finite_criticalPoints_Ioo_of_analyticOnNhd
    {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsub : Set.Icc a b ⊆ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hnot : ¬ Set.EqOn (deriv f) 0 U) :
    {x : ℝ | x ∈ Set.Ioo a b ∧ deriv f x = 0}.Finite :=
  finite_zeros_Ioo_of_analyticOnNhd hUopen hUconn hsub hf.deriv hnot

end TransonicReaction
