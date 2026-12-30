import Mathlib

/-!
# 闭区间上的局部解析延拓

若每一点都有与原函数在区间内局部一致的解析延拓，则可拼接出一个
在包含整个区间的连通开集上解析的全局函数。
-/

noncomputable section

namespace TransonicReaction

open Set Filter
open scoped Topology

theorem analytic_extension_of_local_extensions {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ)
    (hlocal : ∀ x ∈ Icc a b, ∃ g : ℝ → ℝ,
      AnalyticAt ℝ g x ∧ g =ᶠ[𝓝[Icc a b] x] f) :
    ∃ (g : ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ IsPreconnected U ∧
      Icc a b ⊆ U ∧ AnalyticOnNhd ℝ g U ∧ EqOn g f (Icc a b) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨fL, hL, hLeq⟩ := hlocal a ha
  obtain ⟨fR, hR, hReq⟩ := hlocal b hb
  let g : ℝ → ℝ := fun x => if x < a then fL x else if b < x then fR x else f x
  have heq : EqOn g f (Icc a b) := by
    intro x hx
    simp [g, not_lt_of_ge hx.1, not_lt_of_ge hx.2]
  have hg : ∀ x ∈ Icc a b, AnalyticAt ℝ g x := by
    intro x hx
    by_cases hxa : x = a
    · subst x
      apply hL.congr
      have hnear : ∀ᶠ y in 𝓝 a, y ∈ Icc a b → fL y = f y :=
        eventually_nhdsWithin_iff.mp hLeq
      filter_upwards [hnear, Iio_mem_nhds hab] with y hy hyb
      change y < b at hyb
      by_cases hya : y < a
      · simp [g, hya]
      · have hyI : y ∈ Icc a b := ⟨le_of_not_gt hya, hyb.le⟩
        simp [g, hya, not_lt_of_ge hyb.le, hy hyI]
    · by_cases hxb : x = b
      · subst x
        apply hR.congr
        have hnear : ∀ᶠ y in 𝓝 b, y ∈ Icc a b → fR y = f y :=
          eventually_nhdsWithin_iff.mp hReq
        filter_upwards [hnear, Ioi_mem_nhds hab] with y hy hya
        change a < y at hya
        by_cases hyb : b < y
        · simp [g, not_lt_of_ge hya.le, hyb]
        · have hyI : y ∈ Icc a b := ⟨hya.le, le_of_not_gt hyb⟩
          simp [g, not_lt_of_ge hya.le, hyb, hy hyI]
      · have hax : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
        have hxb' : x < b := lt_of_le_of_ne hx.2 hxb
        obtain ⟨fX, hX, hXeq⟩ := hlocal x hx
        have hmem : Icc a b ∈ 𝓝 x := Icc_mem_nhds hax hxb'
        rw [nhdsWithin_eq_nhds.2 hmem] at hXeq
        apply hX.congr
        filter_upwards [hXeq, hmem] with y hy hyI
        rw [hy, heq hyI]
  let V : Set ℝ := {x | AnalyticAt ℝ g x}
  have hVopen : IsOpen V := isOpen_analyticAt ℝ g
  have hsubV : Icc a b ⊆ V := hg
  let U := connectedComponentIn V a
  have hsubU : Icc a b ⊆ U :=
    isPreconnected_Icc.subset_connectedComponentIn ha hsubV
  refine ⟨g, U, hVopen.connectedComponentIn, isPreconnected_connectedComponentIn,
    hsubU, ?_, heq⟩
  intro x hx
  exact connectedComponentIn_subset V a hx

end TransonicReaction
