import TransonicVerification.Model.Outlet
import TransonicVerification.Analysis.ODESensitivity

set_option maxHeartbeats 1600000

/-!
# 全局解对初始参数的参数化与变分系数

本模块选择 `[1,R]` 上每个初值参数 `s` 的 `globalVec` 全局解，记为
`globalState g s`，并开始建立它对 `s` 的可微性所需的结构。

目前先完成：
* 全局解的标准选择、存在性和与前出口解的一致性；
* `uSmall` 对 `J` 的偏导数 `u_J = -u/d`；
* 变分系数 `u,d,F,a1` 的定义。

完整的一阶参数可微性在 `Analysis/ODESensitivity.lean` 中证明。
-/

noncomputable section

namespace TransonicReaction

open Real Set MeasureTheory Filter
open scoped Interval Topology NNReal

/-! ### 带值域包含的局部解（Picard–Lindelöf 的一个包装） -/

lemma IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E}
    {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ Metric.closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧
      (∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t) ∧
      (∀ t ∈ Icc tmin tmax, α t ∈ Metric.closedBall x₀ a) := by
  classical
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, ?_, ?_, ?_⟩
  · rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply ODE.hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ ht' => α.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  · intro t ht
    exact α.compProj_mem_closedBall hf.mul_max_le (t := t)

/-! ### 规范全局解 -/

/-- 对 `[1,R]` 内的初值参数 `s`，选择全局截断向量场 `globalVec` 的一个解；
区间外取常值函数作为无害延拓。 -/
noncomputable def globalState (g : ℝ → ℝ) (s : ℝ) : ℝ → ℝ × ℝ :=
  by
    classical
    exact if hs : s ∈ Icc (1 : ℝ) R then
      if hg : HeatBudget g then
        Classical.choose (exists_global_solution hs hg)
      else fun _ => (s, jUp s)
    else fun _ => (s, jUp s)

lemma globalState_eq_choose {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    globalState g s = Classical.choose (exists_global_solution hs hg) := by
  rw [globalState]
  simp only [dif_pos hs, dif_pos hg]

lemma globalState_zero {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    globalState g s 0 = (s, jUp s) := by
  rw [globalState_eq_choose hs hg]
  exact (Classical.choose_spec (exists_global_solution hs hg)).1

lemma globalState_hasDerivWithinAt {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g)
    {τ : ℝ} (hτ : τ ∈ Icc 0 Tmax) :
    HasDerivWithinAt (globalState g s) (globalVec g τ (globalState g s τ))
      (Icc 0 Tmax) τ := by
  rw [globalState_eq_choose hs hg]
  exact (Classical.choose_spec (exists_global_solution hs hg)).2 τ hτ

lemma globalState_continuousOn {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    ContinuousOn (globalState g s) (Icc 0 Tmax) :=
  fun τ hτ => (globalState_hasDerivWithinAt hs hg hτ).continuousWithinAt

/-- 规范全局解对初值参数 `s` 的一致 Lipschitz 界。 -/
lemma globalState_dist_le {g : ℝ → ℝ} {hg : HeatBudget g} {s1 s2 : ℝ}
    (hs1 : s1 ∈ Icc (1 : ℝ) R) (hs2 : s2 ∈ Icc (1 : ℝ) R) :
    ∀ t ∈ Icc 0 Tmax,
      dist (globalState g s1 t) (globalState g s2 t) ≤
        dist ((s1, jUp s1) : ℝ × ℝ) (s2, jUp s2) *
          Real.exp ((globalLip : ℝ) * Tmax) := by
  intro t ht
  have hlip : ∀ τ ∈ Ico (0 : ℝ) Tmax,
      LipschitzOnWith globalLip (globalVec g τ) Set.univ := by
    intro τ hτ
    exact (globalVec_lipschitz hg ⟨hτ.1, le_of_lt hτ.2⟩ rawLip_spec).lipschitzOnWith
  have h := norm_sub_le_of_ODE_lipschitz
    (f := globalVec g) (x := globalState g s1) (y := globalState g s2)
    (K := Set.univ) globalLip (le_of_lt Tmax_pos)
    (globalState_continuousOn hs1 hg) (globalState_continuousOn hs2 hg)
    (fun τ hτ => globalState_hasDerivWithinAt hs1 hg ⟨hτ.1, le_of_lt hτ.2⟩)
    (fun τ hτ => globalState_hasDerivWithinAt hs2 hg ⟨hτ.1, le_of_lt hτ.2⟩)
    hlip (fun _ _ => trivial) (fun _ _ => trivial)
    (by
      rw [globalState_zero hs1 hg, globalState_zero hs2 hg])
  have h1 := h t ht
  have hexp : Real.exp ((globalLip : ℝ) * t) ≤ Real.exp ((globalLip : ℝ) * Tmax) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg globalLip))
  rw [dist_eq_norm]
  calc
    ‖globalState g s1 t - globalState g s2 t‖
        ≤ dist ((s1, jUp s1) : ℝ × ℝ) (s2, jUp s2) *
            Real.exp ((globalLip : ℝ) * t) := h1
    _ ≤ dist ((s1, jUp s1) : ℝ × ℝ) (s2, jUp s2) *
          Real.exp ((globalLip : ℝ) * Tmax) :=
      mul_le_mul_of_nonneg_left hexp dist_nonneg

lemma abs_fst_sub_le_norm (x y : ℝ × ℝ) : |x.1 - y.1| ≤ ‖x - y‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact le_max_left _ _

lemma abs_snd_sub_le_norm (x y : ℝ × ℝ) : |x.2 - y.2| ≤ ‖x - y‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact le_max_right _ _

/-- 在首次到达出口之前，规范全局解与 `exitState` 相等。 -/
lemma globalState_eq_exitState {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    ∀ τ ∈ Icc 0 (exitTime g s), globalState g s τ = exitState g s τ := by
  let T : ℝ := exitTime g s
  have hspec := exitTime_exitState_spec hs hg
  have hTle : T ≤ Tmax := FirstExitSolution.T_le_Tmax hg hspec
  have hT0 : 0 ≤ T := hspec.T_nonneg
  have hcontG : ContinuousOn (globalState g s) (Icc 0 T) :=
    (globalState_continuousOn hs hg).mono
      (fun τ hτ => ⟨hτ.1, le_trans hτ.2 hTle⟩)
  have hcontE : ContinuousOn (exitState g s) (Icc 0 T) := hspec.continuous
  have hlip : ∀ τ ∈ Ico (0 : ℝ) T,
      LipschitzOnWith globalLip (globalVec g τ) Set.univ := by
    intro τ hτ
    have h : LipschitzWith globalLip (globalVec g τ) :=
      globalVec_lipschitz hg ⟨hτ.1, le_trans (le_of_lt hτ.2) hTle⟩ rawLip_spec
    exact h.lipschitzOnWith
  have hG' : ∀ τ ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (globalState g s) (globalVec g τ (globalState g s τ)) (Ici τ) τ := by
    intro τ hτ
    have hτIcc : τ ∈ Icc 0 Tmax :=
      ⟨hτ.1, le_trans (le_of_lt hτ.2) hTle⟩
    have h1 : Icc (0 : ℝ) T ⊆ Icc 0 Tmax :=
      Icc_subset_Icc_right hTle
    have h2 : Icc (0 : ℝ) T ∈ 𝓝[Ici τ] τ := by
      have hmem : Icc τ T ∈ 𝓝[Ici τ] τ :=
        Icc_mem_nhdsGE_of_mem ⟨le_rfl, hτ.2⟩
      refine mem_of_superset hmem ?_
      intro x hx
      exact ⟨le_trans hτ.1 hx.1, hx.2⟩
    have h3 : HasDerivWithinAt (globalState g s)
        (globalVec g τ (globalState g s τ)) (Icc 0 T) τ :=
      (globalState_hasDerivWithinAt hs hg hτIcc).mono h1
    exact h3.mono_of_mem_nhdsWithin h2
  have hE' : ∀ τ ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (exitState g s) (globalVec g τ (exitState g s τ)) (Ici τ) τ := by
    intro τ hτ
    have hτIccT : τ ∈ Icc 0 T := ⟨hτ.1, le_of_lt hτ.2⟩
    have hBounds := postshock_bounds (exitSolution_postshock hs hg) τ hτIccT
    have hJmem := hspec.J_range τ hτIccT
    have hrbox := hspec.r_range τ hτIccT
    have hJle : (exitState g s τ).2 ≤ cSplit := by
      have h1 : (exitState g s τ).2 < (343 / 100 : ℝ) := hBounds.2.1
      have h2 : (343 / 100 : ℝ) < cSplit := by norm_num [cSplit]
      linarith
    have hτTmax : τ ∈ Icc 0 Tmax := ⟨hτ.1, le_trans (le_of_lt hτ.2) hTle⟩
    have hvec := globalVec_eq_odeVec hg hτTmax hrbox hJmem hJle
    by_cases hτ0 : τ = 0
    · subst τ
      have hTpos : 0 < T := hτ.2
      have hode := hspec.ode_zero hTpos
      rw [← hvec] at hode
      exact hode
    · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
      have hode := hspec.ode τ ⟨hτpos, hτ.2⟩
      rw [← hvec] at hode
      exact hode.hasDerivWithinAt
  have hEq := ODE_solution_unique_of_mem_Icc_right
    (v := fun τ z => globalVec g τ z) (s := fun _ => Set.univ) (K := globalLip)
    (a := 0) (b := T) (f := globalState g s) (g := exitState g s)
    hlip hcontG hG' (fun _ _ => trivial) hcontE hE' (fun _ _ => trivial) (by
      rw [globalState_zero hs hg]
      exact hspec.initial.symm)
  intro τ hτ
  exact hEq hτ

/-- 在 `[0,Tmax]` 上满足同一 `globalVec` 方程与初值的解必等于 `globalState`。 -/
lemma eq_globalState_of_globalVec {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g)
    {z : ℝ → ℝ × ℝ} (hz0 : z 0 = (s, jUp s))
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ) :
    ∀ τ ∈ Icc 0 Tmax, z τ = globalState g s τ := by
  have hG0 : globalState g s 0 = (s, jUp s) := globalState_zero hs hg
  have hGd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt (globalState g s) (globalVec g τ (globalState g s τ))
        (Icc 0 Tmax) τ := fun τ hτ => globalState_hasDerivWithinAt hs hg hτ
  have hlip : ∀ τ ∈ Ico (0 : ℝ) Tmax,
      LipschitzOnWith globalLip (globalVec g τ) Set.univ := by
    intro τ hτ
    have h : LipschitzWith globalLip (globalVec g τ) :=
      globalVec_lipschitz hg ⟨hτ.1, le_of_lt hτ.2⟩ rawLip_spec
    exact h.lipschitzOnWith
  have hz' : ∀ τ ∈ Ico (0 : ℝ) Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Ici τ) τ := by
    intro τ hτ
    have hmem : Icc (0 : ℝ) Tmax ∈ 𝓝[Ici τ] τ := by
      have h1 : Icc τ Tmax ∈ 𝓝[Ici τ] τ :=
        Icc_mem_nhdsGE_of_mem ⟨le_rfl, hτ.2⟩
      refine mem_of_superset h1 ?_
      intro x hx
      exact ⟨le_trans hτ.1 hx.1, hx.2⟩
    exact (hzd τ ⟨hτ.1, le_of_lt hτ.2⟩).mono_of_mem_nhdsWithin hmem
  have hG' : ∀ τ ∈ Ico (0 : ℝ) Tmax,
      HasDerivWithinAt (globalState g s)
        (globalVec g τ (globalState g s τ)) (Ici τ) τ := by
    intro τ hτ
    have hmem : Icc (0 : ℝ) Tmax ∈ 𝓝[Ici τ] τ := by
      have h1 : Icc τ Tmax ∈ 𝓝[Ici τ] τ :=
        Icc_mem_nhdsGE_of_mem ⟨le_rfl, hτ.2⟩
      refine mem_of_superset h1 ?_
      intro x hx
      exact ⟨le_trans hτ.1 hx.1, hx.2⟩
    exact (hGd τ ⟨hτ.1, le_of_lt hτ.2⟩).mono_of_mem_nhdsWithin hmem
  have hcontz : ContinuousOn z (Icc 0 Tmax) :=
    fun τ hτ => (hzd τ hτ).continuousWithinAt
  have hcontG : ContinuousOn (globalState g s) (Icc 0 Tmax) :=
    globalState_continuousOn hs hg
  have hEq := ODE_solution_unique_of_mem_Icc_right
    (v := fun τ z => globalVec g τ z) (s := fun _ => Set.univ) (K := globalLip)
    (a := 0) (b := Tmax) (f := z) (g := globalState g s)
    hlip hcontz hz' (fun _ _ => trivial) hcontG hG' (fun _ _ => trivial) (by rw [hz0, hG0])
  exact fun τ hτ => hEq hτ

/-! ### `uSmall` 对 `J` 的偏导数 -/

lemma dDisc_hasDerivAt_J {J H : ℝ} (hrad : 0 < J ^ 2 - 4 * A * b * H) :
    HasDerivAt (fun x : ℝ => dDisc x H) (J / dDisc J H) J := by
  have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 - 4 * A * b * H) (2 * J) J := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * J) J := by
      simpa using (hasDerivAt_pow 2 J)
    simpa using hsq.sub_const (4 * A * b * H)
  have hsqrt := hpoly.sqrt (ne_of_gt hrad)
  have hsqrt' : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - 4 * A * b * H))
      (J / Real.sqrt (J ^ 2 - 4 * A * b * H)) J := by
    convert hsqrt using 1
    have hne : Real.sqrt (J ^ 2 - 4 * A * b * H) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hrad)
    field_simp [hne]
  simpa [dDisc] using hsqrt'

lemma uSmall_hasDerivAt_J {J H : ℝ} (hrad : 0 < J ^ 2 - 4 * A * b * H) :
    HasDerivAt (fun x : ℝ => uSmall x H) (-(uSmall J H / dDisc J H)) J := by
  have hA : A ≠ 0 := by norm_num [A]
  have hd := dDisc_hasDerivAt_J (J := J) (H := H) hrad
  have hnum : HasDerivAt (fun x : ℝ => x - dDisc x H) (1 - J / dDisc J H) J :=
    (hasDerivAt_id J).sub hd
  have hdiv := hnum.div_const (2 * A)
  have hfun : (fun x : ℝ => uSmall x H) =
      fun x : ℝ => (x - dDisc x H) / (2 * A) := by
    ext x
    rfl
  rw [hfun]
  refine hdiv.congr_deriv ?_
  have hdne : dDisc J H ≠ 0 := by
    have hpos : 0 < dDisc J H := Real.sqrt_pos.mpr hrad
    exact ne_of_gt hpos
  unfold uSmall
  field_simp [hA, hdne]
  ring

/-- `uSmallPair` 在 `J,H` 闭盒上是 `C²` 的（用于导数的 Lipschitz 界）。 -/
lemma contDiffOn_uSmallPair_two :
    ContDiffOn ℝ 2 uSmallPair (Jbox ×ˢ Hbox) := by
  intro p hp
  have hJlo : jOne ≤ p.1 := hp.1.1
  have hHhi : p.2 ≤ 49 / 10 := hp.2.2
  have hrad : 0 < p.1 ^ 2 - 4 * A * b * p.2 := by
    have hJ : (33 / 14 : ℝ) ≤ p.1 := by simpa [jOne] using hJlo
    have hH : p.2 ≤ 49 / 10 := hHhi
    have h0 := global_disc_lower
    norm_num [A, b] at h0 ⊢
    nlinarith [hJ, hH, h0]
  have hpoly : ContDiffWithinAt ℝ 2 (fun q : ℝ × ℝ => q.1 ^ 2 - 4 * A * b * q.2)
      (Jbox ×ˢ Hbox) p := by fun_prop
  have hsqrt : ContDiffWithinAt ℝ 2
      (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 - 4 * A * b * q.2))
      (Jbox ×ˢ Hbox) p :=
    hpoly.sqrt (ne_of_gt hrad)
  have hfst : ContDiffWithinAt ℝ 2 (fun q : ℝ × ℝ => q.1) (Jbox ×ˢ Hbox) p := by
    fun_prop
  have hsub : ContDiffWithinAt ℝ 2
      (fun q : ℝ × ℝ => q.1 - Real.sqrt (q.1 ^ 2 - 4 * A * b * q.2))
      (Jbox ×ˢ Hbox) p := hfst.sub hsqrt
  have hdiv := hsub.div_const (2 * A)
  convert hdiv using 1
  ext q
  simp [uSmallPair, uSmall, dDisc]

/-- 用于导数的统一扩大的 `(J,H)` 盒。 -/
def Jbig : Set ℝ := Icc (jOne - 1 / 10) (cSplit + 1 / 10)
def Hbig : Set ℝ := Icc (4 : ℝ) 5

lemma radicand_pos_big {J H : ℝ} (hJ : J ∈ Jbig) (hH : H ∈ Hbig) :
    0 < J ^ 2 - 4 * A * b * H := by
  have hJlo : (79 / 35 : ℝ) ≤ J := by
    have h1 : jOne - 1 / 10 ≤ J := hJ.1
    norm_num [jOne] at h1 ⊢
    linarith
  have hHhi : H ≤ 5 := hH.2
  have hquad : 0 ≤ (J - 79 / 35) * (J - 79 / 35) := mul_self_nonneg _
  have hJsq : (79 / 35 : ℝ) ^ 2 ≤ J ^ 2 := by nlinarith [hJlo, hquad]
  have hA' : A = 6 / 7 := by norm_num [A]
  have hb' : b = 2 / 7 := by norm_num [b]
  rw [hA', hb']
  norm_num
  nlinarith [hJsq, hHhi]

lemma contDiffOn_uSmallPair_two_big :
    ContDiffOn ℝ 2 uSmallPair (Jbig ×ˢ Hbig) := by
  intro p hp
  have hrad : 0 < p.1 ^ 2 - 4 * A * b * p.2 := radicand_pos_big hp.1 hp.2
  have hpoly : ContDiffWithinAt ℝ 2 (fun q : ℝ × ℝ => q.1 ^ 2 - 4 * A * b * q.2)
      (Jbig ×ˢ Hbig) p := by fun_prop
  have hsqrt : ContDiffWithinAt ℝ 2
      (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 - 4 * A * b * q.2))
      (Jbig ×ˢ Hbig) p :=
    hpoly.sqrt (ne_of_gt hrad)
  have hfst : ContDiffWithinAt ℝ 2 (fun q : ℝ × ℝ => q.1) (Jbig ×ˢ Hbig) p := by
    fun_prop
  have hsub : ContDiffWithinAt ℝ 2
      (fun q : ℝ × ℝ => q.1 - Real.sqrt (q.1 ^ 2 - 4 * A * b * q.2))
      (Jbig ×ˢ Hbig) p := hfst.sub hsqrt
  have hdiv := hsub.div_const (2 * A)
  convert hdiv using 1
  ext q
  simp [uSmallPair, uSmall, dDisc]

/-- 三维开盒，用于 `rawVec3` 的 `C²` 与导数 Lipschitz 估计。 -/
def flowDomain3 : Set (ℝ × ℝ × ℝ) :=
  Ioo (1 / 4 : ℝ) 3 ×ˢ
    (Ioo (jOne - 1 / 20) (cSplit + 1 / 20) ×ˢ Ioo (43 / 10 : ℝ) 5)

lemma isOpen_flowDomain3 : IsOpen flowDomain3 := by
  unfold flowDomain3
  exact isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

lemma convex_flowDomain3 : Convex ℝ flowDomain3 := by
  unfold flowDomain3
  exact (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))

lemma mem_Jbig_of_mem_flowDomain3 {p : ℝ × ℝ × ℝ} (hp : p ∈ flowDomain3) :
    p.2.1 ∈ Jbig := by
  have h1 : jOne - 1 / 20 ≤ p.2.1 := le_of_lt hp.2.1.1
  have h2 : p.2.1 ≤ cSplit + 1 / 20 := le_of_lt hp.2.1.2
  exact ⟨by linarith [h1], by linarith [h2]⟩

lemma mem_Hbig_of_mem_flowDomain3 {p : ℝ × ℝ × ℝ} (hp : p ∈ flowDomain3) :
    p.2.2 ∈ Hbig := by
  have h1 : (43 / 10 : ℝ) ≤ p.2.2 := le_of_lt hp.2.2.1
  have h2 : p.2.2 ≤ 5 := le_of_lt hp.2.2.2
  exact ⟨by linarith, h2⟩

lemma contDiffOn_rawVec3_two : ContDiffOn ℝ 2 rawVec3 flowDomain3 := by
  intro p hp
  have hpair : ContDiffWithinAt ℝ 2 (fun q : ℝ × ℝ × ℝ => (q.2.1, q.2.2))
      flowDomain3 p := by fun_prop
  have hbase : ContDiffWithinAt ℝ 2 uSmallPair (Jbig ×ˢ Hbig) (p.2.1, p.2.2) :=
    contDiffOn_uSmallPair_two_big (p.2.1, p.2.2)
      ⟨mem_Jbig_of_mem_flowDomain3 hp, mem_Hbig_of_mem_flowDomain3 hp⟩
  have hu : ContDiffWithinAt ℝ 2 (fun q : ℝ × ℝ × ℝ => uSmall q.2.1 q.2.2)
      flowDomain3 p := by
    have hcomp := hbase.comp p hpair (by
      intro q hq
      exact ⟨mem_Jbig_of_mem_flowDomain3 hq, mem_Hbig_of_mem_flowDomain3 hq⟩)
    simpa [Function.comp_def, uSmallPair] using hcomp
  have hr : ContDiffWithinAt ℝ 2 (fun q : ℝ × ℝ × ℝ => q.1) flowDomain3 p := by
    fun_prop
  have hJ : ContDiffWithinAt ℝ 2 (fun q : ℝ × ℝ × ℝ => q.2.1) flowDomain3 p := by
    fun_prop
  have htwo : ContDiffWithinAt ℝ 2 (fun _ : ℝ × ℝ × ℝ => (2 : ℝ)) flowDomain3 p :=
    contDiffWithinAt_const
  have hprod : ContDiffWithinAt ℝ 2
      (fun q : ℝ × ℝ × ℝ =>
        2 * uSmall q.2.1 q.2.2 * (q.2.1 - uSmall q.2.1 q.2.2)) flowDomain3 p :=
    (htwo.mul hu).mul (hJ.sub hu)
  have hquot : ContDiffWithinAt ℝ 2
      (fun q : ℝ × ℝ × ℝ =>
        2 * uSmall q.2.1 q.2.2 * (q.2.1 - uSmall q.2.1 q.2.2) / q.1) flowDomain3 p :=
    hprod.div hr (by linarith [hp.1.1])
  have hpairuv : ContDiffWithinAt ℝ 2
      (fun q : ℝ × ℝ × ℝ =>
        (uSmall q.2.1 q.2.2,
          2 * uSmall q.2.1 q.2.2 * (q.2.1 - uSmall q.2.1 q.2.2) / q.1))
      flowDomain3 p := hu.prodMk hquot
  have hraw : rawVec3 = (fun q : ℝ × ℝ × ℝ =>
      (uSmall q.2.1 q.2.2,
        2 * uSmall q.2.1 q.2.2 * (q.2.1 - uSmall q.2.1 q.2.2) / q.1)) := by
    funext q
    rfl
  rw [hraw]
  exact hpairuv

/-- 固定 `H` 时 Jacobian 的第一分量（`r` 方向为 0）。 -/
def flowJacFst (r J H : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  -((uSmall J H / dDisc J H) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- 固定 `H` 时 Jacobian 的第二分量。 -/
def flowJacSnd (r J H : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (-(2 * uSmall J H * (J - uSmall J H) / r ^ 2)) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((2 / r) * (uSmall J H * (1 + uSmall J H / dDisc J H)
        - uSmall J H * (J - uSmall J H) / dDisc J H)) •
      ContinuousLinearMap.snd ℝ ℝ ℝ

/-- 固定 `H` 时 `(r,J) ↦ (u, 2u(J-u)/r)` 的 Jacobian（连续线性映射）。 -/
def flowJac (r J H : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (flowJacFst r J H).prod (flowJacSnd r J H)

lemma rawVec2_hasFDerivAt {r J H : ℝ} (hr : 0 < r)
    (hrad : 0 < J ^ 2 - 4 * A * b * H) :
    HasFDerivAt (fun z : ℝ × ℝ => rawVec3 (z.1, z.2, H)) (flowJac r J H) (r, J) := by
  let U' : (ℝ × ℝ) →L[ℝ] ℝ :=
    -((uSmall J H / dDisc J H) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hJ : HasFDerivAt (fun z : ℝ × ℝ => z.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, J) := hasFDerivAt_snd
  have hU : HasFDerivAt (fun z : ℝ × ℝ => uSmall z.2 H) U' (r, J) := by
    have hder := (uSmall_hasDerivAt_J (J := J) (H := H) hrad).comp_hasFDerivAt
      (r, J) hJ
    simpa [U', Function.comp_def] using hder
  have hW : HasFDerivAt (fun z : ℝ × ℝ => z.2 - uSmall z.2 H)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - U') (r, J) := hJ.sub hU
  have hprod := hU.mul hW
  let N' : (ℝ × ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • (uSmall J H • (ContinuousLinearMap.snd ℝ ℝ ℝ - U') +
      (J - uSmall J H) • U')
  have hN : HasFDerivAt (fun z : ℝ × ℝ => 2 * (uSmall z.2 H * (z.2 - uSmall z.2 H)))
      N' (r, J) := by
    have h2 := hprod.const_mul (2 : ℝ)
    simpa [N', mul_assoc, Pi.mul_apply, smul_add, smul_smul] using h2
  let Dinv : (ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.toSpanSingleton ℝ (-(r ^ 2)⁻¹) ∘SL
      ContinuousLinearMap.fst ℝ ℝ ℝ
  have hinv : HasFDerivAt (fun z : ℝ × ℝ => (z.1)⁻¹) Dinv (r, J) := by
    have h0 := (hasFDerivAt_inv (𝕜 := ℝ) (x := r) hr.ne').comp (r, J) hasFDerivAt_fst
    simpa [Dinv, Function.comp_def] using h0
  have hV := hN.mul hinv
  have hV' : HasFDerivAt (fun z : ℝ × ℝ =>
      2 * uSmall z.2 H * (z.2 - uSmall z.2 H) / z.1) (flowJacSnd r J H) (r, J) := by
    have hEqfun : (fun z : ℝ × ℝ => 2 * uSmall z.2 H * (z.2 - uSmall z.2 H) / z.1)
        = (fun z : ℝ × ℝ => 2 * (uSmall z.2 H * (z.2 - uSmall z.2 H))) *
            (fun z : ℝ × ℝ => (z.1)⁻¹) := by
      ext z
      simp [Pi.mul_apply, div_eq_mul_inv, mul_assoc]
    have hraw : HasFDerivAt
        ((fun z : ℝ × ℝ => 2 * (uSmall z.2 H * (z.2 - uSmall z.2 H))) *
          (fun z : ℝ × ℝ => (z.1)⁻¹))
        ((2 * (uSmall J H * (J - uSmall J H))) • Dinv + r⁻¹ • N') (r, J) := by
      simpa using hV
    have hCLM : (2 * (uSmall J H * (J - uSmall J H))) • Dinv + r⁻¹ • N' =
        flowJacSnd r J H := by
      apply ContinuousLinearMap.ext
      intro v
      simp [flowJacSnd, N', Dinv, U', ContinuousLinearMap.toSpanSingleton]
      field_simp [ne_of_gt hr]
      ring
    rw [hEqfun, ← hCLM]
    exact hraw
  have hpair := hU.prodMk hV'
  simpa [rawVec3, flowJac, flowJacFst, flowJacSnd, U'] using hpair

/-- 把 `(r,J)` 嵌入 `(r,J,H)` 空间（第三坐标取 0）。 -/
def embedFirstTwo : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))

/-- `rawVec3` 对前两个变量（固定 `H`）的偏导数 Jacobian。 -/
def partialJac3 (p : ℝ × ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (fderiv ℝ rawVec3 p).comp embedFirstTwo

lemma contDiffOn_partialJac3 : ContDiffOn ℝ 1 partialJac3 flowDomain3 := by
  have hQ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => fderiv ℝ rawVec3 p) flowDomain3 :=
    contDiffOn_rawVec3_two.fderiv_of_isOpen isOpen_flowDomain3 (by norm_num)
  let T : ((ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ)).flip embedFirstTwo
  have hT : ContDiff ℝ 1 T := T.contDiff
  have hcomp := hT.comp_contDiffOn hQ
  refine hcomp.congr ?_
  intro p hp
  simp [partialJac3, T, Function.comp_def]

lemma partialJac3_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ flowDomain3) :
    partialJac3 p = flowJac p.1 p.2.1 p.2.2 := by
  have hr : 0 < p.1 := by linarith [hp.1.1]
  have hrad : 0 < p.2.1 ^ 2 - 4 * A * b * p.2.2 :=
    radicand_pos_big (mem_Jbig_of_mem_flowDomain3 hp) (mem_Hbig_of_mem_flowDomain3 hp)
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => rawVec3 (z.1, z.2, p.2.2))
      (flowJac p.1 p.2.1 p.2.2) (p.1, p.2.1) :=
    rawVec2_hasFDerivAt hr hrad
  have hd : HasFDerivAt rawVec3 (fderiv ℝ rawVec3 p) p := by
    have hdiff : DifferentiableAt ℝ rawVec3 p :=
      (contDiffOn_rawVec3_two.contDiffAt (isOpen_flowDomain3.mem_nhds hp)).differentiableAt
        (by norm_num)
    exact hdiff.hasFDerivAt
  have hinl : HasFDerivAt (fun z : ℝ × ℝ => (z.1, z.2, p.2.2))
      embedFirstTwo (p.1, p.2.1) := by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (p.1, p.2.1) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (p.1, p.2.1) := hasFDerivAt_snd
    have h3 : HasFDerivAt (fun _ : ℝ × ℝ => p.2.2)
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) (p.1, p.2.1) := hasFDerivAt_const _ _
    have hall := h1.prodMk (h2.prodMk h3)
    simpa [embedFirstTwo, ContinuousLinearMap.prod] using hall
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => rawVec3 (z.1, z.2, p.2.2))
      (partialJac3 p) (p.1, p.2.1) := by
    simpa [partialJac3, Function.comp_def] using hd.comp (p.1, p.2.1) hinl
  exact h2.fderiv.symm.trans h1.fderiv

/-- 轨迹实际使用的闭盒 `(r,J,H)`。 -/
def flowBox3K : Set (ℝ × ℝ × ℝ) :=
  Icc (1 / 2 : ℝ) 2 ×ˢ (Icc jOne cSplit ×ˢ Hbox)

lemma convex_flowBox3K : Convex ℝ flowBox3K := by
  unfold flowBox3K
  exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

lemma isCompact_flowBox3K : IsCompact flowBox3K := by
  unfold flowBox3K
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma flowBox3K_subset_flowDomain3 : flowBox3K ⊆ flowDomain3 := by
  intro p hp
  have h1 : (1 / 2 : ℝ) ≤ p.1 := hp.1.1
  have h2 : p.1 ≤ 2 := hp.1.2
  have h3 : jOne ≤ p.2.1 := hp.2.1.1
  have h4 : p.2.1 ≤ cSplit := hp.2.1.2
  have h5 : (9 / 2 : ℝ) ≤ p.2.2 := hp.2.2.1
  have h6 : p.2.2 ≤ 49 / 10 := hp.2.2.2
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith [h3], by linarith [h4]⟩,
    ⟨by linarith [h5], by linarith [h6]⟩⟩

lemma flowJac_bounds :
    ∃ M : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      (∀ p ∈ flowBox3K, ‖partialJac3 p‖ ≤ (M : ℝ)) ∧
      (∀ p ∈ flowBox3K, ∀ q ∈ flowBox3K,
        ‖partialJac3 p - partialJac3 q‖ ≤ L * ‖p - q‖) := by
  have hmono : ContDiffOn ℝ 1 partialJac3 flowBox3K :=
    contDiffOn_partialJac3.mono flowBox3K_subset_flowDomain3
  obtain ⟨Knn, hKnn⟩ := hmono.exists_lipschitzOnWith one_ne_zero
    convex_flowBox3K isCompact_flowBox3K
  have hcont : ContinuousOn partialJac3 flowBox3K := hmono.continuousOn
  obtain ⟨C, hC⟩ := isCompact_flowBox3K.exists_bound_of_continuousOn hcont
  refine ⟨NNReal.mk (max C 0) (le_max_right _ _), (Knn : ℝ), Knn.coe_nonneg, ?_, ?_⟩
  · intro p hp
    simp only [NNReal.coe_mk]
    exact le_trans (hC p hp) (le_max_left _ _)
  · intro p hp q hq
    have h := hKnn.dist_le_mul p hp q hq
    simpa [dist_eq_norm] using h

/-- `flowJacSnd` 的 `J` 系数化为论文中的 `2bu²/(rd)`。 -/
lemma jacSnd_coeff {r J H : ℝ} (hr : 0 < r)
    (hrad : 0 < J ^ 2 - 4 * A * b * H) :
    (2 / r) * (uSmall J H * (1 + uSmall J H / dDisc J H)
        - uSmall J H * (J - uSmall J H) / dDisc J H)
      = 2 * b * (uSmall J H) ^ 2 / (r * dDisc J H) := by
  have hdne : dDisc J H ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad)
  have hlin : dDisc J H + 2 * uSmall J H - J = b * uSmall J H := by
    have hd := d_eq_J_sub_two_mul_A_u J H
    have h1A := one_sub_A
    have h1A' : 2 * (1 - A) = b := by linarith [h1A]
    calc
      dDisc J H + 2 * uSmall J H - J
          = 2 * (1 - A) * uSmall J H := by
              rw [show dDisc J H = J - 2 * A * uSmall J H from hd.symm]
              ring
      _ = b * uSmall J H := by rw [h1A']
  have hfun : (2 / r) * (uSmall J H * (1 + uSmall J H / dDisc J H)
        - uSmall J H * (J - uSmall J H) / dDisc J H)
      = (2 * uSmall J H / (r * dDisc J H)) *
          (dDisc J H + 2 * uSmall J H - J) := by
    field_simp [ne_of_gt hr, hdne]
    ring
  rw [hfun, hlin]
  field_simp [ne_of_gt hr, hdne]

/-- `flowJac` 作用在任意变分向量 `(η,B)` 上的显式公式。 -/
lemma flowJac_apply_formula {r J H η B : ℝ} (hr : 0 < r)
    (hrad : 0 < J ^ 2 - 4 * A * b * H) :
    flowJac r J H (η, B) =
      (-(uSmall J H / dDisc J H) * B,
        (2 * b * (uSmall J H) ^ 2 / (r * dDisc J H)) * B
          - (2 * uSmall J H * (J - uSmall J H) / r ^ 2) * η) := by
  have hcoeff := jacSnd_coeff (r := r) (J := J) (H := H) hr hrad
  simp [flowJac, flowJacFst, flowJacSnd, hcoeff]
  ring

lemma radicand_pos_of_mem_Jbox {J H : ℝ} (hJ : J ∈ Jbox) (hH : H ∈ Hbox) :
    0 < J ^ 2 - 4 * A * b * H := by
  have hJlo : (33 / 14 : ℝ) ≤ J := by simpa [jOne] using hJ.1
  have hHhi : H ≤ 49 / 10 := hH.2
  have h0 := global_disc_lower
  have hsq : 0 ≤ (J - 33 / 14) * (J - 33 / 14) := mul_self_nonneg _
  have hJsq : (33 / 14 : ℝ) ^ 2 ≤ J ^ 2 := by nlinarith [hJlo, hsq]
  have hcoef : 0 ≤ 4 * A * b := by norm_num [A, b]
  have hHbound : 4 * A * b * H ≤ 4 * A * b * (49 / 10) :=
    mul_le_mul_of_nonneg_left hHhi hcoef
  nlinarith [h0, hJsq, hHbound]

lemma odeVec_hasFDerivAt {g : ℝ → ℝ} {t r J : ℝ} (hr : 0 < r)
    (hrad : 0 < J ^ 2 - 4 * A * b * (Hfun g t)) :
    HasFDerivAt (odeVec g t) (flowJac r J (Hfun g t)) (r, J) := by
  have h := rawVec2_hasFDerivAt (H := Hfun g t) (r := r) (J := J) hr hrad
  have hfun : (fun z : ℝ × ℝ => rawVec3 (z.1, z.2, Hfun g t)) = odeVec g t := by
    funext z
    simp [odeVec, rawVec3]
  rwa [hfun] at h

lemma odeVec_continuousOn_fixed {g : ℝ → ℝ} (hg : HeatBudget g)
    {r J : ℝ} (hJ : J ∈ Jbox) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc 0 Tmax) :
    ContinuousOn (fun t => odeVec g t (r, J)) (Icc a b) := by
  have hHcont : ContinuousOn (fun t => Hfun g t) (Icc a b) :=
    (Hfun_continuousOn hg (le_of_lt Tmax_pos)).mono hsub
  have hpair : ContinuousOn (fun t => (J, Hfun g t)) (Icc a b) :=
    continuousOn_const.prodMk hHcont
  have hu : ContinuousOn (fun t => uSmall J (Hfun g t)) (Icc a b) := by
    have hcomp := (contDiffOn_uSmallPair.continuousOn).comp hpair
      (fun t ht => ⟨hJ, Hfun_bounds hg (hsub ht).1⟩)
    simpa [Function.comp_def, uSmallPair] using hcomp
  have h2 : ContinuousOn
      (fun t => 2 * uSmall J (Hfun g t) * (J - uSmall J (Hfun g t)) / r) (Icc a b) := by
    have h1 : ContinuousOn (fun t => 2 * uSmall J (Hfun g t)) (Icc a b) :=
      continuousOn_const.mul hu
    have h3 : ContinuousOn (fun t => J - uSmall J (Hfun g t)) (Icc a b) :=
      continuousOn_const.sub hu
    exact (h1.mul h3).div_const r
  have hpair' : ContinuousOn
      (fun t => (uSmall J (Hfun g t),
        2 * uSmall J (Hfun g t) * (J - uSmall J (Hfun g t)) / r)) (Icc a b) :=
    hu.prodMk h2
  simpa [odeVec] using hpair'

lemma odeVec_norm_le_of_box {g : ℝ → ℝ} {t r J : ℝ}
    (hr : 1 ≤ r) (hJ : jOne ≤ J) (hJc : J ≤ cSplit)
    (hH : Hfun g t ∈ Hbox) :
    ‖odeVec g t (r, J)‖ ≤ 100 := by
  let u : ℝ := uSmall J (Hfun g t)
  have hJbox : J ∈ Jbox :=
    ⟨hJ, le_trans hJc (by norm_num [cSplit, jHi])⟩
  have hub := uSmall_bounds_ext hJbox hH
  have hu0 : 0 < u := lt_trans (by norm_num) hub.1
  have hu2 : u < 2 := hub.2
  have hj : (33 / 14 : ℝ) ≤ J := by simpa [jOne] using hJ
  have hJu : 0 ≤ J - u := by linarith [hj, hub.2]
  have hrpos : 0 < r := by linarith
  have hfirst : |u| ≤ 100 := by
    rw [abs_of_pos hu0]
    linarith
  have hsecond : |2 * u * (J - u) / r| ≤ 100 := by
    have hnonneg : 0 ≤ 2 * u * (J - u) / r := by positivity
    rw [abs_of_nonneg hnonneg, div_le_iff₀ hrpos]
    have h1 : 2 * u * (J - u) ≤ 2 * 2 * J := by nlinarith [hu2, hu0, hJu, hJ]
    have hcs : 4 * cSplit < 100 := by norm_num [cSplit]
    nlinarith [h1, hJc, hr, hcs]
  change ‖(u, 2 * u * (J - u) / r)‖ ≤ 100
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le hfirst hsecond

lemma globalVec_eventuallyEq_odeVec {g : ℝ → ℝ} (hg : HeatBudget g)
    {t : ℝ} (ht : t ∈ Icc 0 Tmax) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (1 : ℝ) R ×ˢ Ioo jOne cSplit) :
    (globalVec g t) =ᶠ[𝓝 z] (odeVec g t) := by
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz] with w hw
  have hcsj : cSplit ≤ jHi := by norm_num [cSplit, jHi]
  have hwJbox : w.2 ∈ Jbox :=
    ⟨le_of_lt hw.2.1, le_trans (le_of_lt hw.2.2) hcsj⟩
  exact globalVec_eq_odeVec hg ht
    ⟨le_of_lt hw.1.1, le_of_lt hw.1.2⟩ hwJbox (le_of_lt hw.2.2)

lemma globalVec_fderiv_eq_flowJac {g : ℝ → ℝ} (hg : HeatBudget g)
    {t : ℝ} (ht : t ∈ Icc 0 Tmax) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (1 : ℝ) R ×ˢ Ioo jOne cSplit) :
    fderiv ℝ (globalVec g t) z = flowJac z.1 z.2 (Hfun g t) := by
  have hzJbox : z.2 ∈ Jbox :=
    ⟨le_of_lt hz.2.1, le_trans (le_of_lt hz.2.2) (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
  have hH : Hfun g t ∈ Hbox := Hfun_bounds hg ht.1
  have hrad : 0 < z.2 ^ 2 - 4 * A * b * (Hfun g t) :=
    radicand_pos_of_mem_Jbox hzJbox hH
  have hode : HasFDerivAt (odeVec g t) (flowJac z.1 z.2 (Hfun g t)) z :=
    odeVec_hasFDerivAt (by linarith [hz.1.1]) hrad
  have hglob : HasFDerivAt (globalVec g t) (flowJac z.1 z.2 (Hfun g t)) z :=
    hode.congr_of_eventuallyEq (globalVec_eventuallyEq_odeVec hg ht hz)
  exact hglob.fderiv

/-! ### 变分系数（按轨道定义） -/

/-- 沿 `globalState g s` 的速度 `u`。 -/
def flowU (g : ℝ → ℝ) (s τ : ℝ) : ℝ :=
  uSmall (globalState g s τ).2 (Hfun g τ)

/-- 沿轨道的判别式 `d`。 -/
def flowD (g : ℝ → ℝ) (s τ : ℝ) : ℝ :=
  dDisc (globalState g s τ).2 (Hfun g τ)

/-- 沿轨道的 `W=J-u`。 -/
def flowW (g : ℝ → ℝ) (s τ : ℝ) : ℝ :=
  (globalState g s τ).2 - flowU g s τ

/-- 沿轨道的 `F=2W/r`。 -/
def flowF (g : ℝ → ℝ) (s τ : ℝ) : ℝ :=
  2 * flowW g s τ / (globalState g s τ).1

/-- 论文中的 `a₁ = F_J - F/d = 2bu/(rd)`。 -/
def flowA1 (g : ℝ → ℝ) (s τ : ℝ) : ℝ :=
  2 * b * flowU g s τ / ((globalState g s τ).1 * flowD g s τ)

/-! ### 参数可微性（接入一般引理） -/

/-- 对 `s0∈(1,R)` 与 `0<T<exitTime g s0`，规范全局解关于初值参数 `s`
在 `[0,T]` 上一致可微，变分轨道解线性化方程。 -/
theorem globalState_param_deriv {g : ℝ → ℝ} {s0 T : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T ∈ Ioo (0 : ℝ) (exitTime g s0)) :
    ∃ y : ℝ → ℝ × ℝ,
      y 0 = (1, deriv jUp s0) ∧
      ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt (fun s => globalState g s t) (y t) s0) ∧
      (∀ t ∈ Ioo (0 : ℝ) T,
        HasDerivAt y
          (flowJac (globalState g s0 t).1 (globalState g s0 t).2 (Hfun g t) (y t)) t) ∧
      (∀ ε > 0, ∃ r > 0, ∀ h : ℝ, h ≠ 0 → |h| < r →
        ∀ t ∈ Icc 0 T,
          ‖h⁻¹ • (globalState g (s0 + h) t - globalState g s0 t) - y t‖ < ε) := by
  classical
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hRval : R = 5 / 4 := rfl
  have hcSplitVal : cSplit = 73 / 20 := rfl
  have hjOneVal : jOne = 33 / 14 := rfl
  have hTpos : 0 < T := hT.1
  have hTleT0 : T ≤ exitTime g s0 := le_of_lt hT.2
  have hTleTmax : T ≤ Tmax :=
    le_trans hTleT0 (FirstExitSolution.T_le_Tmax hg (exitTime_exitState_spec hs0Icc hg))
  let φ : ℝ → ℝ × ℝ := fun s => (s, jUp s)
  have hjup : HasDerivAt jUp (deriv jUp s0) s0 := by
    have h := jUp_hasDerivAt hs0
    exact h.congr_deriv h.deriv.symm
  have hφ : HasDerivAt φ (1, deriv jUp s0) s0 := by
    have h := (hasDerivAt_id s0).prodMk hjup
    simpa [φ] using h
  obtain ⟨C0, hC0pos, δ0, hδ0pos, hφbound⟩ := exists_norm_sub_le_of_hasDerivAt hφ
  let r0 : ℝ := (globalState g s0 T).1
  let J0 : ℝ := (globalState g s0 T).2
  have hEqT : globalState g s0 T = exitState g s0 T :=
    globalState_eq_exitState hs0Icc hg T ⟨le_of_lt hTpos, hTleT0⟩
  have hr0R : r0 < R := by
    have h := exitState_r_before hs0Icc hg (le_of_lt hTpos) hT.2
    have hEqr : r0 = (exitState g s0 T).1 := by
      dsimp [r0]
      rw [hEqT]
    rwa [hEqr]
  have hJ0c : J0 < cSplit := by
    have hb := (postshock_bounds (exitSolution_postshock hs0Icc hg) T
      ⟨le_of_lt hTpos, hTleT0⟩).2.1
    have hEqJ : J0 = (exitState g s0 T).2 := by
      dsimp [J0]
      rw [hEqT]
    have h343 : (343 / 100 : ℝ) < cSplit := by norm_num [cSplit]
    rw [hEqJ]
    linarith
  have hJup_gt : jOne < jUp s0 := by
    have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
    have h2 : s0 ∈ Icc (1 : ℝ) R := hs0Icc
    have hlt := jUp_strictMonoOn h1 h2 hs0.1
    rwa [jUp_one] at hlt
  let mr : ℝ := (R - r0) / 2
  let mJ : ℝ := (cSplit - J0) / 2
  let mj : ℝ := (jUp s0 - jOne) / 2
  have hmr : 0 < mr := by dsimp [mr]; linarith
  have hmJ : 0 < mJ := by dsimp [mJ]; linarith
  have hmj : 0 < mj := by dsimp [mj]; linarith
  let B0 : ℝ := C0 * Real.exp ((globalLip : ℝ) * Tmax)
  have hB0pos : 0 < B0 := mul_pos hC0pos (Real.exp_pos _)
  let marg : ℝ := min mr (min mJ mj)
  have hmarg : 0 < marg := lt_min hmr (lt_min hmJ hmj)
  let δs : ℝ := min (min ((s0 - 1) / 2) ((R - s0) / 2))
    (min δ0 (marg / (B0 + 1)))
  have hδspos : 0 < δs := by
    dsimp [δs]
    refine lt_min (lt_min ?_ ?_) (lt_min hδ0pos (div_pos hmarg (by positivity)))
    · linarith [hs0.1]
    · linarith [hs0.2]
  have hδs_1 : δs ≤ (s0 - 1) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδs_R : δs ≤ (R - s0) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδs_δ0 : δs ≤ δ0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδs_m : δs ≤ marg / (B0 + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hδs_lt_m : B0 * δs < marg := by
    have h1 : B0 * δs ≤ B0 * (marg / (B0 + 1)) := by gcongr
    have h2 : B0 * (marg / (B0 + 1)) < marg := by
      have hB1 : 0 < B0 + 1 := by positivity
      have hEq : B0 * (marg / (B0 + 1)) = marg * (B0 / (B0 + 1)) := by
        field_simp [ne_of_gt hB1]
      rw [hEq]
      have hratio : B0 / (B0 + 1) < 1 := by
        rw [div_lt_one hB1]
        linarith [hB0pos]
      calc
        marg * (B0 / (B0 + 1)) < marg * 1 := by gcongr
        _ = marg := by ring
    linarith
  have hexp_ge : 1 ≤ Real.exp ((globalLip : ℝ) * Tmax) := by
    have hx : 0 ≤ (globalLip : ℝ) * Tmax :=
      mul_nonneg (NNReal.coe_nonneg globalLip) (le_of_lt Tmax_pos)
    linarith [Real.add_one_le_exp ((globalLip : ℝ) * Tmax)]
  have hC0_le_B0 : C0 ≤ B0 := by
    dsimp [B0]
    simpa using mul_le_mul_of_nonneg_left hexp_ge hC0pos.le
  have h_mem_Ioo : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), s ∈ Ioo (1 : ℝ) R := by
    intro s hs
    have hhlt : |s - s0| < δs := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have h1 : |s - s0| < (s0 - 1) / 2 := lt_of_lt_of_le hhlt hδs_1
    have h2 : |s - s0| < (R - s0) / 2 := lt_of_lt_of_le hhlt hδs_R
    have hlow : s > (s0 + 1) / 2 := by
      have := (abs_lt.mp h1).1
      linarith
    have hhigh : s < (R + s0) / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    constructor <;> linarith [hs0.1, hs0.2]
  let rlo : ℝ := (s0 + 1) / 2
  let rhi : ℝ := (R + r0) / 2
  let Jlo : ℝ := (jOne + jUp s0) / 2
  let Jhi : ℝ := (cSplit + J0) / 2
  let K : Set (ℝ × ℝ) := Icc rlo rhi ×ˢ Icc Jlo Jhi
  have hKconvex : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  have hxK : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), ∀ t ∈ Icc 0 T, globalState g s t ∈ K := by
    intro s hs t ht
    have hsIoo : s ∈ Ioo (1 : ℝ) R := h_mem_Ioo s hs
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    have hhlt : |s - s0| < δs := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hhδ0 : |s - s0| < δ0 := lt_of_lt_of_le hhlt hδs_δ0
    have hinit_phi : ‖φ s - φ s0‖ ≤ C0 * |s - s0| := by
      by_cases hzero : s = s0
      · subst s
        simp
      · have hne : s - s0 ≠ 0 := sub_ne_zero.mpr hzero
        have hb := hφbound (s - s0) hne hhδ0
        have hss : s0 + (s - s0) = s := by ring
        rwa [hss] at hb
    have hdist_init : dist ((s, jUp s) : ℝ × ℝ) ((s0, jUp s0) : ℝ × ℝ) ≤
        C0 * |s - s0| := by
      simpa [dist_eq_norm, φ] using hinit_phi
    have hBlt : B0 * |s - s0| < marg := by
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hhlt) hB0pos.le) hδs_lt_m
    have hglob : ∀ τ ∈ Icc 0 Tmax,
        ‖globalState g s τ - globalState g s0 τ‖ ≤ B0 * |s - s0| := by
      intro τ hτ
      have hG := globalState_dist_le (g := g) (hg := hg) hsIcc hs0Icc τ hτ
      have hG' : dist (globalState g s τ) (globalState g s0 τ) ≤
          (C0 * |s - s0|) * Real.exp ((globalLip : ℝ) * Tmax) :=
        le_trans hG (mul_le_mul_of_nonneg_right hdist_init (le_of_lt (Real.exp_pos _)))
      have hG'' : dist (globalState g s τ) (globalState g s0 τ) ≤ B0 * |s - s0| := by
        simpa [B0, mul_assoc, mul_left_comm, mul_comm] using hG'
      rwa [dist_eq_norm] at hG''
    have htmax : t ∈ Icc 0 Tmax := ⟨ht.1, le_trans ht.2 hTleTmax⟩
    have hTmaxmem : T ∈ Icc 0 Tmax := ⟨le_of_lt hTpos, hTleTmax⟩
    have hmonoR : MonotoneOn (fun τ => (globalState g s τ).1) (Icc 0 Tmax) :=
      globalSol_r_monotone hg (fun τ hτ => globalState_hasDerivWithinAt hsIcc hg hτ)
        (globalState_zero hsIcc hg) hsIcc
    have hmonoJ : MonotoneOn (fun τ => (globalState g s τ).2) (Icc 0 Tmax) :=
      globalSol_J_monotone hg (fun τ hτ => globalState_hasDerivWithinAt hsIcc hg hτ)
    have hgrowth := globalSol_r_growth hg
      (fun τ hτ => globalState_hasDerivWithinAt hsIcc hg hτ)
      (globalState_zero hsIcc hg) hsIcc
    have hrlo : rlo ≤ (globalState g s t).1 := by
      have hgrow := hgrowth t htmax
      have hs_gt : rlo < s := by
        have h1 := (abs_lt.mp (lt_of_lt_of_le hhlt hδs_1)).1
        dsimp [rlo]
        linarith
      linarith [ht.1]
    have hrhi : (globalState g s t).1 ≤ rhi := by
      have hmono := hmonoR htmax hTmaxmem ht.2
      have hcoordT : |(globalState g s T).1 - r0| ≤ B0 * |s - s0| := by
        have h1 := hglob T hTmaxmem
        have h2 := abs_fst_sub_le_norm (globalState g s T) (globalState g s0 T)
        exact le_trans h2 h1
      have hle : (globalState g s T).1 ≤ r0 + B0 * |s - s0| := by
        have hleabs := le_abs_self ((globalState g s T).1 - r0)
        linarith
      have hmarg_le : marg ≤ mr := min_le_left _ _
      have hlt : B0 * |s - s0| < mr := lt_of_lt_of_le hBlt hmarg_le
      have hle' : (globalState g s T).1 ≤ r0 + mr := by linarith
      have hrhi_eq : (R + r0) / 2 = r0 + mr := by dsimp [mr]; ring
      dsimp [rhi]
      linarith [hmono, hle']
    have hJlo : Jlo ≤ (globalState g s t).2 := by
      have hmono := hmonoJ (show (0 : ℝ) ∈ Icc 0 Tmax from ⟨le_rfl, le_of_lt Tmax_pos⟩)
        htmax ht.1
      have hJ0eq : (globalState g s 0).2 = jUp s := by
        rw [globalState_zero hsIcc hg]
      have hjupdiff : |jUp s - jUp s0| ≤ C0 * |s - s0| := by
        have h2 := abs_snd_sub_le_norm (φ s) (φ s0)
        simpa [φ] using le_trans h2 hinit_phi
      have hltC : C0 * |s - s0| < marg :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC0_le_B0 (abs_nonneg _)) hBlt
      have hmarg_le : marg ≤ mj := le_trans (min_le_right _ _) (min_le_right _ _)
      have hltmj : |jUp s - jUp s0| < mj := lt_of_le_of_lt hjupdiff (lt_of_lt_of_le hltC hmarg_le)
      have hgt : Jlo < jUp s := by
        have h1 := (abs_lt.mp hltmj).1
        have hJlo_eq : Jlo = jUp s0 - mj := by dsimp [Jlo, mj]; ring
        linarith
      have hmono' : jUp s ≤ (globalState g s t).2 := by simpa [hJ0eq] using hmono
      exact le_trans (le_of_lt hgt) hmono'
    have hJhi : (globalState g s t).2 ≤ Jhi := by
      have hmono := hmonoJ htmax hTmaxmem ht.2
      have hcoordT : |(globalState g s T).2 - J0| ≤ B0 * |s - s0| := by
        have h1 := hglob T hTmaxmem
        have h2 := abs_snd_sub_le_norm (globalState g s T) (globalState g s0 T)
        exact le_trans h2 h1
      have hle : (globalState g s T).2 ≤ J0 + B0 * |s - s0| := by
        have hleabs := le_abs_self ((globalState g s T).2 - J0)
        linarith
      have hmarg_le : marg ≤ mJ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hlt : B0 * |s - s0| < mJ := lt_of_lt_of_le hBlt hmarg_le
      have hle' : (globalState g s T).2 ≤ J0 + mJ := by linarith
      have hmono' : (globalState g s t).2 ≤ (globalState g s T).2 := by simpa using hmono
      have hJhi_eq : (cSplit + J0) / 2 = J0 + mJ := by dsimp [mJ]; ring
      dsimp [Jhi]
      linarith [hmono', hle', hJhi_eq]
    exact ⟨⟨hrlo, hrhi⟩, ⟨hJlo, hJhi⟩⟩
  have hx0 : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), globalState g s 0 = φ s := by
    intro s hs
    have hsIoo := h_mem_Ioo s hs
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    simpa [φ] using globalState_zero hsIcc hg
  have hxsol : ∀ s ∈ Ioo (s0 - δs) (s0 + δs), ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (globalState g s) (globalVec g t (globalState g s t)) (Icc 0 T) t := by
    intro s hs t ht
    have hsIoo := h_mem_Ioo s hs
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    have h1 := globalState_hasDerivWithinAt hsIcc hg ⟨ht.1, le_trans ht.2 hTleTmax⟩
    exact h1.mono (Icc_subset_Icc_right hTleTmax)
  -- K 包含在开光滑区域中
  have hKO : ∀ z ∈ K, z ∈ Ioo (1 : ℝ) R ×ˢ Ioo jOne cSplit := by
    intro z hz
    have hzr1 : rlo ≤ z.1 := hz.1.1
    have hzr2 : z.1 ≤ rhi := hz.1.2
    have hzJ1 : Jlo ≤ z.2 := hz.2.1
    have hzJ2 : z.2 ≤ Jhi := hz.2.2
    have hrlo_gt : (1 : ℝ) < rlo := by dsimp [rlo]; linarith [hs0.1]
    have hrhi_lt : rhi < R := by dsimp [rhi]; linarith
    have hJlo_gt : jOne < Jlo := by dsimp [Jlo]; linarith
    have hJhi_lt : Jhi < cSplit := by dsimp [Jhi]; linarith
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hK3 : ∀ z ∈ K, ∀ t ∈ Icc 0 T,
      (z.1, z.2, Hfun g t) ∈ flowBox3K := by
    intro z hz t ht
    have hzr1 : rlo ≤ z.1 := hz.1.1
    have hzr2 : z.1 ≤ rhi := hz.1.2
    have hzJ1 : Jlo ≤ z.2 := hz.2.1
    have hzJ2 : z.2 ≤ Jhi := hz.2.2
    have hrlo_le1 : (1 / 2 : ℝ) ≤ rlo := by dsimp [rlo]; linarith [hs0.1]
    have hrhi_le2 : rhi ≤ 2 := by
      dsimp [rhi]
      have hR2 : R < 2 := by norm_num [R]
      linarith [hr0R, hR2]
    have hJlo_ge : jOne ≤ Jlo := by dsimp [Jlo]; linarith [hJup_gt]
    have hJhi_le : Jhi ≤ cSplit := by dsimp [Jhi]; linarith [hJ0c]
    have hH : Hfun g t ∈ Hbox := Hfun_bounds hg ht.1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hH⟩
  obtain ⟨M, L, hL, hMbound, hLipJac⟩ := flowJac_bounds
  have hdiff : ∀ t ∈ Icc 0 T, ∀ z ∈ K, DifferentiableAt ℝ (globalVec g t) z := by
    intro t ht z hz
    have htmax : t ∈ Icc 0 Tmax := ⟨ht.1, le_trans ht.2 hTleTmax⟩
    have hzO := hKO z hz
    have hzJbox : z.2 ∈ Jbox :=
      ⟨le_of_lt hzO.2.1,
        le_trans (le_of_lt hzO.2.2) (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
    have hH : Hfun g t ∈ Hbox := Hfun_bounds hg ht.1
    have hrad := radicand_pos_of_mem_Jbox hzJbox hH
    have hode := odeVec_hasFDerivAt (g := g) (t := t) (r := z.1) (J := z.2)
      (by linarith [hzO.1.1]) hrad
    have hglob := hode.congr_of_eventuallyEq (globalVec_eventuallyEq_odeVec hg htmax hzO)
    exact hglob.differentiableAt
  have hAbound : ∀ t ∈ Icc 0 T, ∀ z ∈ K,
      ‖fderiv ℝ (globalVec g t) z‖ ≤ (M : ℝ) := by
    intro t ht z hz
    have htmax : t ∈ Icc 0 Tmax := ⟨ht.1, le_trans ht.2 hTleTmax⟩
    have hzO := hKO z hz
    have hfd := globalVec_fderiv_eq_flowJac hg htmax hzO
    have hpK3 := hK3 z hz t ht
    have hor : (z.1, z.2, Hfun g t) ∈ flowDomain3 := flowBox3K_subset_flowDomain3 hpK3
    have hp := partialJac3_eq hor
    rw [hfd]
    have : flowJac z.1 z.2 (Hfun g t) = partialJac3 (z.1, z.2, Hfun g t) := hp.symm
    rw [this]
    exact hMbound _ hpK3
  have hAlip : ∀ t ∈ Icc 0 T, ∀ z ∈ K, ∀ w ∈ K,
      ‖fderiv ℝ (globalVec g t) z - fderiv ℝ (globalVec g t) w‖ ≤ L * ‖z - w‖ := by
    intro t ht z hz w hw
    have htmax : t ∈ Icc 0 Tmax := ⟨ht.1, le_trans ht.2 hTleTmax⟩
    have hzO := hKO z hz
    have hwO := hKO w hw
    have hfdz := globalVec_fderiv_eq_flowJac hg htmax hzO
    have hfdw := globalVec_fderiv_eq_flowJac hg htmax hwO
    have hpK3 := hK3 z hz t ht
    have hqK3 := hK3 w hw t ht
    have hp := partialJac3_eq (flowBox3K_subset_flowDomain3 hpK3)
    have hq := partialJac3_eq (flowBox3K_subset_flowDomain3 hqK3)
    rw [hfdz, hfdw, ← hp, ← hq]
    have h := hLipJac (z.1, z.2, Hfun g t) hpK3 (w.1, w.2, Hfun g t) hqK3
    have hzw : ‖z - w‖ = max |z.1 - w.1| |z.2 - w.2| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    simpa [hzw] using h
  obtain ⟨y, hy0, hycont, hysderiv, hyode, hyunif⟩ :=
    exists_uniform_variational_derivative
      (f := globalVec g) (x := fun s t => globalState g s t)
      (φ := φ) (v0 := (1, deriv jUp s0)) (s0 := s0) (T := T) (δ := δs) (K := K)
      M L hL hδspos (le_of_lt hTpos) hKconvex hx0 hxsol hxK hφ hdiff hAbound hAlip
  refine ⟨y, hy0, hycont, hysderiv, ?_, ?_⟩
  · intro t ht
    have h := hyode t ht
    have htmax : t ∈ Icc 0 Tmax := ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hTleTmax⟩
    have hxtK : globalState g s0 t ∈ K :=
      hxK s0 (show s0 ∈ Ioo (s0 - δs) (s0 + δs) from
        ⟨by linarith [hδspos], by linarith [hδspos]⟩)
        t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have htO := hKO _ hxtK
    rw [globalVec_fderiv_eq_flowJac hg htmax htO] at h
    exact h
  · intro ε hε
    obtain ⟨r, hrpos, hbound⟩ := hyunif ε hε
    exact ⟨r, hrpos, fun h hh hhr t ht => (hbound h hh hhr).2 t ht⟩

/-! ### 变分轨道的分量 -/

/-- 固定 `s0` 后，`r` 对 `s` 的导数。 -/
noncomputable def paramEta (g : ℝ → ℝ) (s0 t : ℝ) : ℝ :=
  deriv (fun s => (globalState g s t).1) s0

/-- 固定 `s0` 后，`J` 对 `s` 的导数。 -/
noncomputable def paramB (g : ℝ → ℝ) (s0 t : ℝ) : ℝ :=
  deriv (fun s => (globalState g s t).2) s0

lemma exitTime_pos_of_mem_Ioo {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) : 0 < exitTime g s0 :=
  exitTime_pos_of_lt ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩ hg hs0.2

lemma exists_T_between_exit {g : ℝ → ℝ} {s0 t : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 ≤ t) (ht : t < exitTime g s0) :
    ∃ T, T ∈ Ioo (0 : ℝ) (exitTime g s0) ∧ t < T := by
  have hpos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  refine ⟨(t + exitTime g s0) / 2, ⟨by linarith, by linarith⟩, by linarith⟩

lemma globalState_hasDerivAt_fst {g : ℝ → ℝ} {s0 t : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 ≤ t) (ht : t < exitTime g s0) :
    HasDerivAt (fun s => (globalState g s t).1) (paramEta g s0 t) s0 := by
  obtain ⟨T, hTmem, htT⟩ := exists_T_between_exit hs0 hg ht0 ht
  obtain ⟨y, hy0, hycont, hys, hyode, hyunif⟩ := globalState_param_deriv hs0 hg hTmem
  have hder := hys t ⟨ht0, le_of_lt htT⟩
  have hfst : HasDerivAt (fun s => (globalState g s t).1) (y t).1 s0 := by
    simpa using hder.hasFDerivAt.fst.hasDerivAt
  have heta : paramEta g s0 t = (y t).1 := by
    dsimp [paramEta]
    exact hfst.deriv
  rwa [heta]

lemma globalState_hasDerivAt_snd {g : ℝ → ℝ} {s0 t : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 ≤ t) (ht : t < exitTime g s0) :
    HasDerivAt (fun s => (globalState g s t).2) (paramB g s0 t) s0 := by
  obtain ⟨T, hTmem, htT⟩ := exists_T_between_exit hs0 hg ht0 ht
  obtain ⟨y, hy0, hycont, hys, hyode, hyunif⟩ := globalState_param_deriv hs0 hg hTmem
  have hder := hys t ⟨ht0, le_of_lt htT⟩
  have hsnd : HasDerivAt (fun s => (globalState g s t).2) (y t).2 s0 := by
    simpa using hder.hasFDerivAt.snd.hasDerivAt
  have hB : paramB g s0 t = (y t).2 := by
    dsimp [paramB]
    exact hsnd.deriv
  rwa [hB]

lemma paramEta_zero {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    paramEta g s0 0 = 1 := by
  have hpos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  let T : ℝ := exitTime g s0 / 2
  have hTpos : 0 < T := by dsimp [T]; linarith
  have hTlt : T < exitTime g s0 := by dsimp [T]; linarith
  obtain ⟨y, hy0, hycont, hys, hyode, hyunif⟩ :=
    globalState_param_deriv hs0 hg (T := T) ⟨hTpos, hTlt⟩
  have hder := hys 0 ⟨le_rfl, le_of_lt hTpos⟩
  have hfst : HasDerivAt (fun s => (globalState g s 0).1) (y 0).1 s0 := by
    simpa using hder.hasFDerivAt.fst.hasDerivAt
  have heta : paramEta g s0 0 = (y 0).1 := by
    dsimp [paramEta]
    exact hfst.deriv
  rw [heta, hy0]

lemma paramB_zero {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    paramB g s0 0 = deriv jUp s0 := by
  have hpos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  let T : ℝ := exitTime g s0 / 2
  have hTpos : 0 < T := by dsimp [T]; linarith
  have hTlt : T < exitTime g s0 := by dsimp [T]; linarith
  obtain ⟨y, hy0, hycont, hys, hyode, hyunif⟩ :=
    globalState_param_deriv hs0 hg (T := T) ⟨hTpos, hTlt⟩
  have hder := hys 0 ⟨le_rfl, le_of_lt hTpos⟩
  have hsnd : HasDerivAt (fun s => (globalState g s 0).2) (y 0).2 s0 := by
    simpa using hder.hasFDerivAt.snd.hasDerivAt
  have hB : paramB g s0 0 = (y 0).2 := by
    dsimp [paramB]
    exact hsnd.deriv
  rw [hB, hy0]

lemma param_pair_hasDerivAt {g : ℝ → ℝ} {s0 t : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 < t) (ht : t < exitTime g s0) :
    HasDerivAt (fun u => (paramEta g s0 u, paramB g s0 u))
      (flowJac (globalState g s0 t).1 (globalState g s0 t).2 (Hfun g t)
        (paramEta g s0 t, paramB g s0 t)) t := by
  obtain ⟨T, hTmem, htT⟩ := exists_T_between_exit hs0 hg (le_of_lt ht0) ht
  obtain ⟨y, hy0, hycont, hys, hyode, hyunif⟩ := globalState_param_deriv hs0 hg hTmem
  have heq_fun : (fun u => (paramEta g s0 u, paramB g s0 u)) =ᶠ[𝓝 t] y := by
    have hmem : Ioo (0 : ℝ) T ∈ 𝓝 t := Ioo_mem_nhds ht0 htT
    filter_upwards [hmem] with u hu
    have hder := hys u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have hfst : HasDerivAt (fun s => (globalState g s u).1) (y u).1 s0 := by
      simpa using hder.hasFDerivAt.fst.hasDerivAt
    have hsnd : HasDerivAt (fun s => (globalState g s u).2) (y u).2 s0 := by
      simpa using hder.hasFDerivAt.snd.hasDerivAt
    have heta : paramEta g s0 u = (y u).1 := by
      dsimp [paramEta]
      exact hfst.deriv
    have hB : paramB g s0 u = (y u).2 := by
      dsimp [paramB]
      exact hsnd.deriv
    exact Prod.ext heta hB
  have hpair_eq_t : y t = (paramEta g s0 t, paramB g s0 t) :=
    (heq_fun.self_of_nhds).symm
  have hode := hyode t ⟨ht0, htT⟩
  have hpair := hode.congr_of_eventuallyEq heq_fun
  rwa [hpair_eq_t] at hpair

lemma paramEta_hasDerivAt {g : ℝ → ℝ} {s0 t : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 < t) (ht : t < exitTime g s0) :
    HasDerivAt (paramEta g s0)
      (-(flowU g s0 t / flowD g s0 t) * paramB g s0 t) t := by
  have hp := param_pair_hasDerivAt hs0 hg ht0 ht
  have hfst := hp.hasFDerivAt.fst.hasDerivAt
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have htTmax : t ∈ Icc 0 Tmax := ⟨le_of_lt ht0,
    le_trans (le_of_lt ht) (FirstExitSolution.T_le_Tmax hg (exitTime_exitState_spec hs0Icc hg))⟩
  have hJbox := globalSol_J_mem_Jbox hg (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
    (globalState_zero hs0Icc hg) hs0Icc t htTmax
  have hH : Hfun g t ∈ Hbox := Hfun_bounds hg (le_of_lt ht0)
  have hrad := radicand_pos_of_mem_Jbox hJbox hH
  have hr : 0 < (globalState g s0 t).1 := by
    have h := globalSol_r_ge_one hg (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
      (globalState_zero hs0Icc hg) hs0Icc t htTmax
    linarith
  have hform := flowJac_apply_formula (r := (globalState g s0 t).1)
    (J := (globalState g s0 t).2) (H := Hfun g t)
    (η := paramEta g s0 t) (B := paramB g s0 t) hr hrad
  convert hfst using 1
  rw [hform]
  simp [flowU, flowD]

lemma paramB_hasDerivAt {g : ℝ → ℝ} {s0 t : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 < t) (ht : t < exitTime g s0) :
    HasDerivAt (paramB g s0)
      (flowU g s0 t * flowA1 g s0 t * paramB g s0 t
        - flowU g s0 t * flowF g s0 t * paramEta g s0 t /
            (globalState g s0 t).1) t := by
  have hp := param_pair_hasDerivAt hs0 hg ht0 ht
  have hsnd := hp.hasFDerivAt.snd.hasDerivAt
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have htTmax : t ∈ Icc 0 Tmax := ⟨le_of_lt ht0,
    le_trans (le_of_lt ht) (FirstExitSolution.T_le_Tmax hg (exitTime_exitState_spec hs0Icc hg))⟩
  have hJbox := globalSol_J_mem_Jbox hg (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
    (globalState_zero hs0Icc hg) hs0Icc t htTmax
  have hH : Hfun g t ∈ Hbox := Hfun_bounds hg (le_of_lt ht0)
  have hrad := radicand_pos_of_mem_Jbox hJbox hH
  have hr : 0 < (globalState g s0 t).1 := by
    have h := globalSol_r_ge_one hg (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
      (globalState_zero hs0Icc hg) hs0Icc t htTmax
    linarith
  have hform := flowJac_apply_formula (r := (globalState g s0 t).1)
    (J := (globalState g s0 t).2) (H := Hfun g t)
    (η := paramEta g s0 t) (B := paramB g s0 t) hr hrad
  convert hsnd using 1
  rw [hform]
  simp [flowU, flowD, flowW, flowF, flowA1]
  ring

/-- 全局解的 `r` 分量在 `[a,b]` 上至少以速率 `1/3` 增长。 -/
lemma globalSol_r_gap {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s a b : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax, HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R)
    (ha : 0 ≤ a) (hb : b ≤ Tmax) (hab : a ≤ b) :
    (1 / 3 : ℝ) * (b - a) ≤ (z b).1 - (z a).1 := by
  have hcont : ContinuousOn (fun τ => (z τ).1) (Icc a b) :=
    (continuousOn_of_globalSol hzd).fst.mono
      (fun τ hτ => ⟨le_trans ha hτ.1, le_trans hτ.2 hb⟩)
  have hdiff : DifferentiableOn ℝ (fun τ => (z τ).1) (interior (Icc a b)) := by
    intro τ hτ
    rw [interior_Icc] at hτ
    have hτmax : τ ∈ Ioo 0 Tmax :=
      ⟨lt_of_le_of_lt ha hτ.1, lt_of_lt_of_le hτ.2 hb⟩
    exact (globalSol_r_deriv hg hzd hz0 hs hτmax).differentiableAt.differentiableWithinAt
  have hge : ∀ τ ∈ interior (Icc a b),
      (1 / 3 : ℝ) ≤ deriv (fun τ => (z τ).1) τ := by
    intro τ hτ
    rw [interior_Icc] at hτ
    have hτmax : τ ∈ Ioo 0 Tmax :=
      ⟨lt_of_le_of_lt ha hτ.1, lt_of_lt_of_le hτ.2 hb⟩
    rw [(globalSol_r_deriv hg hzd hz0 hs hτmax).deriv]
    exact globalSol_r_deriv_ge hg hzd hz0 hs hτmax
  have hmain := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff hge
  simpa using hmain a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

/-- 出口时刻处的变分 `η`（由 `t ↑ exitTime` 的左极限定义）。 -/
noncomputable def exitEta (g : ℝ → ℝ) (s0 : ℝ) : ℝ :=
  limUnder (𝓝[<] (exitTime g s0)) (paramEta g s0)

/-- 出口时刻处的变分 `B`（左极限定义）。 -/
noncomputable def exitB (g : ℝ → ℝ) (s0 : ℝ) : ℝ :=
  limUnder (𝓝[<] (exitTime g s0)) (paramB g s0)

theorem exitTime_hasDerivAt {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    HasDerivAt (exitTime g) (-(exitEta g s0) / flowU g s0 (exitTime g s0)) s0 := by
  classical
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hRval : R = 5 / 4 := rfl
  let T0 : ℝ := exitTime g s0
  have hT0pos : 0 < T0 := exitTime_pos_of_mem_Ioo hs0 hg
  have hT0ltTmax : T0 < Tmax := by
    have hle := FirstExitSolution.T_div_three_le hg (exitTime_exitState_spec hs0Icc hg)
    have hTmaxVal : Tmax = 3 / 4 := rfl
    rw [hTmaxVal]
    have hT0le : T0 ≤ 3 * (R - s0) := by linarith [hle]
    linarith [hT0le, hs0.1, hRval]
  let xstar : ℝ × ℝ := globalState g s0 T0
  have hspec0 := exitTime_exitState_spec hs0Icc hg
  have hEqStar : xstar = exitState g s0 T0 := by
    dsimp [xstar, T0]
    exact globalState_eq_exitState hs0Icc hg (exitTime g s0) ⟨le_of_lt hT0pos, le_rfl⟩
  have hxstar_r : xstar.1 = R := by
    rw [hEqStar]
    exact hspec0.r_exit
  have hJstar_gt : jOne < xstar.2 := by
    have hmono := globalSol_J_monotone hg
      (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
    have hT0mem : T0 ∈ Icc 0 Tmax := ⟨le_of_lt hT0pos, le_of_lt hT0ltTmax⟩
    have h0mem : (0 : ℝ) ∈ Icc 0 Tmax := ⟨le_rfl, le_of_lt Tmax_pos⟩
    have hle := hmono h0mem hT0mem (le_of_lt hT0pos)
    have h0eq : (globalState g s0 0).2 = jUp s0 := by rw [globalState_zero hs0Icc hg]
    have hle' : jUp s0 ≤ xstar.2 := by simpa [xstar, T0, h0eq] using hle
    have hJup_gt : jOne < jUp s0 := by
      have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
      have hlt := jUp_strictMonoOn h1 hs0Icc hs0.1
      rwa [jUp_one] at hlt
    linarith
  have hJstar_c : xstar.2 < cSplit := by
    have hb := (postshock_bounds (exitSolution_postshock hs0Icc hg) T0
      ⟨le_of_lt hT0pos, le_rfl⟩).2.1
    have h2 : xstar.2 = (exitState g s0 T0).2 := by rw [hEqStar]
    have h343 : (343 / 100 : ℝ) < cSplit := by norm_num [cSplit]
    rw [h2]
    linarith
  let a : ℝ := min (1 / 4) (min ((xstar.2 - jOne) / 2) ((cSplit - xstar.2) / 2))
  have hapos : 0 < a := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have ha_le_q : a ≤ 1 / 4 := min_le_left _ _
  have ha_le_Jlo : a ≤ (xstar.2 - jOne) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ha_le_Jhi : a ≤ (cSplit - xstar.2) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let aN : ℝ≥0 := NNReal.mk a hapos.le
  let rN : ℝ≥0 := NNReal.mk (a / 2) (by linarith [hapos])
  let LN : ℝ≥0 := NNReal.mk 100 (by norm_num)
  let E : ℝ := min (a / 200) ((Tmax - T0) / 2)
  have hEpos : 0 < E := lt_min (by positivity) (by linarith [hT0ltTmax])
  have hE_le_a : 100 * E ≤ a / 2 := by
    have hE : E ≤ a / 200 := min_le_left _ _
    linarith
  have hE_le_Tmax : E ≤ (Tmax - T0) / 2 := min_le_right _ _
  let δ : ℝ := min (min (E / 4) (T0 / 2)) (a / 400)
  have hδpos : 0 < δ := by
    dsimp [δ]
    refine lt_min (lt_min ?_ ?_) ?_
    · linarith [hEpos]
    · linarith [hT0pos]
    · positivity
  have hδ_E4 : δ ≤ E / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_T02 : δ ≤ T0 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_a400 : δ ≤ a / 400 := min_le_right _ _
  let t0 : ℝ := T0 - δ
  have ht0pos : 0 < t0 := by dsimp [t0]; linarith
  have ht0_lt_T0 : t0 < T0 := by dsimp [t0]; linarith [hδpos]
  have hT0_lt_t0E : T0 < t0 + E := by dsimp [t0]; linarith
  have ht0E_le_Tmax : t0 + E ≤ Tmax := by
    dsimp [t0]
    linarith [hδpos, hE_le_Tmax]
  have hT0_sub_t0 : T0 - t0 = δ := by dsimp [t0]; ring
  have hsubIcc : Icc t0 (t0 + E) ⊆ Icc 0 Tmax := by
    intro t ht
    exact ⟨le_trans (le_of_lt ht0pos) ht.1, le_trans ht.2 ht0E_le_Tmax⟩
  have ht0_Icc_Tmax : t0 ∈ Icc 0 Tmax :=
    ⟨le_of_lt ht0pos, le_trans (le_of_lt ht0_lt_T0) (le_of_lt hT0ltTmax)⟩
  have hT0_Icc_Tmax : T0 ∈ Icc 0 Tmax := ⟨le_of_lt hT0pos, le_of_lt hT0ltTmax⟩
  have hball_box : ∀ z ∈ Metric.closedBall xstar a,
      z.1 ∈ Icc (1 : ℝ) 2 ∧ z.2 ∈ Icc jOne cSplit := by
    intro z hz
    have hzn : ‖z - xstar‖ ≤ a := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hcr : |z.1 - xstar.1| ≤ a := le_trans (abs_fst_sub_le_norm z xstar) hzn
    have hcJ : |z.2 - xstar.2| ≤ a := le_trans (abs_snd_sub_le_norm z xstar) hzn
    have h1 := abs_le.mp hcr
    have h2 := abs_le.mp hcJ
    have hxr : xstar.1 = R := hxstar_r
    constructor
    · constructor <;> linarith [h1.1, h1.2, hRval, ha_le_q]
    · constructor <;> linarith [h2.1, h2.2, ha_le_Jlo, ha_le_Jhi]
  obtain ⟨M, L, hL, hMbound, hLipJac⟩ := flowJac_bounds
  have hballM : ∀ t ∈ Icc t0 (t0 + E), ∀ y ∈ Metric.closedBall xstar a,
      ‖fderiv ℝ (odeVec g t) y‖ ≤ (M : ℝ) := by
    intro t ht y hy
    have htmax := hsubIcc ht
    have hybox := hball_box y hy
    have hyJbox : y.2 ∈ Jbox :=
      ⟨hybox.2.1, le_trans hybox.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
    have hH : Hfun g t ∈ Hbox := Hfun_bounds hg htmax.1
    have hrad := radicand_pos_of_mem_Jbox hyJbox hH
    have hode := odeVec_hasFDerivAt (g := g) (t := t) (r := y.1) (J := y.2)
      (by linarith [hybox.1.1]) hrad
    rw [hode.fderiv]
    have hpK3 : (y.1, y.2, Hfun g t) ∈ flowBox3K := by
      refine ⟨⟨by linarith [hybox.1.1], by linarith [hybox.1.2]⟩,
        ⟨hybox.2.1, hybox.2.2⟩, hH⟩
    have hp := partialJac3_eq (flowBox3K_subset_flowDomain3 hpK3)
    rw [show flowJac y.1 y.2 (Hfun g t) = partialJac3 (y.1, y.2, Hfun g t) from hp.symm]
    exact hMbound _ hpK3
  have hPL : IsPicardLindelof (fun t z => odeVec g t z)
      (⟨t0, le_rfl, by linarith [hEpos]⟩ : Icc t0 (t0 + E)) xstar aN rN LN M := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      have htIcc : t ∈ Icc t0 (t0 + E) := ht
      have hball_eq : Metric.closedBall xstar (aN : ℝ) = Metric.closedBall xstar a := by
        simp [aN]
      rw [hball_eq]
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      have hdiff : ∀ y ∈ Metric.closedBall xstar a, DifferentiableAt ℝ (odeVec g t) y := by
        intro y hy
        have hybox := hball_box y hy
        have hyJbox : y.2 ∈ Jbox :=
          ⟨hybox.2.1, le_trans hybox.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
        have hH : Hfun g t ∈ Hbox := Hfun_bounds hg (hsubIcc htIcc).1
        have hrad := radicand_pos_of_mem_Jbox hyJbox hH
        exact (odeVec_hasFDerivAt (by linarith [hybox.1.1]) hrad).differentiableAt
      have hbound : ∀ y ∈ Metric.closedBall xstar a,
          ‖fderiv ℝ (odeVec g t) y‖ ≤ (M : ℝ) :=
        fun y hy => hballM t htIcc y hy
      have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
        (convex_closedBall xstar a) hw hz
      simpa [dist_eq_norm] using hmean
    · intro x hx
      have hx' : x ∈ Metric.closedBall xstar a := by simpa [aN] using hx
      have hxbox := hball_box x hx'
      have hxJbox : x.2 ∈ Jbox :=
        ⟨hxbox.2.1, le_trans hxbox.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
      exact odeVec_continuousOn_fixed hg hxJbox hsubIcc
    · intro t ht x hx
      have htmax := hsubIcc ht
      have hx' : x ∈ Metric.closedBall xstar a := by simpa [aN] using hx
      have hxbox := hball_box x hx'
      have hH : Hfun g t ∈ Hbox := Hfun_bounds hg htmax.1
      have h := odeVec_norm_le_of_box (g := g) (t := t) (r := x.1) (J := x.2)
        (by linarith [hxbox.1.1]) hxbox.2.1 hxbox.2.2 hH
      simpa [LN] using h
    · have hmax : max ((t0 + E) - t0) (t0 - t0) = E := by
        rw [show (t0 + E) - t0 = E by ring, show t0 - t0 = 0 by ring,
          max_eq_left (le_of_lt hEpos)]
      rw [hmax]
      have hle : rN ≤ aN := by
        rw [← NNReal.coe_le_coe]
        simp [aN, rN]
        linarith [hapos]
      have hrhs : ((aN - rN : ℝ≥0) : ℝ) = a / 2 := by
        rw [NNReal.coe_sub hle]
        simp [aN, rN]
        ring
      rw [← NNReal.coe_sub hle, hrhs]
      simpa [LN] using hE_le_a
  have hφloc : HasDerivAt (fun s => globalState g s t0)
      (paramEta g s0 t0, paramB g s0 t0) s0 := by
    have h1 := globalState_hasDerivAt_fst hs0 hg (le_of_lt ht0pos) ht0_lt_T0
    have h2 := globalState_hasDerivAt_snd hs0 hg (le_of_lt ht0pos) ht0_lt_T0
    have hprod := h1.prodMk h2
    simpa using hprod
  obtain ⟨Cφ, hCφpos, δφ, hδφpos, hφbd⟩ := exists_norm_sub_le_of_hasDerivAt hφloc
  -- 初始点 `globalState g s0 t0` 到 `xstar` 的距离
  have hdist_s0star : dist (globalState g s0 t0) xstar ≤ 23 * δ := by
    have hcG : ContinuousOn (globalState g s0) (Icc t0 T0) :=
      (globalState_continuousOn hs0Icc hg).mono
        (fun τ (hτ : τ ∈ Icc t0 T0) =>
          ⟨le_trans (le_of_lt ht0pos) hτ.1, le_trans hτ.2 (le_of_lt hT0ltTmax)⟩)
    have hc : ContinuousOn (fun τ => (globalState g s0 τ).1) (Icc t0 T0) := hcG.fst
    have hdiff : DifferentiableOn ℝ (fun τ => (globalState g s0 τ).1) (interior (Icc t0 T0)) := by
      intro τ hτ
      rw [interior_Icc] at hτ
      have hτmax : τ ∈ Ioo 0 Tmax :=
        ⟨lt_of_le_of_lt (le_of_lt ht0pos) hτ.1, lt_of_lt_of_le hτ.2 (le_of_lt hT0ltTmax)⟩
      exact (globalSol_r_deriv hg
        (fun u hu => globalState_hasDerivWithinAt hs0Icc hg hu)
        (globalState_zero hs0Icc hg) hs0Icc hτmax).differentiableAt.differentiableWithinAt
    have hge : ∀ τ ∈ interior (Icc t0 T0),
        (1 / 3 : ℝ) ≤ deriv (fun τ => (globalState g s0 τ).1) τ := by
      intro τ hτ
      rw [interior_Icc] at hτ
      have hτmax : τ ∈ Ioo 0 Tmax :=
        ⟨lt_of_le_of_lt (le_of_lt ht0pos) hτ.1, lt_of_lt_of_le hτ.2 (le_of_lt hT0ltTmax)⟩
      rw [(globalSol_r_deriv hg
        (fun u hu => globalState_hasDerivWithinAt hs0Icc hg hu)
        (globalState_zero hs0Icc hg) hs0Icc hτmax).deriv]
      exact globalSol_r_deriv_ge hg
        (fun u hu => globalState_hasDerivWithinAt hs0Icc hg hu)
        (globalState_zero hs0Icc hg) hs0Icc hτmax
    have hmain := (convex_Icc t0 T0).mul_sub_le_image_sub_of_le_deriv hc hdiff hge
    have h := hmain t0 ⟨le_rfl, le_of_lt ht0_lt_T0⟩ T0 ⟨le_of_lt ht0_lt_T0, le_rfl⟩
      (le_of_lt ht0_lt_T0)
    have hxr : (globalState g s0 T0).1 = R := by
      have : (globalState g s0 T0).1 = xstar.1 := rfl
      rw [this, hxstar_r]
    rw [hxr, hT0_sub_t0] at h
    have hdist : dist (globalState g s0 t0) xstar ≤ 23 * δ := by
      rw [← hT0_sub_t0, dist_eq_norm]
      have h2 : xstar = globalState g s0 T0 := rfl
      rw [h2]
      have h23 : ‖globalState g s0 T0 - globalState g s0 t0‖ ≤ 23 * (T0 - t0) := by
        have hf : ∀ x ∈ Icc t0 T0,
            HasDerivWithinAt (globalState g s0) (globalVec g x (globalState g s0 x))
              (Icc t0 T0) x := by
          intro x hx
          have hxmax : x ∈ Icc 0 Tmax :=
            ⟨le_trans (le_of_lt ht0pos) hx.1, le_trans hx.2 (le_of_lt hT0ltTmax)⟩
          exact (globalState_hasDerivWithinAt hs0Icc hg hxmax).mono
            (fun y hy => ⟨le_trans (le_of_lt ht0pos) hy.1, le_trans hy.2 (le_of_lt hT0ltTmax)⟩)
        have hb : ∀ x ∈ Ico t0 T0,
            ‖globalVec g x (globalState g s0 x)‖ ≤ 23 := by
          intro x hx
          have hxmax : x ∈ Icc 0 Tmax :=
            ⟨le_trans (le_of_lt ht0pos) hx.1,
              le_trans (le_of_lt hx.2) (le_of_lt hT0ltTmax)⟩
          exact globalVec_norm_le hg hxmax _
        exact norm_image_sub_le_of_norm_deriv_le_segment'
          (f := globalState g s0) (f' := fun x => globalVec g x (globalState g s0 x))
          (a := t0) (b := T0) (C := 23) hf hb T0 ⟨le_of_lt ht0_lt_T0, le_rfl⟩
      rw [norm_sub_rev]
      exact h23
    exact hdist
  have hdist_s0star_lt : dist (globalState g s0 t0) xstar < a / 4 := by
    have hδa : 23 * δ < a / 4 := by
      have h : 23 * δ ≤ 23 * (a / 400) := by gcongr
      nlinarith [hapos]
    linarith
  let m0 : ℝ := min (a / 4) (δ / 12)
  have hm0pos : 0 < m0 := lt_min (by positivity) (by positivity)
  let δs2 : ℝ := min (min ((s0 - 1) / 2) ((R - s0) / 2)) (min δφ (m0 / (Cφ + 1)))
  have hδs2pos : 0 < δs2 := by
    dsimp [δs2]
    refine lt_min (lt_min ?_ ?_) (lt_min hδφpos (div_pos hm0pos (by positivity)))
    · linarith [hs0.1]
    · linarith [hs0.2]
  have hδs2_s : δs2 ≤ (s0 - 1) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδs2_R : δs2 ≤ (R - s0) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδs2_φ : δs2 ≤ δφ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδs2_m : δs2 ≤ m0 / (Cφ + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have h_mem_Ioo : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2), s ∈ Ioo (1 : ℝ) R := by
    intro s hs
    have hhlt : |s - s0| < δs2 := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have h1 : |s - s0| < (s0 - 1) / 2 := lt_of_lt_of_le hhlt hδs2_s
    have h2 : |s - s0| < (R - s0) / 2 := lt_of_lt_of_le hhlt hδs2_R
    have hlow : s > (s0 + 1) / 2 := by
      have := (abs_lt.mp h1).1
      linarith
    have hhigh : s < (R + s0) / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    constructor <;> linarith [hs0.1, hs0.2]
  have hdist_init_s : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      dist (globalState g s t0) (globalState g s0 t0) < m0 := by
    intro s hs
    have hhlt : |s - s0| < δs2 := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    by_cases h0 : s = s0
    · subst s
      simpa [dist_self] using hm0pos
    · have hne : s - s0 ≠ 0 := sub_ne_zero.mpr h0
      have hb := hφbd (s - s0) hne (lt_of_lt_of_le hhlt hδs2_φ)
      have hss : s0 + (s - s0) = s := by ring
      rw [hss] at hb
      have hδm : |s - s0| < m0 / (Cφ + 1) := lt_of_lt_of_le hhlt hδs2_m
      have hlt : Cφ * |s - s0| < m0 := by
        have hm : Cφ * |s - s0| < Cφ * (m0 / (Cφ + 1)) :=
          mul_lt_mul_of_pos_left hδm hCφpos
        have hpos1 : 0 < Cφ + 1 := by linarith
        have hEq : Cφ * (m0 / (Cφ + 1)) = m0 * (Cφ / (Cφ + 1)) := by
          field_simp [ne_of_gt hpos1]
        rw [hEq] at hm
        have hrat : Cφ / (Cφ + 1) < 1 := by
          rw [div_lt_one hpos1]
          linarith
        calc
          Cφ * |s - s0| < m0 * (Cφ / (Cφ + 1)) := hm
          _ < m0 * 1 := by gcongr
          _ = m0 := by ring
      have hlt2 : ‖globalState g s t0 - globalState g s0 t0‖ < m0 :=
        lt_of_le_of_lt hb hlt
      simpa [dist_eq_norm] using hlt2
  have hzstar_bound : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      dist (globalState g s t0) xstar < a / 2 := by
    intro s hs
    have h1 := hdist_init_s s hs
    have h1' : dist (globalState g s t0) (globalState g s0 t0) < a / 4 :=
      lt_of_lt_of_le h1 (min_le_left _ _)
    have htri := dist_triangle (globalState g s t0) (globalState g s0 t0) xstar
    linarith
  have hexist : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      ∃ α : ℝ → ℝ × ℝ,
        α t0 = globalState g s t0 ∧
        (∀ t ∈ Icc t0 (t0 + E),
          HasDerivWithinAt α (odeVec g t (α t)) (Icc t0 (t0 + E)) t) ∧
        (∀ t ∈ Icc t0 (t0 + E), α t ∈ Metric.closedBall xstar a) := by
    intro s hs
    have hz : globalState g s t0 ∈ Metric.closedBall xstar (rN : ℝ) := by
      rw [Metric.mem_closedBall]
      have hrN : (rN : ℝ) = a / 2 := by simp [rN]
      rw [hrN]
      exact le_of_lt (hzstar_bound s hs)
    exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt_mem hPL hz
  let X : ℝ → ℝ → ℝ × ℝ := fun s τ =>
    if hs : s ∈ Ioo (s0 - δs2) (s0 + δs2) then
      Classical.choose (hexist s hs) (t0 + τ)
    else xstar
  have hX_eq_choose : ∀ s (hs : s ∈ Ioo (s0 - δs2) (s0 + δs2)) (τ : ℝ),
      X s τ = Classical.choose (hexist s hs) (t0 + τ) := by
    intro s hs τ
    dsimp [X]
    rw [dif_pos hs]
  have hX0 : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      X s 0 = globalState g s t0 := by
    intro s hs
    have hspecs := Classical.choose_spec (hexist s hs)
    rw [hX_eq_choose s hs 0]
    simpa using hspecs.1
  have hXode : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2), ∀ τ ∈ Icc 0 E,
      HasDerivWithinAt (X s) (odeVec g (t0 + τ) (X s τ)) (Icc 0 E) τ := by
    intro s hs τ hτ
    let shift : ℝ → ℝ := fun u => t0 + u
    have hspecs := Classical.choose_spec (hexist s hs)
    have hder := hspecs.2.1 (t0 + τ)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hfun : X s = Classical.choose (hexist s hs) ∘ shift := by
      funext u
      dsimp [shift]
      exact hX_eq_choose s hs u
    rw [hfun]
    have hgder : HasDerivWithinAt shift 1 (Icc 0 E) τ := by
      simpa [shift] using ((hasDerivAt_id τ).const_add t0).hasDerivWithinAt
    have hmaps : MapsTo shift (Icc 0 E) (Icc t0 (t0 + E)) := by
      intro u hu
      exact ⟨by dsimp [shift]; linarith [hu.1], by dsimp [shift]; linarith [hu.2]⟩
    have hF1 : HasFDerivWithinAt (Classical.choose (hexist s hs))
        (ContinuousLinearMap.toSpanSingleton ℝ
          (odeVec g (t0 + τ) (Classical.choose (hexist s hs) (t0 + τ))))
        (Icc t0 (t0 + E)) (t0 + τ) := hder.hasFDerivWithinAt
    have hF2 : HasFDerivWithinAt shift
        (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) (Icc 0 E) τ :=
      hgder.hasFDerivWithinAt
    have hcomp := hF1.comp τ hF2 hmaps
    have hcompD : HasDerivWithinAt
        (Classical.choose (hexist s hs) ∘ shift)
        (odeVec g (t0 + τ) (Classical.choose (hexist s hs) (t0 + τ)))
        (Icc 0 E) τ := by
      have h := hcomp.hasDerivWithinAt
      simpa [ContinuousLinearMap.comp_apply] using h
    exact hcompD
  have hXmem : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2), ∀ τ ∈ Icc 0 E,
      X s τ ∈ Metric.closedBall xstar a := by
    intro s hs τ hτ
    have hspecs := Classical.choose_spec (hexist s hs)
    rw [hX_eq_choose s hs τ]
    exact hspecs.2.2 (t0 + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let gField : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun τ z => odeVec g (t0 + τ) z
  have hgField_deriv : ∀ τ ∈ Icc 0 E, ∀ z ∈ Metric.closedBall xstar a,
      HasFDerivAt (gField τ) (flowJac z.1 z.2 (Hfun g (t0 + τ))) z := by
    intro τ hτ z hz
    have htmax : t0 + τ ∈ Icc 0 Tmax := hsubIcc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hzbox := hball_box z hz
    have hzJbox : z.2 ∈ Jbox :=
      ⟨hzbox.2.1, le_trans hzbox.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
    have hH : Hfun g (t0 + τ) ∈ Hbox := Hfun_bounds hg htmax.1
    have hrad := radicand_pos_of_mem_Jbox hzJbox hH
    exact odeVec_hasFDerivAt (by linarith [hzbox.1.1]) hrad
  have hgField_diff : ∀ τ ∈ Icc 0 E, ∀ z ∈ Metric.closedBall xstar a,
      DifferentiableAt ℝ (gField τ) z := by
    intro τ hτ z hz
    exact (hgField_deriv τ hτ z hz).differentiableAt
  have hgField_bound : ∀ τ ∈ Icc 0 E, ∀ z ∈ Metric.closedBall xstar a,
      ‖fderiv ℝ (gField τ) z‖ ≤ (M : ℝ) := by
    intro τ hτ z hz
    change ‖fderiv ℝ (odeVec g (t0 + τ)) z‖ ≤ (M : ℝ)
    exact hballM (t0 + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ z hz
  have hgField_lip : ∀ τ ∈ Icc 0 E, ∀ z ∈ Metric.closedBall xstar a,
      ∀ w ∈ Metric.closedBall xstar a,
        ‖fderiv ℝ (gField τ) z - fderiv ℝ (gField τ) w‖ ≤ L * ‖z - w‖ := by
    intro τ hτ z hz w hw
    have htmax : t0 + τ ∈ Icc 0 Tmax := hsubIcc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hzbox := hball_box z hz
    have hwbox := hball_box w hw
    have hzO? := hzbox
    have hfd_z := (hgField_deriv τ hτ z hz).fderiv
    have hfd_w := (hgField_deriv τ hτ w hw).fderiv
    have hpK3 : (z.1, z.2, Hfun g (t0 + τ)) ∈ flowBox3K := by
      refine ⟨⟨by linarith [hzbox.1.1], by linarith [hzbox.1.2]⟩,
        ⟨hzbox.2.1, hzbox.2.2⟩, Hfun_bounds hg htmax.1⟩
    have hqK3 : (w.1, w.2, Hfun g (t0 + τ)) ∈ flowBox3K := by
      refine ⟨⟨by linarith [hwbox.1.1], by linarith [hwbox.1.2]⟩,
        ⟨hwbox.2.1, hwbox.2.2⟩, Hfun_bounds hg htmax.1⟩
    have hp := partialJac3_eq (flowBox3K_subset_flowDomain3 hpK3)
    have hq := partialJac3_eq (flowBox3K_subset_flowDomain3 hqK3)
    rw [hfd_z, hfd_w, ← hp, ← hq]
    have h := hLipJac (z.1, z.2, Hfun g (t0 + τ)) hpK3
      (w.1, w.2, Hfun g (t0 + τ)) hqK3
    have hzw : ‖z - w‖ = max |z.1 - w.1| |z.2 - w.2| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    simpa [hzw] using h
  obtain ⟨Y, hY0, hYcont, hYsderiv, hYode, hYunif⟩ :=
    exists_uniform_variational_derivative
      (f := gField) (x := X) (φ := fun s => globalState g s t0)
      (v0 := (paramEta g s0 t0, paramB g s0 t0)) (s0 := s0) (T := E)
      (δ := δs2) (K := Metric.closedBall xstar a)
      M L hL hδs2pos (le_of_lt hEpos) (convex_closedBall xstar a)
      hX0 hXode hXmem hφloc hgField_diff hgField_bound hgField_lip
  let τ0 : ℝ := T0 - t0
  have hτ0_eq : τ0 = δ := hT0_sub_t0
  have hτ0_pos : 0 < τ0 := by rw [hτ0_eq]; exact hδpos
  have hτ0_lt_E : τ0 < E := by
    rw [hτ0_eq]; linarith [hδ_E4, hEpos, hδpos]
  have hτ0_mem : τ0 ∈ Icc 0 E := ⟨le_of_lt hτ0_pos, le_of_lt hτ0_lt_E⟩
  let tstar : ℝ := T0 + 2 * δ
  have htstar_gt_t0 : t0 < tstar := by dsimp [tstar, t0]; linarith [hδpos]
  have htstar_lt_t0E : tstar < t0 + E := by
    dsimp [tstar, t0]; linarith [hδ_E4, hEpos, hδpos]
  have htstar_le_Tmax : tstar ≤ Tmax :=
    le_trans (le_of_lt htstar_lt_t0E) ht0E_le_Tmax
  have hgap_t0 : (1 / 3 : ℝ) * δ ≤ R - (globalState g s0 t0).1 := by
    have h := globalSol_r_gap hg
      (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
      (globalState_zero hs0Icc hg) hs0Icc (le_of_lt ht0pos)
      (le_of_lt hT0ltTmax) (le_of_lt ht0_lt_T0)
    rw [hT0_sub_t0] at h
    have hxr : (globalState g s0 T0).1 = R := hxstar_r
    linarith [h, hxr]
  have hgap_tstar : R + 2 * δ / 3 ≤ (globalState g s0 tstar).1 := by
    have h := globalSol_r_gap hg
      (fun τ hτ => globalState_hasDerivWithinAt hs0Icc hg hτ)
      (globalState_zero hs0Icc hg) hs0Icc (le_of_lt hT0pos)
      htstar_le_Tmax (by dsimp [tstar]; linarith [hδpos])
    have hsub : tstar - T0 = 2 * δ := by dsimp [tstar]; ring
    rw [hsub] at h
    have hxr : (globalState g s0 T0).1 = R := hxstar_r
    linarith [h, hxr]
  have ht0_r_lt : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      (globalState g s t0).1 < R := by
    intro s hs
    have h1 := hdist_init_s s hs
    have h1' : dist (globalState g s t0) (globalState g s0 t0) < δ / 12 :=
      lt_of_lt_of_le h1 (min_le_right _ _)
    have habs : |(globalState g s t0).1 - (globalState g s0 t0).1| ≤
        dist (globalState g s t0) (globalState g s0 t0) := by
      rw [dist_eq_norm]
      exact abs_fst_sub_le_norm _ _
    have hle := le_trans habs (le_of_lt h1')
    have hhigh := (abs_le.mp hle).2
    linarith [hhigh, hgap_t0]
  have hTs_gt_t0 : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2), t0 < exitTime g s := by
    intro s hs
    have hsIoo := h_mem_Ioo s hs
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    by_contra hle
    push_neg at hle
    have hmono := globalSol_r_monotone hg
      (fun τ hτ => globalState_hasDerivWithinAt hsIcc hg hτ)
      (globalState_zero hsIcc hg) hsIcc
    have hspec := exitTime_exitState_spec hsIcc hg
    have hTle := FirstExitSolution.T_le_Tmax hg hspec
    have hTmem : exitTime g s ∈ Icc 0 Tmax := ⟨hspec.T_nonneg, hTle⟩
    have hle' := hmono hTmem ht0_Icc_Tmax hle
    have hR : (globalState g s (exitTime g s)).1 = R := by
      have heq := globalState_eq_exitState hsIcc hg (exitTime g s)
        ⟨hspec.T_nonneg, le_rfl⟩
      rw [heq]
      exact exitState_r_exit hsIcc hg
    linarith [hle', hR, ht0_r_lt s hs]
  let Kbox : Set (ℝ × ℝ) := Icc (1 : ℝ) 2 ×ˢ Icc jOne cSplit
  have hKbox_fderiv : ∀ t ∈ Icc t0 (t0 + E), ∀ y ∈ Kbox,
      DifferentiableAt ℝ (odeVec g t) y ∧ ‖fderiv ℝ (odeVec g t) y‖ ≤ (M : ℝ) := by
    intro t ht y hy
    have htmax := hsubIcc ht
    have hyJbox : y.2 ∈ Jbox :=
      ⟨hy.2.1, le_trans hy.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
    have hH : Hfun g t ∈ Hbox := Hfun_bounds hg htmax.1
    have hrad := radicand_pos_of_mem_Jbox hyJbox hH
    have hode := odeVec_hasFDerivAt (g := g) (t := t) (r := y.1) (J := y.2)
      (by linarith [hy.1.1]) hrad
    refine ⟨hode.differentiableAt, ?_⟩
    rw [hode.fderiv]
    have hpK3 : (y.1, y.2, Hfun g t) ∈ flowBox3K := by
      refine ⟨⟨by linarith [hy.1.1], hy.1.2⟩, ⟨hy.2.1, hy.2.2⟩, hH⟩
    have hp := partialJac3_eq (flowBox3K_subset_flowDomain3 hpK3)
    rw [show flowJac y.1 y.2 (Hfun g t) = partialJac3 (y.1, y.2, Hfun g t) from hp.symm]
    exact hMbound _ hpK3
  have hLipK : ∀ t ∈ Icc t0 (t0 + E),
      LipschitzOnWith M (odeVec g t) Kbox := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have hdiff : ∀ y ∈ Kbox, DifferentiableAt ℝ (odeVec g t) y :=
      fun y hy => (hKbox_fderiv t ht y hy).1
    have hbound : ∀ y ∈ Kbox, ‖fderiv ℝ (odeVec g t) y‖ ≤ (M : ℝ) :=
      fun y hy => (hKbox_fderiv t ht y hy).2
    have hmean := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
      ((convex_Icc (1 : ℝ) 2).prod (convex_Icc jOne cSplit)) hw hz
    simpa [dist_eq_norm] using hmean
  have hX_eq_global : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      ∀ τ ∈ Icc 0 E, t0 + τ ≤ exitTime g s →
        X s τ = globalState g s (t0 + τ) := by
    intro s hs τ hτ hle
    have hsIoo := h_mem_Ioo s hs
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    have hspec := exitTime_exitState_spec hsIcc hg
    have hx1cont : ContinuousOn (fun u => X s u) (Icc 0 τ) := by
      intro u hu
      have huE : u ∈ Icc 0 E := ⟨hu.1, le_trans hu.2 hτ.2⟩
      exact ((hXode s hs u huE).continuousWithinAt).mono
        (fun v hv => ⟨hv.1, le_trans hv.2 hτ.2⟩)
    have hx1ode : ∀ u ∈ Ico (0 : ℝ) τ,
        HasDerivWithinAt (fun u => X s u) (odeVec g (t0 + u) (X s u))
          (Ici u) u := by
      intro u hu
      have huE : u ∈ Icc 0 E := ⟨hu.1, le_trans (le_of_lt hu.2) hτ.2⟩
      have huElt : u < E := lt_of_lt_of_le hu.2 hτ.2
      have hmem : Icc 0 E ∈ 𝓝[Ici u] u := by
        have h1 : Icc u E ∈ 𝓝[Ici u] u :=
          Icc_mem_nhdsGE_of_mem ⟨le_rfl, huElt⟩
        refine mem_of_superset h1 ?_
        intro v hv
        exact ⟨le_trans hu.1 hv.1, hv.2⟩
      exact (hXode s hs u huE).mono_of_mem_nhdsWithin hmem
    have hx1K : ∀ u ∈ Ico (0 : ℝ) τ, X s u ∈ Kbox := by
      intro u hu
      have huE : u ∈ Icc 0 E := ⟨hu.1, le_trans (le_of_lt hu.2) hτ.2⟩
      exact hball_box (X s u) (hXmem s hs u huE)
    have hx2cont : ContinuousOn (fun u => globalState g s (t0 + u)) (Icc 0 τ) := by
      have hshift : ContinuousOn (fun u : ℝ => t0 + u) (Icc 0 τ) :=
        continuousOn_const.add continuousOn_id
      have hmaps : MapsTo (fun u : ℝ => t0 + u) (Icc 0 τ) (Icc 0 Tmax) := by
        intro u hu
        refine hsubIcc ⟨by linarith [hu.1], by linarith [hu.2, hτ.2]⟩
      have hcomp := (globalState_continuousOn hsIcc hg).comp hshift hmaps
      simpa [Function.comp_def] using hcomp
    have hx2ode : ∀ u ∈ Ico (0 : ℝ) τ,
        HasDerivWithinAt (fun u => globalState g s (t0 + u))
          (odeVec g (t0 + u) (globalState g s (t0 + u))) (Ici u) u := by
      intro u hu
      have htIoo : t0 + u ∈ Ioo 0 (exitTime g s) := by
        refine ⟨by linarith [ht0pos, hu.1], by linarith [hle, hu.2]⟩
      have heq : globalState g s =ᶠ[𝓝 (t0 + u)] exitState g s := by
        filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with v hv
        exact globalState_eq_exitState hsIcc hg v ⟨le_of_lt hv.1, le_of_lt hv.2⟩
      have hder_at : HasDerivAt (globalState g s)
          (odeVec g (t0 + u) (globalState g s (t0 + u))) (t0 + u) := by
        have h := (hspec.ode (t0 + u) htIoo).congr_of_eventuallyEq heq
        have hpt : exitState g s (t0 + u) = globalState g s (t0 + u) :=
          heq.self_of_nhds.symm
        rwa [hpt] at h
      have hshift : HasDerivAt (fun u : ℝ => t0 + u) 1 u := by
        simpa using (hasDerivAt_id u).const_add t0
      have hF1 := hder_at.hasFDerivAt
      have hF2 : HasFDerivAt (fun u : ℝ => t0 + u)
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) u := hshift.hasFDerivAt
      have hcomp := hF1.comp u hF2
      have hcompD : HasDerivAt (fun u => globalState g s (t0 + u))
          (odeVec g (t0 + u) (globalState g s (t0 + u))) u := by
        have h := hcomp.hasDerivAt
        simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using h
      exact hcompD.hasDerivWithinAt
    have hx2K : ∀ u ∈ Ico (0 : ℝ) τ,
        globalState g s (t0 + u) ∈ Kbox := by
      intro u hu
      have htmem : t0 + u ∈ Icc 0 (exitTime g s) :=
        ⟨by linarith [ht0pos, hu.1], by linarith [hle, hu.2]⟩
      have hEqv := globalState_eq_exitState hsIcc hg (t0 + u) htmem
      have hr := hspec.r_range (t0 + u) htmem
      have hpost := postshock_bounds (exitSolution_postshock hsIcc hg) (t0 + u) htmem
      have hcs : (343 / 100 : ℝ) < cSplit := by norm_num [cSplit]
      constructor
      · constructor
        · rw [hEqv]; exact hr.1
        · rw [hEqv]; exact le_trans hr.2 (by norm_num [R])
      · constructor
        · rw [hEqv]; exact hpost.1
        · rw [hEqv]; exact le_of_lt (lt_trans hpost.2.1 hcs)
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun u z => odeVec g (t0 + u) z) (s := fun _ => Kbox) (K := M)
      (a := 0) (b := τ) (f := fun u => X s u)
      (g := fun u => globalState g s (t0 + u))
      (fun u hu => hLipK (t0 + u) ⟨by linarith [hu.1], by linarith [hu.2, hτ.2]⟩)
      hx1cont hx1ode hx1K hx2cont hx2ode hx2K (by simpa using hX0 s hs)
    exact huniq ⟨hτ.1, le_rfl⟩
  let m0' : ℝ := (δ / 12) * Real.exp (-((globalLip : ℝ) * (3 * δ)))
  have hm0'pos : 0 < m0' := by dsimp [m0']; positivity
  let δs3 : ℝ := min δs2 (min δφ (m0' / (Cφ + 1)))
  have hδs3pos : 0 < δs3 := by
    dsimp [δs3]
    refine lt_min hδs2pos (lt_min hδφpos (div_pos hm0'pos (by positivity)))
  have hδs3_s2 : δs3 ≤ δs2 := min_le_left _ _
  have hδs3_φ : δs3 ≤ δφ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδs3_m : δs3 ≤ m0' / (Cφ + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hmem3_to_2 : ∀ s ∈ Ioo (s0 - δs3) (s0 + δs3),
      s ∈ Ioo (s0 - δs2) (s0 + δs2) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2, hδs3_s2]
  have hinit_dist3 : ∀ s ∈ Ioo (s0 - δs3) (s0 + δs3),
      dist (globalState g s t0) (globalState g s0 t0) < m0' := by
    intro s hs
    have hhlt : |s - s0| < δs3 := by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    by_cases h0 : s = s0
    · subst s
      simpa [dist_self] using hm0'pos
    · have hne : s - s0 ≠ 0 := sub_ne_zero.mpr h0
      have hb := hφbd (s - s0) hne (lt_of_lt_of_le hhlt hδs3_φ)
      have hss : s0 + (s - s0) = s := by ring
      rw [hss] at hb
      have hδm : |s - s0| < m0' / (Cφ + 1) := lt_of_lt_of_le hhlt hδs3_m
      have hlt : Cφ * |s - s0| < m0' := by
        have hm := mul_lt_mul_of_pos_left hδm hCφpos
        have hpos1 : 0 < Cφ + 1 := by linarith
        have hEq : Cφ * (m0' / (Cφ + 1)) = m0' * (Cφ / (Cφ + 1)) := by
          field_simp [ne_of_gt hpos1]
        rw [hEq] at hm
        have hrat : Cφ / (Cφ + 1) < 1 := by
          rw [div_lt_one hpos1]; linarith
        calc
          Cφ * |s - s0| < m0' * (Cφ / (Cφ + 1)) := hm
          _ < m0' * 1 := by gcongr
          _ = m0' := by ring
      have hlt2 : ‖globalState g s t0 - globalState g s0 t0‖ < m0' :=
        lt_of_le_of_lt hb hlt
      simpa [dist_eq_norm] using hlt2
  have hdist_star : ∀ s ∈ Ioo (s0 - δs3) (s0 + δs3),
      dist (globalState g s tstar) (globalState g s0 tstar) ≤ δ / 12 := by
    intro s hs
    have hs2 := hmem3_to_2 s hs
    have hsIoo := h_mem_Ioo s hs2
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    have hinit := hinit_dist3 s hs
    let T : ℝ := tstar - t0
    have hT : 0 ≤ T := by dsimp [T, tstar, t0]; linarith [hδpos]
    let xfun : ℝ → ℝ × ℝ := fun u => globalState g s (t0 + u)
    let yfun : ℝ → ℝ × ℝ := fun u => globalState g s0 (t0 + u)
    have hmaps : MapsTo (fun u : ℝ => t0 + u) (Icc 0 T) (Icc 0 Tmax) := by
      intro u hu
      exact hsubIcc ⟨by linarith [hu.1], by linarith [hu.2, htstar_lt_t0E]⟩
    have hxcont : ContinuousOn xfun (Icc 0 T) := by
      have hshift : ContinuousOn (fun u : ℝ => t0 + u) (Icc 0 T) :=
        continuousOn_const.add continuousOn_id
      have hcomp := (globalState_continuousOn hsIcc hg).comp hshift hmaps
      simpa [xfun, Function.comp_def] using hcomp
    have hycont : ContinuousOn yfun (Icc 0 T) := by
      have hshift : ContinuousOn (fun u : ℝ => t0 + u) (Icc 0 T) :=
        continuousOn_const.add continuousOn_id
      have hcomp := (globalState_continuousOn hs0Icc hg).comp hshift hmaps
      simpa [yfun, Function.comp_def] using hcomp
    have hxode : ∀ u ∈ Ico (0 : ℝ) T,
        HasDerivWithinAt xfun (globalVec g (t0 + u) (xfun u)) (Icc 0 T) u := by
      intro u hu
      have htmax : t0 + u ∈ Icc 0 Tmax :=
        hsubIcc ⟨by linarith [hu.1], by linarith [hu.2, htstar_lt_t0E]⟩
      have htIoo : t0 + u ∈ Ioo 0 Tmax :=
        ⟨by linarith [ht0pos, hu.1], by linarith [hu.2, htstar_le_Tmax]⟩
      have hder_at : HasDerivAt (globalState g s)
          (globalVec g (t0 + u) (globalState g s (t0 + u))) (t0 + u) :=
        (globalState_hasDerivWithinAt hsIcc hg htmax).hasDerivAt
          (Icc_mem_nhds htIoo.1 htIoo.2)
      have hshift : HasDerivAt (fun u : ℝ => t0 + u) 1 u := by
        simpa using (hasDerivAt_id u).const_add t0
      have hF1 := hder_at.hasFDerivAt
      have hF2 : HasFDerivAt (fun u : ℝ => t0 + u)
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) u := hshift.hasFDerivAt
      have hcomp := hF1.comp u hF2
      have hcompD : HasDerivAt xfun (globalVec g (t0 + u) (xfun u)) u := by
        have h := hcomp.hasDerivAt
        simpa [xfun, Function.comp_def, ContinuousLinearMap.comp_apply] using h
      exact hcompD.hasDerivWithinAt
    have hyode : ∀ u ∈ Ico (0 : ℝ) T,
        HasDerivWithinAt yfun (globalVec g (t0 + u) (yfun u)) (Icc 0 T) u := by
      intro u hu
      have htmax : t0 + u ∈ Icc 0 Tmax :=
        hsubIcc ⟨by linarith [hu.1], by linarith [hu.2, htstar_lt_t0E]⟩
      have htIoo : t0 + u ∈ Ioo 0 Tmax :=
        ⟨by linarith [ht0pos, hu.1], by linarith [hu.2, htstar_le_Tmax]⟩
      have hder_at : HasDerivAt (globalState g s0)
          (globalVec g (t0 + u) (globalState g s0 (t0 + u))) (t0 + u) :=
        (globalState_hasDerivWithinAt hs0Icc hg htmax).hasDerivAt
          (Icc_mem_nhds htIoo.1 htIoo.2)
      have hshift : HasDerivAt (fun u : ℝ => t0 + u) 1 u := by
        simpa using (hasDerivAt_id u).const_add t0
      have hF1 := hder_at.hasFDerivAt
      have hF2 : HasFDerivAt (fun u : ℝ => t0 + u)
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) u := hshift.hasFDerivAt
      have hcomp := hF1.comp u hF2
      have hcompD : HasDerivAt yfun (globalVec g (t0 + u) (yfun u)) u := by
        have h := hcomp.hasDerivAt
        simpa [yfun, Function.comp_def, ContinuousLinearMap.comp_apply] using h
      exact hcompD.hasDerivWithinAt
    have hlip : ∀ u ∈ Ico (0 : ℝ) T,
        LipschitzOnWith globalLip (fun z => globalVec g (t0 + u) z) Set.univ := by
      intro u hu
      have htmax : t0 + u ∈ Icc 0 Tmax :=
        hsubIcc ⟨by linarith [hu.1], by linarith [hu.2, htstar_lt_t0E]⟩
      exact (globalVec_lipschitz hg htmax rawLip_spec).lipschitzOnWith
    have hinit0 : ‖xfun 0 - yfun 0‖ ≤ m0' := by
      have hxx : xfun 0 = globalState g s t0 := by simp [xfun]
      have hyy : yfun 0 = globalState g s0 t0 := by simp [yfun]
      rw [hxx, hyy, ← dist_eq_norm]
      exact le_of_lt hinit
    have hm := norm_sub_le_of_ODE_lipschitz
      (f := fun u z => globalVec g (t0 + u) z) (x := xfun) (y := yfun)
      (K := Set.univ) globalLip hT hxcont hycont hxode hyode hlip
      (fun _ _ => trivial) (fun _ _ => trivial) hinit0
    have hTval : T = 3 * δ := by dsimp [T, tstar, t0]; ring
    have hxT : xfun T = globalState g s tstar := by
      dsimp [xfun, T]
      rw [show t0 + (tstar - t0) = tstar by ring]
    have hyT : yfun T = globalState g s0 tstar := by
      dsimp [yfun, T]
      rw [show t0 + (tstar - t0) = tstar by ring]
    have hmain := hm T ⟨hT, le_rfl⟩
    calc
      dist (globalState g s tstar) (globalState g s0 tstar)
          = ‖xfun T - yfun T‖ := by rw [hxT, hyT, dist_eq_norm]
      _ ≤ m0' * Real.exp ((globalLip : ℝ) * T) := hmain
      _ = δ / 12 := by
        dsimp [m0']
        rw [hTval]
        have hcancel : Real.exp (-((globalLip : ℝ) * (3 * δ))) *
            Real.exp ((globalLip : ℝ) * (3 * δ)) = 1 := by
          rw [← Real.exp_add]
          have : -((globalLip : ℝ) * (3 * δ)) + (globalLip : ℝ) * (3 * δ) = 0 := by ring
          rw [this, Real.exp_zero]
        calc
          (δ / 12) * Real.exp (-((globalLip : ℝ) * (3 * δ))) *
              Real.exp ((globalLip : ℝ) * (3 * δ))
              = (δ / 12) * (Real.exp (-((globalLip : ℝ) * (3 * δ))) *
                  Real.exp ((globalLip : ℝ) * (3 * δ))) := by ring
          _ = δ / 12 := by rw [hcancel]; ring
  have hTs_mem : ∀ s ∈ Ioo (s0 - δs3) (s0 + δs3),
      exitTime g s ∈ Ioo t0 (t0 + E) := by
    intro s hs
    have hs2 := hmem3_to_2 s hs
    have hsIoo := h_mem_Ioo s hs2
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    have hgt := hTs_gt_t0 s hs2
    have hrstar : R < (globalState g s tstar).1 := by
      have hdist := hdist_star s hs
      have habs : |(globalState g s0 tstar).1 - (globalState g s tstar).1| ≤
          dist (globalState g s tstar) (globalState g s0 tstar) := by
        rw [dist_comm, dist_eq_norm]
        exact abs_fst_sub_le_norm _ _
      have hle := le_trans habs hdist
      have hhigh := (abs_le.mp hle).2
      linarith [hgap_tstar, hhigh]
    have hr0_lt := ht0_r_lt s hs2
    have hcont : ContinuousOn (fun t => (globalState g s t).1) (Icc t0 tstar) := by
      have hmono : Icc t0 tstar ⊆ Icc 0 Tmax := by
        intro t ht
        exact ⟨by linarith [ht.1, ht0pos], le_trans ht.2 htstar_le_Tmax⟩
      exact ((globalState_continuousOn hsIcc hg).mono hmono).fst
    have hmem : R ∈ Icc ((globalState g s t0).1) ((globalState g s tstar).1) :=
      ⟨le_of_lt hr0_lt, le_of_lt hrstar⟩
    obtain ⟨c, hcIcc, hcEq⟩ :=
      intermediate_value_Icc (le_of_lt htstar_gt_t0) hcont hmem
    have hc_gt_t0 : t0 < c := by
      refine lt_of_le_of_ne hcIcc.1 ?_
      intro heq
      rw [← heq] at hcEq
      linarith
    have hc_lt_tstar : c < tstar :=
      lt_of_le_of_ne hcIcc.2 (by intro heq; rw [heq] at hcEq; linarith)
    have hc_pos : 0 ≤ c := le_trans (le_of_lt ht0pos) (le_of_lt hc_gt_t0)
    have hle_exit : exitTime g s ≤ c := by
      by_contra hgt'
      push_neg at hgt'
      have hspec := exitTime_exitState_spec hsIcc hg
      have hlt := hspec.r_before c hc_pos hgt'
      have hEqc := globalState_eq_exitState hsIcc hg c ⟨hc_pos, le_of_lt hgt'⟩
      have hcEq' : (globalState g s c).1 = R := hcEq
      rw [hEqc] at hcEq'
      linarith [hcEq', hlt]
    exact ⟨hgt, by linarith [hle_exit, hc_lt_tstar, htstar_lt_t0E]⟩
  have hroot_exit : ∀ s ∈ Ioo (s0 - δs3) (s0 + δs3),
      (X s (exitTime g s - t0)).1 - R = 0 := by
    intro s hs
    have hs2 := hmem3_to_2 s hs
    have hsIoo := h_mem_Ioo s hs2
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    have hmem := hTs_mem s hs
    have hτIcc : exitTime g s - t0 ∈ Icc 0 E :=
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hxeq := hX_eq_global s hs2 (exitTime g s - t0) hτIcc (by linarith)
    have ht : t0 + (exitTime g s - t0) = exitTime g s := by ring
    have hspec := exitTime_exitState_spec hsIcc hg
    have heq := globalState_eq_exitState hsIcc hg (exitTime g s)
      ⟨hspec.T_nonneg, le_rfl⟩
    rw [hxeq, ht, heq, exitState_r_exit hsIcc hg, sub_self]
  have hF0 : (X s0 τ0).1 - R = 0 := by
    have hs0_3 : s0 ∈ Ioo (s0 - δs3) (s0 + δs3) :=
      ⟨by linarith [hδs3pos], by linarith [hδs3pos]⟩
    have h := hroot_exit s0 hs0_3
    have hτ : exitTime g s0 - t0 = τ0 := rfl
    rwa [hτ] at h
  have hXstrict : ∀ s ∈ Ioo (s0 - δs2) (s0 + δs2),
      StrictMonoOn (fun τ => (X s τ).1) (Icc 0 E) := by
    intro s hs
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) E)
    · intro τ hτ
      exact (hXode s hs τ hτ).continuousWithinAt.fst
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτIcc : τ ∈ Icc 0 E := ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
      have hd : HasDerivWithinAt (fun u => (X s u).1)
          ((odeVec g (t0 + τ) (X s τ)).1) (Icc 0 E) τ := by
        simpa using (hXode s hs τ hτIcc).hasFDerivWithinAt.fst.hasDerivWithinAt
      exact hd.mono interior_subset
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτIcc : τ ∈ Icc 0 E := ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
      have hmem := hXmem s hs τ hτIcc
      have hzbox := hball_box _ hmem
      have hJbox : (X s τ).2 ∈ Jbox :=
        ⟨hzbox.2.1, le_trans hzbox.2.2 (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
      have htmax : t0 + τ ∈ Icc 0 Tmax :=
        hsubIcc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hH : Hfun g (t0 + τ) ∈ Hbox := Hfun_bounds hg htmax.1
      have hp := (uSmall_bounds_ext hJbox hH).1
      have hp' : (0 : ℝ) < (odeVec g (t0 + τ) (X s τ)).1 := by
        have h1 : (0 : ℝ) < uSmall (X s τ).2 (Hfun g (t0 + τ)) :=
          lt_trans (by norm_num) hp
        simpa [odeVec] using h1
      exact hp'
  have hroot_unique : ∀ s ∈ Ioo (s0 - δs3) (s0 + δs3),
      ∀ τ ∈ Icc 0 E, (X s τ).1 - R = 0 → τ = exitTime g s - t0 := by
    intro s hs3 τ hτ hF
    have hs2 := hmem3_to_2 s hs3
    have hsmono := hXstrict s hs2
    have hTs := hTs_mem s hs3
    have hτe : exitTime g s - t0 ∈ Icc 0 E :=
      ⟨by linarith [hTs.1], by linarith [hTs.2]⟩
    have hFroot := hroot_exit s hs3
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := hsmono hτ hτe hlt
      linarith
    · have hlt' := hsmono hτe hτ hgt
      linarith
  have hparam_eq : ∀ t ∈ Ioo t0 T0, paramEta g s0 t = (Y (t - t0)).1 := by
    intro t ht
    have htpos : 0 < t := lt_trans ht0pos ht.1
    have htT0 : t < exitTime g s0 := ht.2
    have hder_fst := globalState_hasDerivAt_fst hs0 hg (le_of_lt htpos) htT0
    have hrlt : (globalState g s0 t).1 < R := by
      have heq := globalState_eq_exitState hs0Icc hg t
        ⟨le_of_lt htpos, le_of_lt htT0⟩
      rw [heq]
      exact exitState_r_before hs0Icc hg (le_of_lt htpos) htT0
    have hev_lt : ∀ᶠ s in 𝓝 s0, (globalState g s t).1 < R :=
      hder_fst.continuousAt.eventually (Iio_mem_nhds hrlt)
    have hev_I : ∀ᶠ s in 𝓝 s0, s ∈ Ioo (s0 - δs2) (s0 + δs2) :=
      Ioo_mem_nhds (by linarith [hδs2pos]) (by linarith [hδs2pos])
    have hev_eq : (fun s => X s (t - t0)) =ᶠ[𝓝 s0]
        (fun s => globalState g s t) := by
      filter_upwards [hev_I, hev_lt] with s hs hsr
      have hsIoo := h_mem_Ioo s hs
      have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
      have hts : t < exitTime g s := by
        by_contra hle
        push_neg at hle
        have hmono := globalSol_r_monotone hg
          (fun τ hτ => globalState_hasDerivWithinAt hsIcc hg hτ)
          (globalState_zero hsIcc hg) hsIcc
        have hspec := exitTime_exitState_spec hsIcc hg
        have hTle := FirstExitSolution.T_le_Tmax hg hspec
        have hTmem : exitTime g s ∈ Icc 0 Tmax := ⟨hspec.T_nonneg, hTle⟩
        have htmem : t ∈ Icc 0 Tmax :=
          ⟨le_of_lt htpos, by linarith [ht.2, hT0ltTmax]⟩
        have hle' := hmono hTmem htmem hle
        have hR : (globalState g s (exitTime g s)).1 = R := by
          have heq := globalState_eq_exitState hsIcc hg (exitTime g s)
            ⟨hspec.T_nonneg, le_rfl⟩
          rw [heq]
          exact exitState_r_exit hsIcc hg
        linarith [hle', hR, hsr]
      have htδ : t - t0 < τ0 := by
        rw [hτ0_eq]
        linarith [ht.2, hT0_sub_t0]
      have hτIcc : t - t0 ∈ Icc 0 E :=
        ⟨by linarith [ht.1], le_of_lt (lt_trans htδ hτ0_lt_E)⟩
      have hcond : t0 + (t - t0) ≤ exitTime g s := by
        rw [show t0 + (t - t0) = t by ring]
        exact le_of_lt hts
      have hx := hX_eq_global s hs (t - t0) hτIcc hcond
      rwa [show t0 + (t - t0) = t by ring] at hx
    have htδ : t - t0 < τ0 := by
      rw [hτ0_eq]
      linarith [ht.2, hT0_sub_t0]
    have hYsd := hYsderiv (t - t0)
      ⟨by linarith [ht.1], le_of_lt (lt_trans htδ hτ0_lt_E)⟩
    have hpair_deriv : HasDerivAt (fun s => globalState g s t) (Y (t - t0)) s0 :=
      hYsd.congr_of_eventuallyEq hev_eq.symm
    have hgd : HasDerivAt (fun s => (globalState g s t).1) (Y (t - t0)).1 s0 := by
      simpa using hpair_deriv.hasFDerivAt.fst.hasDerivAt
    exact (hgd.unique hder_fst).symm
  have hlim_param : Tendsto (paramEta g s0) (𝓝[<] T0) (𝓝 ((Y τ0).1)) := by
    have hmem : Icc (0 : ℝ) E ∈ 𝓝 (T0 - t0) := by
      have hEq : T0 - t0 = τ0 := rfl
      rw [hEq]
      exact Icc_mem_nhds hτ0_pos hτ0_lt_E
    have hYat : ContinuousAt Y (T0 - t0) := hYcont.continuousAt hmem
    have hsub : ContinuousAt (fun t : ℝ => t - t0) T0 :=
      continuousAt_id.sub_const t0
    have hcontAt : ContinuousAt (fun t : ℝ => (Y (t - t0)).1) T0 :=
      hYat.fst.comp (f := fun t : ℝ => t - t0) (x := T0) hsub
    have hYlim : Tendsto (fun t : ℝ => (Y (t - t0)).1) (𝓝[<] T0)
        (𝓝 ((Y (T0 - t0)).1)) := by
      simpa using hcontAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hYlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht0_lt_T0] with t ht
    exact (hparam_eq t ht).symm
  have hη_eq : (Y τ0).1 = exitEta g s0 := by
    have h := hlim_param.limUnder_eq
    dsimp [exitEta]
    exact h.symm
  have hτcont : ContinuousAt (fun s => exitTime g s - t0) s0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (min (δ / 2) ((E - δ) / 2))
    have hε'pos : 0 < ε' := by
      dsimp [ε']
      refine lt_min (by positivity)
        (lt_min (by linarith [hδpos]) (by linarith [hEpos, hδ_E4]))
    have hε'lt : ε' < ε := by
      have h := min_le_left (ε / 2) (min (δ / 2) ((E - δ) / 2))
      dsimp [ε']
      linarith
    have hε'_δ : ε' ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε'_Eδ : ε' ≤ (E - δ) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hplusmem : τ0 + ε' ∈ Icc 0 E := by
      constructor
      · linarith [hτ0_pos, hε'pos]
      · have h1 : τ0 + ε' ≤ δ + δ / 2 := by
          rw [hτ0_eq]; linarith [hε'_δ]
        have h2 : δ + δ / 2 < E := by linarith [hδ_E4, hEpos, hδpos]
        linarith
    have hminusmem : τ0 - ε' ∈ Icc 0 E := by
      constructor
      · have h1 : 0 < τ0 - ε' := by rw [hτ0_eq]; linarith [hε'_δ, hδpos]
        linarith
      · have h1 : τ0 - ε' ≤ τ0 := by linarith [hε'pos]
        linarith [hτ0_lt_E]
    have hs0_mem2 : s0 ∈ Ioo (s0 - δs2) (s0 + δs2) :=
      ⟨by linarith [hδs2pos], by linarith [hδs2pos]⟩
    have hFplus : 0 < (X s0 (τ0 + ε')).1 - R := by
      have hmono := hXstrict s0 hs0_mem2
      have hlt := hmono hτ0_mem hplusmem (by linarith [hε'pos])
      linarith [hF0]
    have hFminus : (X s0 (τ0 - ε')).1 - R < 0 := by
      have hmono := hXstrict s0 hs0_mem2
      have hlt := hmono hminusmem hτ0_mem (by linarith [hε'pos])
      linarith [hF0]
    obtain ⟨CY, hCY⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := E)).exists_bound_of_continuousOn hYcont
    have hCYnonneg : 0 ≤ CY := le_trans (norm_nonneg (Y τ0)) (hCY τ0 hτ0_mem)
    have hYbound : ∀ τ ∈ Icc 0 E, |(Y τ).1| ≤ CY := by
      intro τ hτ
      have h1 : |(Y τ).1| ≤ ‖Y τ‖ := by
        have := abs_fst_sub_le_norm (Y τ) (0 : ℝ × ℝ)
        simpa using this
      exact le_trans h1 (hCY τ hτ)
    let margin : ℝ := min ((X s0 (τ0 + ε')).1 - R) (-((X s0 (τ0 - ε')).1 - R))
    have hmarginpos : 0 < margin := lt_min hFplus (by linarith [hFminus])
    obtain ⟨r1, hr1pos, hr1⟩ := hYunif 1 one_pos
    let r2 : ℝ := margin / (CY + 2)
    have hCY2 : 0 < CY + 2 := by linarith [hCYnonneg]
    have hr2pos : 0 < r2 := div_pos hmarginpos hCY2
    let r : ℝ := min r1 (min r2 δs3)
    have hrpos : 0 < r := lt_min hr1pos (lt_min hr2pos hδs3pos)
    have hr_r1 : r ≤ r1 := min_le_left _ _
    have hr_r2 : r ≤ r2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr_δ : r ≤ δs3 := le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨r, hrpos, ?_⟩
    intro s hsdist
    by_cases hEq : s = s0
    · subst s
      simpa using hε
    · let h : ℝ := s - s0
      have hh : h ≠ 0 := sub_ne_zero.mpr hEq
      have hhr : |h| < r := by
        have hd : dist s s0 < r := hsdist
        rw [Real.dist_eq] at hd
        have hAbs : |h| = |s - s0| := rfl
        rw [hAbs]
        exact hd
      have hEq' : s0 + h = s := by dsimp [h]; ring
      rw [← hEq']
      have hhr1 : |h| < r1 := lt_of_lt_of_le hhr hr_r1
      have hhr2 : |h| < r2 := lt_of_lt_of_le hhr hr_r2
      have hhr3 : |h| < δs3 := lt_of_lt_of_le hhr hr_δ
      have hs3 : s0 + h ∈ Ioo (s0 - δs3) (s0 + δs3) := by
        have h := abs_lt.mp hhr3
        constructor <;> linarith [h.1, h.2]
      have hs2 := hmem3_to_2 _ hs3
      have hbound := hr1 h hh hhr1
      have hclose : ∀ τ ∈ Icc 0 E,
          |((X (s0 + h) τ).1 - R) - ((X s0 τ).1 - R)| < margin := by
        intro τ hτ
        have hq := hbound.2 τ hτ
        let q : ℝ × ℝ := h⁻¹ • (X (s0 + h) τ - X s0 τ)
        have hq1 : |q.1 - (Y τ).1| ≤ ‖q - Y τ‖ := by
          have := abs_fst_sub_le_norm q (Y τ)
          simpa using this
        have hYfst := hYbound τ hτ
        have hd_eq : (X (s0 + h) τ).1 - (X s0 τ).1 = h * q.1 := by
          dsimp [q]
          field_simp [hh]
        have hqbound : |q.1| < CY + 1 := by
          have h1 : |q.1| ≤ |q.1 - (Y τ).1| + |(Y τ).1| := by
            have := abs_add_le (q.1 - (Y τ).1) ((Y τ).1)
            have hEq : q.1 - (Y τ).1 + (Y τ).1 = q.1 := by ring
            rwa [hEq] at this
          have h2 : |q.1 - (Y τ).1| < 1 := lt_of_le_of_lt hq1 hq
          linarith
        have hFdiff_eq : ((X (s0 + h) τ).1 - R) - ((X s0 τ).1 - R) = h * q.1 := by
          rw [← hd_eq]; ring
        rw [hFdiff_eq, abs_mul]
        have h1 : |h| * |q.1| ≤ |h| * (CY + 1) := by gcongr
        have h2 : |h| * (CY + 1) < r2 * (CY + 1) :=
          mul_lt_mul_of_pos_right hhr2 (by linarith [hCYnonneg])
        have h3 : r2 * (CY + 1) < margin := by
          have hEq : r2 * (CY + 1) = margin * ((CY + 1) / (CY + 2)) := by
            dsimp [r2]
            field_simp [ne_of_gt hCY2]
          rw [hEq]
          have hratio : (CY + 1) / (CY + 2) < 1 := by
            rw [div_lt_one hCY2]; linarith
          calc
            margin * ((CY + 1) / (CY + 2)) < margin * 1 := by gcongr
            _ = margin := by ring
        linarith
      have hsign_plus : 0 < (X (s0 + h) (τ0 + ε')).1 - R := by
        have hc := hclose (τ0 + ε') hplusmem
        have hlow := (abs_lt.mp hc).1
        have hmargin_le : margin ≤ (X s0 (τ0 + ε')).1 - R := min_le_left _ _
        linarith
      have hsign_minus : (X (s0 + h) (τ0 - ε')).1 - R < 0 := by
        have hc := hclose (τ0 - ε') hminusmem
        have hhigh := (abs_lt.mp hc).2
        have hmargin_le : margin ≤ -((X s0 (τ0 - ε')).1 - R) := min_le_right _ _
        linarith
      have hroot : (X (s0 + h) (exitTime g (s0 + h) - t0)).1 - R = 0 :=
        hroot_exit (s0 + h) hs3
      have hTs := hTs_mem (s0 + h) hs3
      have hτe : exitTime g (s0 + h) - t0 ∈ Icc 0 E :=
        ⟨by linarith [hTs.1], by linarith [hTs.2]⟩
      have hmono := (hXstrict (s0 + h) hs2).monotoneOn
      have hτe_lt : exitTime g (s0 + h) - t0 < τ0 + ε' := by
        by_contra hge
        push_neg at hge
        have hleF := hmono hplusmem hτe hge
        linarith
      have hτe_gt : τ0 - ε' < exitTime g (s0 + h) - t0 := by
        by_contra hle
        push_neg at hle
        have hleF := hmono hτe hminusmem hle
        linarith
      rw [Real.dist_eq]
      have habs : |(exitTime g (s0 + h) - t0) - τ0| < ε' := by
        rw [abs_lt]
        constructor <;> linarith
      exact lt_of_lt_of_le habs (le_of_lt hε'lt)
  have hs0_mem2 : s0 ∈ Ioo (s0 - δs2) (s0 + δs2) :=
    ⟨by linarith [hδs2pos], by linarith [hδs2pos]⟩
  have hX_s0_τ0 : X s0 τ0 = xstar := by
    have hcond : t0 + τ0 ≤ exitTime g s0 := by
      rw [show t0 + τ0 = T0 by dsimp [τ0]; ring]
    have hxeq := hX_eq_global s0 hs0_mem2 τ0 hτ0_mem hcond
    rw [hxeq, show t0 + τ0 = T0 by dsimp [τ0]; ring]
  have hFderiv : HasDerivAt (fun τ => (X s0 τ).1 - R) (flowU g s0 T0) τ0 := by
    have hode := (hXode s0 hs0_mem2 τ0 hτ0_mem).hasDerivAt
      (Icc_mem_nhds hτ0_pos hτ0_lt_E)
    have hfst : HasDerivAt (fun τ => (X s0 τ).1)
        ((odeVec g (t0 + τ0) (X s0 τ0)).1) τ0 := by
      simpa using hode.hasFDerivAt.fst.hasDerivAt
    have hsub := hfst.sub_const R
    have hder : (odeVec g (t0 + τ0) (X s0 τ0)).1 = flowU g s0 T0 := by
      rw [hX_s0_τ0, show t0 + τ0 = T0 by dsimp [τ0]; ring]
      rfl
    rwa [hder] at hsub
  have hu : 0 < flowU g s0 T0 := by
    have hJbox : xstar.2 ∈ Jbox :=
      ⟨le_of_lt hJstar_gt,
        le_trans (le_of_lt hJstar_c) (by norm_num [cSplit, jHi] : cSplit ≤ jHi)⟩
    have hH : Hfun g T0 ∈ Hbox := Hfun_bounds hg (le_of_lt hT0pos)
    have h := (uSmall_bounds_ext hJbox hH).1
    have h' : (0 : ℝ) < uSmall xstar.2 (Hfun g T0) := lt_trans (by norm_num) h
    simpa [flowU, xstar] using h'
  have hηcont : ContinuousAt (fun t : ℝ => (Y t).1) τ0 := by
    have hYat : ContinuousAt Y τ0 :=
      hYcont.continuousAt (Icc_mem_nhds hτ0_pos hτ0_lt_E)
    exact hYat.fst
  let ρ : ℝ := δ / 2
  have hρpos : 0 < ρ := by dsimp [ρ]; linarith [hδpos]
  have huniform : ∀ ε > 0, ∃ r > 0, ∀ h : ℝ, h ≠ 0 → |h| < r →
      ∀ t : ℝ, |t - τ0| < ρ →
        |(((X (s0 + h) t).1 - R) - ((X s0 t).1 - R)) / h - (Y t).1| < ε := by
    intro ε hε
    obtain ⟨r, hrpos, hr⟩ := hYunif ε hε
    refine ⟨r, hrpos, ?_⟩
    intro h hh hhr t htabs
    have htIcc : t ∈ Icc 0 E := by
      have hlt := abs_lt.mp htabs
      constructor
      · have hρeq : ρ = δ / 2 := rfl
        linarith [hlt.1, hρeq, hτ0_eq, hδpos]
      · have hρeq : ρ = δ / 2 := rfl
        have hE2 : δ / 2 < E := by linarith [hδ_E4, hEpos, hδpos]
        linarith [hlt.2, hρeq, hτ0_eq, hE2]
    have hnorm := (hr h hh hhr).2 t htIcc
    have hnum : ((X (s0 + h) t).1 - R) - ((X s0 t).1 - R) =
        (X (s0 + h) t).1 - (X s0 t).1 := by ring
    have hle : |(((X (s0 + h) t).1 - R) - ((X s0 t).1 - R)) / h - (Y t).1| ≤
        ‖h⁻¹ • (X (s0 + h) t - X s0 t) - Y t‖ := by
      rw [hnum]
      have := abs_fst_sub_le_norm (h⁻¹ • (X (s0 + h) t - X s0 t)) (Y t)
      simpa [Pi.smul_apply, Prod.fst_sub, smul_eq_mul, div_eq_mul_inv,
        mul_comm, mul_left_comm, mul_assoc] using this
    exact lt_of_le_of_lt hle hnorm
  have hroot_event : ∀ᶠ s in 𝓝 s0,
      (X s (exitTime g s - t0)).1 - R = 0 := by
    have h1 : s0 - δs3 < s0 := by linarith [hδs3pos]
    have h2 : s0 < s0 + δs3 := by linarith [hδs3pos]
    filter_upwards [Ioo_mem_nhds (a := s0 - δs3) (b := s0 + δs3) h1 h2] with s hs
    exact hroot_exit s hs
  have hderiv := hasDerivAt_of_zero_curve
    (F := fun s τ => (X s τ).1 - R)
    (τ := fun s => exitTime g s - t0)
    (s0 := s0) (τ0 := τ0)
    (u := flowU g s0 T0) (ρ := ρ)
    (η := fun t => (Y t).1)
    rfl hτcont hF0 hroot_event hu hFderiv hηcont hρpos huniform
  have hfun_eq : (fun s => (exitTime g s - t0) + t0) = exitTime g := by
    funext s
    ring
  have hfinal : HasDerivAt (fun s => (exitTime g s - t0) + t0)
      (-((Y τ0).1) / flowU g s0 T0) s0 := hderiv.add_const t0
  rw [hfun_eq] at hfinal
  rw [hη_eq] at hfinal
  exact hfinal

end TransonicReaction
