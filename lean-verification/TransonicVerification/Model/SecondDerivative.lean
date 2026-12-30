import TransonicVerification.Model.SecondVariationInstance

/-!
# 二阶可微性：从一阶变分系统到 `E = ∂ₛβ / η`

本模块在 `SecondVariationInstance` 的接口之上补真实流上的二阶可微性。

已证明的内容：

* `hasDerivWithinAt_Icc_of_hasDerivAt_Ioo`：连续到左端点、内部可导且导数在
  左端点有连续延拓的函数在左端点有右导数（用于 `paramEta`/`paramB` 的
  `τ = 0` 处 ODE）；
* `hasDerivAt_deriv_jUp`：`jUp` 在 `(1,R)` 上二次可微，即 `deriv jUp` 在
  `s0` 处可导且导数为 `jUpSecondDeriv s0`；
* 光滑性升级：`uSmallPair` 在扩大盒上 `C³`，`rawVec3` 在 `flowDomain3` 上
  `C³`，`partialJac3` 与 `flowJac` 为 `C²`，因而扩展向量场（四维状态
  `(r,J,η,B)`）为 `C²`，其导数的界与 Lipschitz 常数可在紧盒上一致取出；
* `paramEta`/`paramB` 在 `[0,T]`（`T < exitTime g s`）上关于 `s` 的导数
  一致有界与连续到 `0`（由 `globalState_dist_le` 给出）；
* 扩展系统 ODE 在 `[0,T]` 上（含 `t=0` 的单侧导数）成立，从而
  `exists_secondVariation_derivative` 的全部假设可由真实流满足；
* 主要定理 `exists_secondVariation_derivative_real`：对任意
  `0 < T < exitTime g s0`，真实扩展状态
  `(r,J,η,B) = (globalState, paramEta, paramB)` 关于 `s` 在 `s0` 处可微，
  给出二阶变分轨道 `Z`（满足扩展线性化方程与一致差商收敛）。

尚未在本模块中闭合的部分（诚实列出）：

* 把 `[0,T] ⊂ [0,exitTime g s0)` 上的二阶导数取到 `T ↑ exitTime g s0`，
  即证明 `exitEta g s`、`exitB g s` 关于 `s` 在 `s0` 处可微（这需要在
  移动边界 `t = exitTime g s` 上使用局部解/一致差商论证；当前主定理只
  覆盖每个严格位于出口之前的 `[0,T]`）；
* 由 `Z` 定义 `E = (∂ₛB · η - B · ∂ₛη)/η³`，证明它满足
  `SecondVariationData`（式 (2.4.12) 与初值 `j''(s0)`），并与已有的
  `secondVariationE` 比较；
* 在上述两点完成后，`ExitBetaDerivative g s0 E` 与无条件的
  `ExitGammaData`（`actual_exitGammaData` / `exists_ExitGammaData_at_exit`）
  才会成立；本模块尚未声称这一步。
-/

set_option maxHeartbeats 1600000

noncomputable section

namespace TransonicReaction

open Real Set Filter Function MeasureTheory
open scoped Topology NNReal

/-! ### 左端点处的右导数 -/

/-- 若 `f` 在 `[0,T]` 上连续、在 `(0,T)` 内可导，且导数 `g` 在 `0` 处
有沿 `[0,T]` 的连续延拓，则 `f` 在 `0` 处有右导数且等于 `g 0`。 -/
lemma hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {f g : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T)
    (hfcont : ContinuousOn f (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t)
    (hgcont : ContinuousWithinAt g (Icc 0 T) 0) :
    HasDerivWithinAt f (g 0) (Icc 0 T) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.mp hgcont ε hε
  have hball : Metric.ball (0 : ℝ) (min δ T) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds (0 : ℝ) (lt_min hδpos hT)
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with y hyball hymem
  have hy := hymem
  have hy0 : 0 < y := by
    rcases hy with ⟨hyIcc, hyne⟩
    rcases lt_or_eq_of_le hyIcc.1 with hlt | heq
    · exact hlt
    · exfalso
      exact hyne heq.symm
  have hyT : y ≤ T := hy.1.2
  have hyabs : |y| < min δ T := by
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using hyball
  have hyT' : y < T := by
    rw [abs_of_pos hy0] at hyabs
    exact lt_of_lt_of_le hyabs (min_le_right _ _)
  -- 中值定理给出 `(0,y)` 中的点 `c`，使 `g c` 等于差商
  obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope f g hy0
    (hfcont.mono (Icc_subset_Icc_right hyT))
    (fun x hx => hderiv x ⟨hx.1, lt_of_lt_of_le hx.2 hyT⟩)
  have hslope : slope f 0 y = g c := by
    rw [slope_def_field]
    exact hcEq.symm
  have hcIcc : c ∈ Icc 0 T :=
    ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hyT⟩
  have hylt : y < min δ T := by
    rwa [abs_of_pos hy0] at hyabs
  have hcdist : dist c 0 < min δ T := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact lt_trans hc.2 hylt
  have hbound := hδ hcIcc (lt_of_lt_of_le hcdist (min_le_left _ _))
  rw [hslope]
  exact hbound

/-! ### `jUp` 的二次可微性 -/

/-- `jUp` 的一阶导数公式。 -/
noncomputable def jUpDerivFormula (r : ℝ) : ℝ :=
  2 * ((9 - (Uup r) ^ 2) / 5) / (gamma * r * Uup r)

lemma jUp_hasDerivAt_formula {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) R) :
    HasDerivAt jUp (jUpDerivFormula r) r := by
  have h := jUp_hasDerivAt hr
  have hfun : jUpDerivFormula r =
      2 * ((9 - (Uup r) ^ 2) / 5) / (gamma * r * Uup r) := rfl
  rw [hfun]
  exact h

lemma jUp_deriv_eventuallyEq_formula {s0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    (fun r => deriv jUp r) =ᶠ[𝓝 s0] jUpDerivFormula := by
  have hmem : Ioo (1 : ℝ) R ∈ 𝓝 s0 := isOpen_Ioo.mem_nhds hs0
  filter_upwards [hmem] with r hr
  exact (jUp_hasDerivAt_formula hr).deriv

lemma differentiableAt_jUpDerivFormula {s0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    DifferentiableAt ℝ jUpDerivFormula s0 := by
  have hU : DifferentiableAt ℝ Uup s0 := (Uup_hasDerivAt hs0).differentiableAt
  have hUpos : Uup s0 ≠ 0 := by
    have h := (Uup_mem_Ioo_of_mem_Ioo hs0).1
    linarith
  have hs0pos : s0 ≠ 0 := by linarith [hs0.1]
  have hnum : DifferentiableAt ℝ (fun r : ℝ => 2 * ((9 - (Uup r) ^ 2) / 5)) s0 := by
    have hsq : DifferentiableAt ℝ (fun r : ℝ => (Uup r) ^ 2) s0 := hU.pow 2
    exact (differentiableAt_const (2 : ℝ)).mul
      (((differentiableAt_const (9 : ℝ)).sub hsq).div_const 5)
  have hden : DifferentiableAt ℝ (fun r : ℝ => gamma * r * Uup r) s0 := by
    have hr : DifferentiableAt ℝ (fun r : ℝ => r) s0 := differentiableAt_id
    have h1 : DifferentiableAt ℝ (fun r : ℝ => gamma * r) s0 :=
      hr.const_mul gamma
    exact h1.mul hU
  have hdenne : gamma * s0 * Uup s0 ≠ 0 := by
    have hγ : gamma ≠ 0 := by norm_num [gamma]
    exact mul_ne_zero (mul_ne_zero hγ hs0pos) hUpos
  have hq : DifferentiableAt ℝ
      (fun r : ℝ => 2 * ((9 - (Uup r) ^ 2) / 5) / (gamma * r * Uup r)) s0 :=
    hnum.div hden hdenne
  exact hq

/-- `deriv jUp` 在 `s0` 处可导，导数为 `jUpSecondDeriv s0`。 -/
lemma hasDerivAt_deriv_jUp {s0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    HasDerivAt (fun s => deriv jUp s) (jUpSecondDeriv s0) s0 := by
  have hdiff : DifferentiableAt ℝ (fun r => deriv jUp r) s0 :=
    (differentiableAt_jUpDerivFormula hs0).congr_of_eventuallyEq
      (jUp_deriv_eventuallyEq_formula hs0)
  have h := hdiff.hasDerivAt
  simpa [jUpSecondDeriv] using h

/-! ### 光滑性升级与扩展向量场的导数界 -/

/-- `uSmallPair` 在扩大盒 `Jbig × Hbig` 上为 `C³`（`C²` 的加强版）。 -/
lemma contDiffOn_uSmallPair_three_big :
    ContDiffOn ℝ 3 uSmallPair (Jbig ×ˢ Hbig) := by
  intro p hp
  have hrad : 0 < p.1 ^ 2 - 4 * A * b * p.2 := radicand_pos_big hp.1 hp.2
  have hpoly : ContDiffWithinAt ℝ 3 (fun q : ℝ × ℝ => q.1 ^ 2 - 4 * A * b * q.2)
      (Jbig ×ˢ Hbig) p := by fun_prop
  have hsqrt : ContDiffWithinAt ℝ 3
      (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 - 4 * A * b * q.2))
      (Jbig ×ˢ Hbig) p :=
    hpoly.sqrt (ne_of_gt hrad)
  have hfst : ContDiffWithinAt ℝ 3 (fun q : ℝ × ℝ => q.1) (Jbig ×ˢ Hbig) p := by
    fun_prop
  have hsub : ContDiffWithinAt ℝ 3
      (fun q : ℝ × ℝ => q.1 - Real.sqrt (q.1 ^ 2 - 4 * A * b * q.2))
      (Jbig ×ˢ Hbig) p := hfst.sub hsqrt
  have hdiv := hsub.div_const (2 * A)
  convert hdiv using 1
  ext q
  simp [uSmallPair, uSmall, dDisc]

/-- `rawVec3` 在 `flowDomain3` 上为 `C³`。 -/
lemma contDiffOn_rawVec3_three : ContDiffOn ℝ 3 rawVec3 flowDomain3 := by
  intro p hp
  have hpair : ContDiffWithinAt ℝ 3 (fun q : ℝ × ℝ × ℝ => (q.2.1, q.2.2))
      flowDomain3 p := by fun_prop
  have hbase : ContDiffWithinAt ℝ 3 uSmallPair (Jbig ×ˢ Hbig) (p.2.1, p.2.2) :=
    contDiffOn_uSmallPair_three_big (p.2.1, p.2.2)
      ⟨mem_Jbig_of_mem_flowDomain3 hp, mem_Hbig_of_mem_flowDomain3 hp⟩
  have hu : ContDiffWithinAt ℝ 3 (fun q : ℝ × ℝ × ℝ => uSmall q.2.1 q.2.2)
      flowDomain3 p := by
    have hcomp := hbase.comp p hpair (by
      intro q hq
      exact ⟨mem_Jbig_of_mem_flowDomain3 hq, mem_Hbig_of_mem_flowDomain3 hq⟩)
    simpa [Function.comp_def, uSmallPair] using hcomp
  have hr : ContDiffWithinAt ℝ 3 (fun q : ℝ × ℝ × ℝ => q.1) flowDomain3 p := by
    fun_prop
  have hJ : ContDiffWithinAt ℝ 3 (fun q : ℝ × ℝ × ℝ => q.2.1) flowDomain3 p := by
    fun_prop
  have htwo : ContDiffWithinAt ℝ 3 (fun _ : ℝ × ℝ × ℝ => (2 : ℝ)) flowDomain3 p :=
    contDiffWithinAt_const
  have hprod : ContDiffWithinAt ℝ 3
      (fun q : ℝ × ℝ × ℝ =>
        2 * uSmall q.2.1 q.2.2 * (q.2.1 - uSmall q.2.1 q.2.2)) flowDomain3 p :=
    (htwo.mul hu).mul (hJ.sub hu)
  have hquot : ContDiffWithinAt ℝ 3
      (fun q : ℝ × ℝ × ℝ =>
        2 * uSmall q.2.1 q.2.2 * (q.2.1 - uSmall q.2.1 q.2.2) / q.1) flowDomain3 p :=
    hprod.div hr (by linarith [hp.1.1])
  have hpairuv : ContDiffWithinAt ℝ 3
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

/-- `partialJac3` 在 `flowDomain3` 上为 `C²`。 -/
lemma contDiffOn_partialJac3_two : ContDiffOn ℝ 2 partialJac3 flowDomain3 := by
  have hQ : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ => fderiv ℝ rawVec3 p) flowDomain3 :=
    contDiffOn_rawVec3_three.fderiv_of_isOpen isOpen_flowDomain3 (by norm_num)
  let T : ((ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ)).flip embedFirstTwo
  have hT : ContDiff ℝ 2 T := T.contDiff
  have hcomp := hT.comp_contDiffOn hQ
  refine hcomp.congr ?_
  intro p hp
  simp [partialJac3, T]

/-- 五变量扩展向量场：`(r,J,H,η,B) ↦ (rawVec3(r,J,H), partialJac3(r,J,H)(η,B))`，
其中 `(r,J,H)` 在 `flowDomain3` 中。 -/
noncomputable def extVec5 (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ :=
  let w := rawVec3 q.1
  let v := partialJac3 q.1 q.2
  (w.1, w.2, v.1, v.2)

lemma contDiffOn_extVec5 :
    ContDiffOn ℝ 2 extVec5 (flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
  intro q hq
  have hq1 : q.1 ∈ flowDomain3 := hq.1
  have hproj1 : ContDiffWithinAt ℝ 2
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => q.1)
      (flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ))) q := by fun_prop
  have hproj2 : ContDiffWithinAt ℝ 2
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => q.2)
      (flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ))) q := by fun_prop
  have hraw3 : ContDiffWithinAt ℝ 2 rawVec3 flowDomain3 q.1 :=
    (contDiffOn_rawVec3_three q.1 hq1).of_le (by norm_num)
  have hraw : ContDiffWithinAt ℝ 2
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => rawVec3 q.1)
      (flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ))) q :=
    hraw3.comp q hproj1 (fun x hx => hx.1)
  have hjac2 : ContDiffWithinAt ℝ 2 partialJac3 flowDomain3 q.1 :=
    contDiffOn_partialJac3_two q.1 hq1
  have hjac : ContDiffWithinAt ℝ 2
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => partialJac3 q.1)
      (flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ))) q :=
    hjac2.comp q hproj1 (fun x hx => hx.1)
  have hv : ContDiffWithinAt ℝ 2
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => partialJac3 q.1 q.2)
      (flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ))) q :=
    hjac.clm_apply hproj2
  have hmain := (hraw.fst).prodMk ((hraw.snd).prodMk ((hv.fst).prodMk hv.snd))
  have hEq : extVec5 = fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
      ((rawVec3 x.1).1, (rawVec3 x.1).2, (partialJac3 x.1) x.2) := by
    funext x
    rfl
  rw [hEq]
  exact hmain

/-- 扩展五变量盒。 -/
def extBox5 (C : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
  flowBox3K ×ˢ (Icc (-C) C ×ˢ Icc (-C) C)

lemma isCompact_extBox5 (C : ℝ) : IsCompact (extBox5 C) := by
  unfold extBox5
  exact isCompact_flowBox3K.prod (isCompact_Icc.prod isCompact_Icc)

lemma convex_extBox5 (C : ℝ) : Convex ℝ (extBox5 C) := by
  unfold extBox5
  exact convex_flowBox3K.prod ((convex_Icc _ _).prod (convex_Icc _ _))

/-- 扩展五变量向量场在紧盒 `extBox5 C` 上的导数界与导数 Lipschitz 常数。 -/
lemma extVec5_fderiv_bounds (C : ℝ) :
    ∃ M5 : ℝ, 0 ≤ M5 ∧ ∃ L5 : ℝ, 0 ≤ L5 ∧
      (∀ q ∈ extBox5 C, ‖fderiv ℝ extVec5 q‖ ≤ M5) ∧
      (∀ q ∈ extBox5 C, ∀ q' ∈ extBox5 C,
        ‖fderiv ℝ extVec5 q - fderiv ℝ extVec5 q'‖ ≤ L5 * ‖q - q'‖) := by
  have hopen : IsOpen (flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
    isOpen_flowDomain3.prod isOpen_univ
  have hfder : ContDiffOn ℝ 1 (fun q => fderiv ℝ extVec5 q)
      (flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
    contDiffOn_extVec5.fderiv_of_isOpen hopen (by norm_num)
  have hsub : extBox5 C ⊆ flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ)) :=
    fun q hq => ⟨flowBox3K_subset_flowDomain3 hq.1, trivial⟩
  have hcont : ContinuousOn (fun q => fderiv ℝ extVec5 q) (extBox5 C) :=
    hfder.continuousOn.mono hsub
  obtain ⟨Cb, hCb⟩ := (isCompact_extBox5 C).exists_bound_of_continuousOn hcont
  have hLip : ContDiffOn ℝ 1 (fun q => fderiv ℝ extVec5 q) (extBox5 C) :=
    hfder.mono hsub
  obtain ⟨Ln, hLn⟩ := hLip.exists_lipschitzOnWith one_ne_zero
    (convex_extBox5 C) (isCompact_extBox5 C)
  refine ⟨max Cb 0, le_max_right _ _, (Ln : ℝ), Ln.coe_nonneg, ?_, ?_⟩
  · intro q hq
    exact le_trans (hCb q hq) (le_max_left _ _)
  · intro q hq q' hq'
    have h := hLn.dist_le_mul q hq q' hq'
    simpa [dist_eq_norm] using h

/-- 线性嵌入 `(r,J,η,B) ↦ ((r,J,0),(η,B))`。 -/
noncomputable def extEmbLin :
    (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
  let e1 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let s1 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
  let e2 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp s1
  let s2 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp s1
  let e3 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp s2
  let e4 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp s2
  (e1.prod (e2.prod (0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ))).prod (e3.prod e4)

lemma extEmbLin_apply (z : ℝ × ℝ × ℝ × ℝ) :
    extEmbLin z = ((z.1, z.2.1, (0 : ℝ)), (z.2.2.1, z.2.2.2)) := by
  simp [extEmbLin]

lemma extEmbLin_norm_le_one : ‖extEmbLin‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [extEmbLin_apply]
  simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero, one_mul]
  set R : ℝ := max |z.1| (max |z.2.1| (max |z.2.2.1| |z.2.2.2|))
  have h1 : |z.1| ≤ R := le_max_left _ _
  have h2 : |z.2.1| ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : |z.2.2.1| ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h4 : |z.2.2.2| ≤ R :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h0 : (0 : ℝ) ≤ R := le_trans (abs_nonneg _) h1
  exact max_le (max_le h1 (max_le h2 h0)) (max_le h3 h4)

/-- 仿射嵌入 `z = (r,J,η,B) ↦ ((r,J,Hfun g t),(η,B))`。 -/
noncomputable def extEmb (g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ) :=
  ((z.1, z.2.1, Hfun g t), (z.2.2.1, z.2.2.2))

lemma hasFDerivAt_extEmb (g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (extEmb g t) extEmbLin z := by
  let c : (ℝ × ℝ × ℝ) × (ℝ × ℝ) := (((0 : ℝ), (0 : ℝ), Hfun g t), ((0 : ℝ), (0 : ℝ)))
  have hEq : extEmb g t = fun z => extEmbLin z + c := by
    funext z
    rw [extEmbLin_apply]
    simp [c, extEmb]
  rw [hEq]
  exact (extEmbLin.hasFDerivAt).add_const c

lemma extEmb_mem_extBox5 {g : ℝ → ℝ} {t C : ℝ} (hH : Hfun g t ∈ Hbox)
    {z : ℝ × ℝ × ℝ × ℝ}
    (hz : z.1 ∈ Icc (1 / 2 : ℝ) 2 ∧ z.2.1 ∈ Icc jOne cSplit ∧
      z.2.2.1 ∈ Icc (-C) C ∧ z.2.2.2 ∈ Icc (-C) C) :
    extEmb g t z ∈ extBox5 C := by
  refine ⟨⟨hz.1, hz.2.1, hH⟩, ⟨hz.2.2.1, hz.2.2.2⟩⟩

lemma norm_extEmb_sub_le {g : ℝ → ℝ} (t : ℝ) (z w : ℝ × ℝ × ℝ × ℝ) :
    ‖extEmb g t z - extEmb g t w‖ ≤ ‖z - w‖ := by
  have hdiff : extEmb g t z - extEmb g t w = extEmbLin (z - w) := by
    rw [extEmbLin_apply]
    ext <;> simp [extEmb]
  rw [hdiff]
  calc ‖extEmbLin (z - w)‖ ≤ ‖extEmbLin‖ * ‖z - w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖z - w‖ :=
        mul_le_mul_of_nonneg_right extEmbLin_norm_le_one (norm_nonneg _)
    _ = ‖z - w‖ := by ring

/-- 在 `(z.1,z.2.1,Hfun g t) ∈ flowDomain3` 处，`extendedVec` 的导数等于
五变量场导数与线性嵌入的复合。 -/
lemma fderiv_extendedVec_eq {g : ℝ → ℝ} {t : ℝ} {z : ℝ × ℝ × ℝ × ℝ}
    (hz : (z.1, z.2.1, Hfun g t) ∈ flowDomain3) :
    fderiv ℝ (extendedVec g t) z =
      (fderiv ℝ extVec5 (extEmb g t z)).comp extEmbLin := by
  have hcont : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, Hfun g t)) := by
    fun_prop
  have hopen : IsOpen {z : ℝ × ℝ × ℝ × ℝ | (z.1, z.2.1, Hfun g t) ∈ flowDomain3} :=
    isOpen_flowDomain3.preimage hcont
  have heq : extendedVec g t =ᶠ[𝓝 z] fun w => extVec5 (extEmb g t w) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    have h1 : rawVec3 (w.1, w.2.1, Hfun g t) = odeVec g t (w.1, w.2.1) := rfl
    have h2 : partialJac3 (w.1, w.2.1, Hfun g t) =
        flowJac w.1 w.2.1 (Hfun g t) := partialJac3_eq hw
    simp only [extendedVec, extEmb, extVec5, h1, h2]
  have hmem : extEmb g t z ∈ flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ)) := ⟨hz, trivial⟩
  have hcd : ContDiffAt ℝ 2 extVec5 (extEmb g t z) :=
    contDiffOn_extVec5.contDiffAt
      ((isOpen_flowDomain3.prod isOpen_univ).mem_nhds hmem)
  have hF : HasFDerivAt extVec5 (fderiv ℝ extVec5 (extEmb g t z)) (extEmb g t z) :=
    (hcd.differentiableAt (by norm_num)).hasFDerivAt
  have hE : HasFDerivAt (extEmb g t) extEmbLin z := hasFDerivAt_extEmb g t z
  have hcomp : HasFDerivAt (fun w => extVec5 (extEmb g t w))
      ((fderiv ℝ extVec5 (extEmb g t z)).comp extEmbLin) z := hF.comp z hE
  rw [heq.fderiv_eq]
  exact hcomp.fderiv

/-- 扩展向量场在四维盒上的导数界与导数 Lipschitz 常数，对所有
`t ∈ [0,Tmax]` 一致（只依赖 `C`）。 -/
lemma extendedVec_fderiv_bounds {g : ℝ → ℝ} (hg : HeatBudget g) {C : ℝ} :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ t ∈ Icc 0 Tmax, ∀ z : ℝ × ℝ × ℝ × ℝ,
        (z.1 ∈ Icc (1 / 2 : ℝ) 2 ∧ z.2.1 ∈ Icc jOne cSplit ∧
          z.2.2.1 ∈ Icc (-C) C ∧ z.2.2.2 ∈ Icc (-C) C) →
        ‖fderiv ℝ (extendedVec g t) z‖ ≤ M) ∧
      (∀ t ∈ Icc 0 Tmax, ∀ z w : ℝ × ℝ × ℝ × ℝ,
        (z.1 ∈ Icc (1 / 2 : ℝ) 2 ∧ z.2.1 ∈ Icc jOne cSplit ∧
          z.2.2.1 ∈ Icc (-C) C ∧ z.2.2.2 ∈ Icc (-C) C) →
        (w.1 ∈ Icc (1 / 2 : ℝ) 2 ∧ w.2.1 ∈ Icc jOne cSplit ∧
          w.2.2.1 ∈ Icc (-C) C ∧ w.2.2.2 ∈ Icc (-C) C) →
        ‖fderiv ℝ (extendedVec g t) z - fderiv ℝ (extendedVec g t) w‖ ≤
          L * ‖z - w‖) := by
  obtain ⟨M5, hM5, L5, hL5, hM5b, hL5b⟩ := extVec5_fderiv_bounds C
  refine ⟨M5, L5, hM5, hL5, ?_, ?_⟩
  · intro t ht z hz
    have hH : Hfun g t ∈ Hbox := Hfun_bounds hg ht.1
    have hzd : (z.1, z.2.1, Hfun g t) ∈ flowDomain3 :=
      flowBox3K_subset_flowDomain3 ⟨hz.1, hz.2.1, hH⟩
    rw [fderiv_extendedVec_eq hzd]
    have hq : extEmb g t z ∈ extBox5 C := extEmb_mem_extBox5 hH hz
    calc ‖(fderiv ℝ extVec5 (extEmb g t z)).comp extEmbLin‖
        ≤ ‖fderiv ℝ extVec5 (extEmb g t z)‖ * ‖extEmbLin‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M5 * 1 := by
          gcongr
          · exact hM5b _ hq
          · exact extEmbLin_norm_le_one
      _ = M5 := by ring
  · intro t ht z w hz hw
    have hH : Hfun g t ∈ Hbox := Hfun_bounds hg ht.1
    have hzd : (z.1, z.2.1, Hfun g t) ∈ flowDomain3 :=
      flowBox3K_subset_flowDomain3 ⟨hz.1, hz.2.1, hH⟩
    have hwd : (w.1, w.2.1, Hfun g t) ∈ flowDomain3 :=
      flowBox3K_subset_flowDomain3 ⟨hw.1, hw.2.1, hH⟩
    rw [fderiv_extendedVec_eq hzd, fderiv_extendedVec_eq hwd]
    have hcompdiff :
        (fderiv ℝ extVec5 (extEmb g t z)).comp extEmbLin -
            (fderiv ℝ extVec5 (extEmb g t w)).comp extEmbLin =
          (fderiv ℝ extVec5 (extEmb g t z) -
            fderiv ℝ extVec5 (extEmb g t w)).comp extEmbLin := by
      exact (ContinuousLinearMap.sub_comp _ _ _).symm
    rw [hcompdiff]
    have hq : extEmb g t z ∈ extBox5 C := extEmb_mem_extBox5 hH hz
    have hq' : extEmb g t w ∈ extBox5 C := extEmb_mem_extBox5 hH hw
    calc ‖(fderiv ℝ extVec5 (extEmb g t z) -
            fderiv ℝ extVec5 (extEmb g t w)).comp extEmbLin‖
        ≤ ‖fderiv ℝ extVec5 (extEmb g t z) -
            fderiv ℝ extVec5 (extEmb g t w)‖ * ‖extEmbLin‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (L5 * ‖extEmb g t z - extEmb g t w‖) * 1 := by
          gcongr
          · exact hL5b _ hq _ hq'
          · exact extEmbLin_norm_le_one
      _ ≤ L5 * ‖z - w‖ := by
          have hle := norm_extEmb_sub_le (g := g) t z w
          simpa using mul_le_mul_of_nonneg_left hle hL5

/-! ### `jUp` 的 Lipschitz 性、变分量的统一界与 `t = 0` 处的 ODE -/

lemma jUp_lt_cSplit {s : ℝ} (hs : s ∈ Ioo (1 : ℝ) R) : jUp s < cSplit := by
  have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hR : R ∈ Icc (1 : ℝ) R := ⟨by norm_num [R], le_rfl⟩
  have hlt := jUp_strictMonoOn hsIcc hR hs.2
  rw [jUp_at_R] at hlt
  have h5 := sqrt5_bounds.2
  have hcs : cSplit = 73 / 20 := rfl
  rw [hcs]
  nlinarith [hlt, h5]

lemma jUp_lipschitz_Icc {a b : ℝ} (ha : 1 < a) (hb : b < R) :
    ∀ s1 ∈ Icc a b, ∀ s2 ∈ Icc a b,
      |jUp s1 - jUp s2| ≤ (5 / 7) * |s1 - s2| := by
  have key : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      |jUp u - jUp v| ≤ (5 / 7) * |u - v| := by
    intro u hu v hv huv
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := jUp) (f' := fun x => deriv jUp x) (a := u) (b := v) (C := 5 / 7)
      (fun x hx => by
        have hxIoo : x ∈ Ioo (1 : ℝ) R := by
          refine ⟨?_, ?_⟩
          · exact lt_of_lt_of_le ha (le_trans hu.1 hx.1)
          · exact lt_of_le_of_lt (le_trans hx.2 hv.2) hb
        have hd := jUp_hasDerivAt hxIoo
        exact hd.hasDerivWithinAt.congr_deriv hd.deriv.symm)
      (fun x hx => by
        have hxIoo : x ∈ Ioo (1 : ℝ) R := by
          refine ⟨?_, ?_⟩
          · exact lt_of_lt_of_le ha (le_trans hu.1 hx.1)
          · exact lt_of_le_of_lt (le_trans (le_of_lt hx.2) hv.2) hb
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [(jUp_deriv_bounds hxIoo).1]
        · exact (jUp_deriv_bounds hxIoo).2)
      v ⟨huv, le_rfl⟩
    simpa [abs_sub_comm (jUp u) (jUp v), abs_of_nonpos (sub_nonpos.mpr huv)] using h
  intro s1 h1 s2 h2
  rcases le_total s1 s2 with hle | hle
  · exact key s1 h1 s2 h2 hle
  · have h := key s2 h2 s1 h1 hle
    simpa [abs_sub_comm (jUp s1) (jUp s2), abs_sub_comm s1 s2] using h

lemma abs_deriv_le_of_eventually_bound {f : ℝ → ℝ} {s v C : ℝ}
    (hder : HasDerivAt f v s)
    (hbd : ∀ᶠ y in 𝓝 s, |f y - f s| ≤ C * |y - s|) : |v| ≤ C := by
  have h1 : Tendsto (fun h : ℝ => h⁻¹ • (f (s + h) - f s))
      (𝓝[≠] (0 : ℝ)) (𝓝 v) := hder.tendsto_slope_zero
  have hshift : Tendsto (fun h : ℝ => s + h) (𝓝[≠] (0 : ℝ)) (𝓝 s) := by
    have h0 : Tendsto (fun h : ℝ => s + h) (𝓝 (0 : ℝ)) (𝓝 s) := by
      have hconst : Tendsto (fun _ : ℝ => s) (𝓝 (0 : ℝ)) (𝓝 s) := tendsto_const_nhds
      have hid : Tendsto (fun h : ℝ => h) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := tendsto_id
      simpa using hconst.add hid
    exact h0.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ),
      ‖h⁻¹ • (f (s + h) - f s)‖ ≤ C := by
    filter_upwards [hshift.eventually hbd, self_mem_nhdsWithin] with h hh hne
    have hne' : h ≠ 0 := by simpa using hne
    have hb := hh
    have hhs : s + h - s = h := by ring
    rw [hhs] at hb
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have hpos : 0 < |h| := abs_pos.mpr hne'
    calc |h|⁻¹ * |f (s + h) - f s| ≤ |h|⁻¹ * (C * |h|) := by gcongr
      _ = C := by field_simp [ne_of_gt hpos]
  have h3 := le_of_tendsto (h1.norm) h2
  simpa [Real.norm_eq_abs] using h3

lemma abs_deriv_le_of_lipschitz_Icc {f : ℝ → ℝ} {s v a b C : ℝ}
    (hs : s ∈ Ioo a b) (hder : HasDerivAt f v s)
    (hlip : ∀ y ∈ Icc a b, |f y - f s| ≤ C * |y - s|) : |v| ≤ C := by
  apply abs_deriv_le_of_eventually_bound hder
  filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
  exact hlip y ⟨le_of_lt hy.1, le_of_lt hy.2⟩

/-- 在任意紧子区间 `(a,b) ⊂ (1,R)` 上，`paramEta`、`paramB` 关于 `s` 一致有界
（只要 `t ∈ [0,Tmax]` 位于出口之前）。 -/
lemma paramEta_paramB_abs_le {g : ℝ → ℝ} (hg : HeatBudget g)
    {a b : ℝ} (ha : 1 < a) (hb : b < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioo a b, ∀ t ∈ Icc 0 Tmax, t < exitTime g s →
      |paramEta g s t| ≤ C ∧ |paramB g s t| ≤ C := by
  let C : ℝ := Real.exp ((globalLip : ℝ) * Tmax)
  have hCpos : 0 < C := Real.exp_pos _
  refine ⟨C, hCpos.le, ?_⟩
  intro s hs t ht htexit
  have hsIoo : s ∈ Ioo (1 : ℝ) R := ⟨lt_trans ha hs.1, lt_trans hs.2 hb⟩
  have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
  have hsIcc' : s ∈ Icc a b := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hder1 := globalState_hasDerivAt_fst hsIoo hg ht.1 htexit
  have hder2 := globalState_hasDerivAt_snd hsIoo hg ht.1 htexit
  have hinit_bound : ∀ y ∈ Icc a b,
      dist ((y, jUp y) : ℝ × ℝ) ((s, jUp s) : ℝ × ℝ) ≤ |y - s| := by
    intro y hy
    rw [dist_eq_norm]
    simp only [Prod.norm_def, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · rfl
    · have hj := jUp_lipschitz_Icc ha hb y hy s hsIcc'
      calc |jUp y - jUp s| ≤ (5 / 7) * |y - s| := hj
        _ ≤ 1 * |y - s| := by nlinarith [abs_nonneg (y - s)]
        _ = |y - s| := one_mul _
  have hlip1 : ∀ y ∈ Icc a b,
      |(globalState g y t).1 - (globalState g s t).1| ≤ C * |y - s| := by
    intro y hy
    have hyIoo : y ∈ Ioo (1 : ℝ) R :=
      ⟨lt_of_lt_of_le ha hy.1, lt_of_le_of_lt hy.2 hb⟩
    have hyIcc : y ∈ Icc (1 : ℝ) R := ⟨le_of_lt hyIoo.1, le_of_lt hyIoo.2⟩
    have hdist := globalState_dist_le (g := g) (hg := hg) hyIcc hsIcc t ht
    have habs : |(globalState g y t).1 - (globalState g s t).1| ≤
        dist (globalState g y t) (globalState g s t) := by
      rw [dist_eq_norm]
      exact abs_fst_sub_le_norm _ _
    calc |(globalState g y t).1 - (globalState g s t).1|
        ≤ dist (globalState g y t) (globalState g s t) := habs
      _ ≤ dist ((y, jUp y) : ℝ × ℝ) ((s, jUp s) : ℝ × ℝ) * C := hdist
      _ ≤ |y - s| * C := mul_le_mul_of_nonneg_right (hinit_bound y hy) hCpos.le
      _ = C * |y - s| := by ring
  have hlip2 : ∀ y ∈ Icc a b,
      |(globalState g y t).2 - (globalState g s t).2| ≤ C * |y - s| := by
    intro y hy
    have hyIoo : y ∈ Ioo (1 : ℝ) R :=
      ⟨lt_of_lt_of_le ha hy.1, lt_of_le_of_lt hy.2 hb⟩
    have hyIcc : y ∈ Icc (1 : ℝ) R := ⟨le_of_lt hyIoo.1, le_of_lt hyIoo.2⟩
    have hdist := globalState_dist_le (g := g) (hg := hg) hyIcc hsIcc t ht
    have habs : |(globalState g y t).2 - (globalState g s t).2| ≤
        dist (globalState g y t) (globalState g s t) := by
      rw [dist_eq_norm]
      exact abs_snd_sub_le_norm _ _
    calc |(globalState g y t).2 - (globalState g s t).2|
        ≤ dist (globalState g y t) (globalState g s t) := habs
      _ ≤ dist ((y, jUp y) : ℝ × ℝ) ((s, jUp s) : ℝ × ℝ) * C := hdist
      _ ≤ |y - s| * C := mul_le_mul_of_nonneg_right (hinit_bound y hy) hCpos.le
      _ = C * |y - s| := by ring
  exact ⟨abs_deriv_le_of_lipschitz_Icc hs hder1 hlip1,
    abs_deriv_le_of_lipschitz_Icc hs hder2 hlip2⟩

/-- 出口前的轨道三元组 `(r,J,H)` 落在不变紧盒 `flowBox3K` 中。 -/
lemma globalState_three_mem_flowBox3K {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g)
    {t : ℝ} (ht : t ∈ Icc 0 (exitTime g s)) :
    ((globalState g s t).1, (globalState g s t).2, Hfun g t) ∈ flowBox3K := by
  have hEq : globalState g s t = exitState g s t := globalState_eq_exitState hs hg t ht
  have hspec := exitTime_exitState_spec hs hg
  have hpost := postshock_bounds (exitSolution_postshock hs hg) t ht
  have hr := hspec.r_range t ht
  have hJ := hspec.J_range t ht
  have hH := Hfun_bounds hg ht.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hH⟩
  · rw [hEq]; linarith [hr.1]
  · rw [hEq]; linarith [hr.2, show R ≤ 2 by norm_num [R]]
  · rw [hEq]; exact hJ.1
  · rw [hEq]; exact le_of_lt (lt_trans hpost.2.1 (by norm_num [cSplit]))

/-- `t = 0` 附近 `partialJac3(r,J,H)(η,B)` 随 `t` 连续。 -/
lemma continuousWithinAt_flowJac_apply {g : ℝ → ℝ} {s T : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T ∈ Ioo (0 : ℝ) (exitTime g s)) :
    ContinuousWithinAt
      (fun t => partialJac3 ((globalState g s t).1, (globalState g s t).2, Hfun g t)
        (paramEta g s t, paramB g s t)) (Icc 0 T) 0 := by
  have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hT0pos : 0 < exitTime g s := exitTime_pos_of_mem_Ioo hs hg
  have hTleTmax : T ≤ Tmax :=
    le_trans (le_of_lt hT.2)
      (FirstExitSolution.T_le_Tmax hg (exitTime_exitState_spec hsIcc hg))
  have hGcont : ContinuousWithinAt (globalState g s) (Icc 0 T) 0 :=
    ((globalState_continuousOn hsIcc hg) 0 ⟨le_rfl, le_of_lt Tmax_pos⟩).mono
      (Icc_subset_Icc_right hTleTmax)
  have hHcont : ContinuousWithinAt (Hfun g) (Icc 0 T) 0 :=
    ((Hfun_continuousOn hg (le_of_lt Tmax_pos)) 0 ⟨le_rfl, le_of_lt Tmax_pos⟩).mono
      (Icc_subset_Icc_right hTleTmax)
  have hp : ContinuousWithinAt
      (fun t => ((globalState g s t).1, (globalState g s t).2, Hfun g t))
      (Icc 0 T) 0 :=
    (hGcont.fst).prodMk ((hGcont.snd).prodMk hHcont)
  have hp0mem : ((globalState g s 0).1, (globalState g s 0).2, Hfun g 0) ∈ flowDomain3 := by
    apply flowBox3K_subset_flowDomain3
    exact globalState_three_mem_flowBox3K hsIcc hg ⟨le_rfl, le_of_lt hT0pos⟩
  have hFcont : ContinuousAt partialJac3
      ((globalState g s 0).1, (globalState g s 0).2, Hfun g 0) :=
    ((contDiffOn_partialJac3_two.contDiffAt (isOpen_flowDomain3.mem_nhds hp0mem))).continuousAt
  have hcomp : ContinuousWithinAt
      (fun t => partialJac3 ((globalState g s t).1, (globalState g s t).2, Hfun g t))
      (Icc 0 T) 0 :=
    hFcont.comp_continuousWithinAt
      (f := fun t => ((globalState g s t).1, (globalState g s t).2, Hfun g t)) hp
  have hη : ContinuousWithinAt (paramEta g s) (Icc 0 T) 0 :=
    (paramEta_continuousWithinAt_zero hs hg).mono (Icc_subset_Icc_right (le_of_lt hT.2))
  have hB : ContinuousWithinAt (paramB g s) (Icc 0 T) 0 :=
    (paramB_continuousWithinAt_zero hs hg).mono (Icc_subset_Icc_right (le_of_lt hT.2))
  exact hcomp.clm_apply (hη.prodMk hB)

/-- `partialJac3(r,J,H)(η,B)` 在流盒内等于 `(varEtaDot, varBDot)`。 -/
lemma partialJac3_apply_eq_varDots {g : ℝ → ℝ} {s t : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g)
    (ht : t ∈ Icc 0 (exitTime g s)) :
    partialJac3 ((globalState g s t).1, (globalState g s t).2, Hfun g t)
        (paramEta g s t, paramB g s t) =
      (varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t),
        varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
          (paramEta g s t) (paramB g s t)) := by
  have hbox := globalState_three_mem_flowBox3K hs hg ht
  have hdom := flowBox3K_subset_flowDomain3 hbox
  have hr : 0 < (globalState g s t).1 := by
    have h := hdom.1.1
    linarith
  have hrad : 0 < (globalState g s t).2 ^ 2 - 4 * A * b * (Hfun g t) :=
    radicand_pos_big (mem_Jbig_of_mem_flowDomain3 hdom) (mem_Hbig_of_mem_flowDomain3 hdom)
  rw [partialJac3_eq hdom, flowJac_apply_formula hr hrad]
  ext <;> simp [varEtaDot, varBDot, varA1, varF]
  ring

/-- 二阶变分方程的两个系数在 `t = 0` 处右连续。 -/
lemma continuousWithinAt_secondVariation_rate {g : ℝ → ℝ} {s T : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T ∈ Ioo (0 : ℝ) (exitTime g s)) :
    ContinuousWithinAt
      (fun t => varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t))
      (Icc 0 T) 0 ∧
    ContinuousWithinAt
      (fun t => varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
        (paramEta g s t) (paramB g s t)) (Icc 0 T) 0 := by
  have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hval := continuousWithinAt_flowJac_apply hs hg hT
  have hfun_eq : ∀ t ∈ Icc 0 T,
      partialJac3 ((globalState g s t).1, (globalState g s t).2, Hfun g t)
          (paramEta g s t, paramB g s t) =
        (varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t),
          varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
            (paramEta g s t) (paramB g s t)) := by
    intro t ht
    exact partialJac3_apply_eq_varDots hsIcc hg
      ⟨ht.1, le_of_lt (lt_of_le_of_lt ht.2 hT.2)⟩
  have hval2 : ContinuousWithinAt
      (fun t => (varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t),
        varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
          (paramEta g s t) (paramB g s t))) (Icc 0 T) 0 := by
    refine hval.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hfun_eq t ht).symm
    · exact (hfun_eq 0 ⟨le_rfl, le_of_lt hT.1⟩).symm
  exact ⟨hval2.fst, hval2.snd⟩

lemma paramEta_continuousOn_prefix {g : ℝ → ℝ} {s T : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T < exitTime g s) :
    ContinuousOn (paramEta g s) (Icc 0 T) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    exact (paramEta_continuousWithinAt_zero hs hg).mono (Icc_subset_Icc_right (le_of_lt hT))
  · exact ((paramEta_hasDerivAt hs hg hpos (lt_of_le_of_lt ht.2 hT)).continuousAt).continuousWithinAt

lemma paramB_continuousOn_prefix {g : ℝ → ℝ} {s T : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T < exitTime g s) :
    ContinuousOn (paramB g s) (Icc 0 T) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    exact (paramB_continuousWithinAt_zero hs hg).mono (Icc_subset_Icc_right (le_of_lt hT))
  · exact ((paramB_hasDerivAt hs hg hpos (lt_of_le_of_lt ht.2 hT)).continuousAt).continuousWithinAt

lemma paramEta_hasDerivWithinAt_zero {g : ℝ → ℝ} {s T : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T ∈ Ioo (0 : ℝ) (exitTime g s)) :
    HasDerivWithinAt (paramEta g s)
      (varEtaDot (globalState g s 0).2 (Hfun g 0) (paramB g s 0)) (Icc 0 T) 0 := by
  have hcont : ContinuousOn (paramEta g s) (Icc 0 T) :=
    paramEta_continuousOn_prefix hs hg hT.2
  have hderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (paramEta g s)
        (varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t)) t := by
    intro t ht
    exact paramEta_hasDerivAt hs hg ht.1 (lt_trans ht.2 hT.2)
  exact hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hT.1 hcont hderiv
    (continuousWithinAt_secondVariation_rate hs hg hT).1

lemma paramB_hasDerivWithinAt_zero {g : ℝ → ℝ} {s T : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T ∈ Ioo (0 : ℝ) (exitTime g s)) :
    HasDerivWithinAt (paramB g s)
      (varBDot (globalState g s 0).1 (globalState g s 0).2 (Hfun g 0)
        (paramEta g s 0) (paramB g s 0)) (Icc 0 T) 0 := by
  have hcont : ContinuousOn (paramB g s) (Icc 0 T) :=
    paramB_continuousOn_prefix hs hg hT.2
  have hderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (paramB g s)
        (varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
          (paramEta g s t) (paramB g s t)) t := by
    intro t ht
    have h := paramB_hasDerivAt hs hg ht.1 (lt_trans ht.2 hT.2)
    refine h.congr_deriv ?_
    simp only [flowU, flowA1, flowF, flowW, flowD, varBDot, varA1, varF]
    ring
  exact hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hT.1 hcont hderiv
    (continuousWithinAt_secondVariation_rate hs hg hT).2

lemma paramEta_hasDerivAt_varEtaDot {g : ℝ → ℝ} {s t : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 < t) (ht : t < exitTime g s) :
    HasDerivAt (paramEta g s)
      (varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t)) t := by
  have h := paramEta_hasDerivAt hs hg ht0 ht
  refine h.congr_deriv ?_
  simp [varEtaDot, flowU, flowD]

lemma paramB_hasDerivAt_varBDot {g : ℝ → ℝ} {s t : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 < t) (ht : t < exitTime g s) :
    HasDerivAt (paramB g s)
      (varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
        (paramEta g s t) (paramB g s t)) t := by
  have h := paramB_hasDerivAt hs hg ht0 ht
  refine h.congr_deriv ?_
  simp only [flowU, flowA1, flowF, flowW, flowD, varBDot, varA1, varF]
  ring

/-- 真实扩展状态 `(r,J,η,B)`（按四维右结合元组表示）。 -/
noncomputable def realState (g : ℝ → ℝ) (s t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((globalState g s t).1, (globalState g s t).2, paramEta g s t, paramB g s t)

lemma realState_zero {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    realState g s 0 = (s, jUp s, (1 : ℝ), deriv jUp s) := by
  have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  unfold realState
  rw [globalState_zero hsIcc hg, paramEta_zero hs hg, paramB_zero hs hg]

/-- 四维状态盒 `(r,J,η,B)`。 -/
def fourBox (C : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {z | z.1 ∈ Icc (1 / 2 : ℝ) 2 ∧ z.2.1 ∈ Icc jOne cSplit ∧
    z.2.2.1 ∈ Icc (-C) C ∧ z.2.2.2 ∈ Icc (-C) C}

lemma convex_fourBox (C : ℝ) : Convex ℝ (fourBox C) := by
  intro x hx y hy a b ha hb hab
  exact ⟨(convex_Icc _ _) hx.1 hy.1 ha hb hab,
    (convex_Icc _ _) hx.2.1 hy.2.1 ha hb hab,
    (convex_Icc _ _) hx.2.2.1 hy.2.2.1 ha hb hab,
    (convex_Icc _ _) hx.2.2.2 hy.2.2.2 ha hb hab⟩

lemma differentiableAt_extendedVec {g : ℝ → ℝ} {t : ℝ} {z : ℝ × ℝ × ℝ × ℝ}
    (hz : (z.1, z.2.1, Hfun g t) ∈ flowDomain3) :
    DifferentiableAt ℝ (extendedVec g t) z := by
  have hcont : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, Hfun g t)) := by
    fun_prop
  have hopen : IsOpen {z : ℝ × ℝ × ℝ × ℝ | (z.1, z.2.1, Hfun g t) ∈ flowDomain3} :=
    isOpen_flowDomain3.preimage hcont
  have heq : extendedVec g t =ᶠ[𝓝 z] fun w => extVec5 (extEmb g t w) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    have h1 : rawVec3 (w.1, w.2.1, Hfun g t) = odeVec g t (w.1, w.2.1) := rfl
    have h2 : partialJac3 (w.1, w.2.1, Hfun g t) = flowJac w.1 w.2.1 (Hfun g t) :=
      partialJac3_eq hw
    simp only [extendedVec, extEmb, extVec5, h1, h2]
  have hmem : extEmb g t z ∈ flowDomain3 ×ˢ (Set.univ : Set (ℝ × ℝ)) := ⟨hz, trivial⟩
  have hcd : ContDiffAt ℝ 2 extVec5 (extEmb g t z) :=
    contDiffOn_extVec5.contDiffAt
      ((isOpen_flowDomain3.prod isOpen_univ).mem_nhds hmem)
  have hFdiff : DifferentiableAt ℝ extVec5 (extEmb g t z) := hcd.differentiableAt (by norm_num)
  have hEdiff : DifferentiableAt ℝ (extEmb g t) z :=
    (hasFDerivAt_extEmb g t z).differentiableAt
  have hcomp : DifferentiableAt ℝ (fun w => extVec5 (extEmb g t w)) z :=
    (hFdiff.hasFDerivAt.comp z hEdiff.hasFDerivAt).differentiableAt
  exact hcomp.congr_of_eventuallyEq heq

/-- **真实流上的二阶变分导数**：对任意 `0 < T < exitTime g s0`，扩展状态
`s ↦ (r,J,η,B) = realState g s t` 在 `[0,T]` 上关于 `s` 在 `s0` 处可微，
给出二阶变分轨道 `Z`，其在 `(0,T)` 内满足扩展线性化方程，且差商在
`[0,T]` 上一致收敛。这是 `exists_secondVariation_derivative` 的真实流实例化。 -/
theorem exists_secondVariation_derivative_real {g : ℝ → ℝ} {s0 T : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (hT : T ∈ Ioo (0 : ℝ) (exitTime g s0)) :
    ∃ Z : ℝ → ℝ × ℝ × ℝ × ℝ,
      Z 0 = (1, deriv jUp s0, (0 : ℝ), jUpSecondDeriv s0) ∧
      ContinuousOn Z (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt (fun s => realState g s t) (Z t) s0) ∧
      (∀ t ∈ Ioo 0 T,
        HasDerivAt Z (fderiv ℝ (extendedVec g t) (realState g s0 t) (Z t)) t) ∧
      (∀ ε > 0, ∃ r > 0, ∀ h : ℝ, h ≠ 0 → |h| < r →
        s0 + h ∈ Ioo (1 : ℝ) R ∧
        ∀ t ∈ Icc 0 T,
          ‖h⁻¹ • (realState g (s0 + h) t - realState g s0 t) - Z t‖ < ε) := by
  classical
  have hs0Icc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hTleTmax : T ≤ Tmax :=
    le_trans (le_of_lt hT.2) (FirstExitSolution.T_le_Tmax hg (exitTime_exitState_spec hs0Icc hg))
  let a : ℝ := (1 + s0) / 2
  let b : ℝ := (R + s0) / 2
  have ha : 1 < a := by show 1 < (1 + s0) / 2; linarith [hs0.1]
  have hb : b < R := by show (R + s0) / 2 < R; linarith [hs0.2]
  have hs0ab : s0 ∈ Ioo a b := by
    refine ⟨?_, ?_⟩
    · show (1 + s0) / 2 < s0; linarith [hs0.1]
    · show s0 < (R + s0) / 2; linarith [hs0.2]
  obtain ⟨C, hCnonneg, hCbound⟩ := paramEta_paramB_abs_le (g := g) hg ha hb
  have hev_exit : ∀ᶠ s in 𝓝 s0, T < exitTime g s :=
    (exitTime_hasDerivAt hs0 hg).continuousAt.eventually (Ioi_mem_nhds hT.2)
  obtain ⟨δe, hδepos, hδe⟩ := Metric.mem_nhds_iff.mp hev_exit
  let δ : ℝ := min (min (s0 - a) (b - s0)) (min δe 1)
  have hδpos : 0 < δ := by
    refine lt_min (lt_min ?_ ?_) (lt_min hδepos zero_lt_one)
    · show 0 < s0 - (1 + s0) / 2; linarith [hs0.1]
    · show 0 < (R + s0) / 2 - s0; linarith [hs0.2]
  have hδ_ab1 : δ ≤ s0 - a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_ab2 : δ ≤ b - s0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_e : δ ≤ δe := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmem_ab : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), s ∈ Ioo a b := by
    intro s hs
    refine ⟨?_, ?_⟩ <;> linarith [hs.1, hs.2, hδ_ab1, hδ_ab2]
  have hmem_1R : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), s ∈ Ioo (1 : ℝ) R := by
    intro s hs
    have h := hmem_ab s hs
    constructor
    · linarith [h.1, ha]
    · linarith [h.2, hb]
  have hmem_exit : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), T < exitTime g s := by
    intro s hs
    apply hδe
    rw [Metric.mem_ball, Real.dist_eq]
    have hlt : |s - s0| < δ := by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    exact lt_of_lt_of_le hlt hδ_e
  obtain ⟨M0, L0, hM0, hL0, hMb, hLb⟩ :=
    extendedVec_fderiv_bounds (g := g) hg (C := C)
  let Mn : ℝ≥0 := ⟨M0, hM0⟩
  have hx0 : ∀ s ∈ Ioo (s0 - δ) (s0 + δ),
      realState g s 0 = (s, jUp s, (1 : ℝ), deriv jUp s) := by
    intro s hs
    exact realState_zero (hmem_1R s hs) hg
  have hxsol : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => realState g s t)
        (extendedVec g t (realState g s t)) (Icc 0 T) t := by
    intro s hs t ht
    obtain ⟨hs1, hsR⟩ := hmem_1R s hs
    have hsIoo : s ∈ Ioo (1 : ℝ) R := ⟨hs1, hsR⟩
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
    have hTexit : T < exitTime g s := hmem_exit s hs
    have htexit : t < exitTime g s := lt_of_le_of_lt ht.2 hTexit
    have ht_exit : t ∈ Icc 0 (exitTime g s) := ⟨ht.1, le_of_lt htexit⟩
    have htmax : t ∈ Icc 0 Tmax := ⟨ht.1, le_trans ht.2 hTleTmax⟩
    have hEq_exit : globalState g s t = exitState g s t :=
      globalState_eq_exitState hsIcc hg t ht_exit
    have hspec := exitTime_exitState_spec hsIcc hg
    have hpost := postshock_bounds (exitSolution_postshock hsIcc hg) t ht_exit
    have hrbox : (globalState g s t).1 ∈ Rbox := by
      rw [hEq_exit]; exact hspec.r_range t ht_exit
    have hJbox : (globalState g s t).2 ∈ Jbox := by
      rw [hEq_exit]; exact hspec.J_range t ht_exit
    have hJc : (globalState g s t).2 ≤ cSplit := by
      rw [hEq_exit]
      exact le_of_lt (lt_trans hpost.2.1 (by norm_num [cSplit]))
    have hode_eq : globalVec g t (globalState g s t) = odeVec g t (globalState g s t) :=
      globalVec_eq_odeVec hg htmax hrbox hJbox hJc
    have hG : HasDerivWithinAt (globalState g s)
        (globalVec g t (globalState g s t)) (Icc 0 T) t :=
      (globalState_hasDerivWithinAt hsIcc hg htmax).mono (Icc_subset_Icc_right hTleTmax)
    have hG' : HasDerivWithinAt (globalState g s)
        (odeVec g t (globalState g s t)) (Icc 0 T) t := by
      simpa [hode_eq] using hG
    have hr : HasDerivWithinAt (fun u => (globalState g s u).1)
        ((odeVec g t (globalState g s t)).1) (Icc 0 T) t := by
      simpa using hG'.hasFDerivWithinAt.fst.hasDerivWithinAt
    have hJ : HasDerivWithinAt (fun u => (globalState g s u).2)
        ((odeVec g t (globalState g s t)).2) (Icc 0 T) t := by
      simpa using hG'.hasFDerivWithinAt.snd.hasDerivWithinAt
    have hη : HasDerivWithinAt (paramEta g s)
        (varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t)) (Icc 0 T) t := by
      rcases eq_or_lt_of_le ht.1 with h0 | hpos
      · rw [← h0]
        exact paramEta_hasDerivWithinAt_zero hsIoo hg (T := T) ⟨hT.1, hTexit⟩
      · exact (paramEta_hasDerivAt_varEtaDot hsIoo hg hpos
          (lt_of_le_of_lt ht.2 hTexit)).hasDerivWithinAt
    have hB : HasDerivWithinAt (paramB g s)
        (varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
          (paramEta g s t) (paramB g s t)) (Icc 0 T) t := by
      rcases eq_or_lt_of_le ht.1 with h0 | hpos
      · rw [← h0]
        exact paramB_hasDerivWithinAt_zero hsIoo hg (T := T) ⟨hT.1, hTexit⟩
      · exact (paramB_hasDerivAt_varBDot hsIoo hg hpos
          (lt_of_le_of_lt ht.2 hTexit)).hasDerivWithinAt
    have hηB := hη.prodMk hB
    have hpair := hr.prodMk (hJ.prodMk hηB)
    have hflow_eq : (varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t),
          varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
            (paramEta g s t) (paramB g s t)) =
        flowJac (globalState g s t).1 (globalState g s t).2 (Hfun g t)
          (paramEta g s t, paramB g s t) := by
      have hdom : ((globalState g s t).1, (globalState g s t).2, Hfun g t) ∈ flowDomain3 :=
        flowBox3K_subset_flowDomain3 (globalState_three_mem_flowBox3K hsIcc hg ht_exit)
      rw [← partialJac3_apply_eq_varDots hsIcc hg ht_exit, partialJac3_eq hdom]
    have hflow1 : varEtaDot (globalState g s t).2 (Hfun g t) (paramB g s t) =
        (flowJac (globalState g s t).1 (globalState g s t).2 (Hfun g t)
          (paramEta g s t, paramB g s t)).1 := by
      simpa using congrArg Prod.fst hflow_eq
    have hflow2 : varBDot (globalState g s t).1 (globalState g s t).2 (Hfun g t)
          (paramEta g s t) (paramB g s t) =
        (flowJac (globalState g s t).1 (globalState g s t).2 (Hfun g t)
          (paramEta g s t, paramB g s t)).2 := by
      simpa using congrArg Prod.snd hflow_eq
    refine hpair.congr_deriv ?_
    simp only [extendedVec, realState]
    rw [hflow1, hflow2]
  have hxK : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), ∀ t ∈ Icc 0 T,
      realState g s t ∈ fourBox C := by
    intro s hs t ht
    obtain ⟨hs1, hsR⟩ := hmem_1R s hs
    have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs1, le_of_lt hsR⟩
    have hTexit : T < exitTime g s := hmem_exit s hs
    have htexit : t < exitTime g s := lt_of_le_of_lt ht.2 hTexit
    have ht_exit : t ∈ Icc 0 (exitTime g s) := ⟨ht.1, le_of_lt htexit⟩
    have hbox := globalState_three_mem_flowBox3K hsIcc hg ht_exit
    have hmm := hCbound s (hmem_ab s hs) t ⟨ht.1, le_trans ht.2 hTleTmax⟩ htexit
    refine ⟨hbox.1, hbox.2.1, ?_, ?_⟩
    · exact abs_le.mp hmm.1
    · exact abs_le.mp hmm.2
  have hφ : HasDerivAt (fun s => (s, jUp s, (1 : ℝ), deriv jUp s))
      (1, deriv jUp s0, (0 : ℝ), jUpSecondDeriv s0) s0 := by
    have h1 : HasDerivAt (fun s : ℝ => s) (1 : ℝ) s0 := hasDerivAt_id s0
    have h2 : HasDerivAt jUp (deriv jUp s0) s0 := by
      have h := jUp_hasDerivAt hs0
      rwa [← h.deriv] at h
    have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (0 : ℝ) s0 := hasDerivAt_const _ _
    have h4 : HasDerivAt (fun s : ℝ => deriv jUp s) (jUpSecondDeriv s0) s0 :=
      hasDerivAt_deriv_jUp hs0
    simpa using h1.prodMk (h2.prodMk (h3.prodMk h4))
  have hboxparts : ∀ z ∈ fourBox C,
      z.1 ∈ Icc (1 / 2 : ℝ) 2 ∧ z.2.1 ∈ Icc jOne cSplit ∧
        z.2.2.1 ∈ Icc (-C) C ∧ z.2.2.2 ∈ Icc (-C) C := by
    intro z hz
    exact hz
  have hdiff : ∀ t ∈ Icc 0 T, ∀ z ∈ fourBox C,
      DifferentiableAt ℝ (extendedVec g t) z := by
    intro t ht z hz
    have hz' := hboxparts z hz
    exact differentiableAt_extendedVec (g := g) (t := t) (z := z)
      (flowBox3K_subset_flowDomain3 ⟨hz'.1, hz'.2.1, Hfun_bounds hg ht.1⟩)
  have hAbound : ∀ t ∈ Icc 0 T, ∀ z ∈ fourBox C,
      ‖fderiv ℝ (extendedVec g t) z‖ ≤ (Mn : ℝ) := by
    intro t ht z hz
    have htmax : t ∈ Icc 0 Tmax := ⟨ht.1, le_trans ht.2 hTleTmax⟩
    have h := hMb t htmax z (hboxparts z hz)
    change ‖fderiv ℝ (extendedVec g t) z‖ ≤ M0
    exact h
  have hAlip : ∀ t ∈ Icc 0 T, ∀ z ∈ fourBox C, ∀ w ∈ fourBox C,
      ‖fderiv ℝ (extendedVec g t) z - fderiv ℝ (extendedVec g t) w‖ ≤
        L0 * ‖z - w‖ := by
    intro t ht z hz w hw
    have htmax : t ∈ Icc 0 Tmax := ⟨ht.1, le_trans ht.2 hTleTmax⟩
    exact hLb t htmax z w (hboxparts z hz) (hboxparts w hw)
  obtain ⟨Z, hZ0, hZcont, hZs, hZode, hZunif⟩ :=
    exists_secondVariation_derivative
      (g := g) (s0 := s0) (T := T) (δ := δ)
      (X := fun s t => realState g s t) (K := fourBox C)
      (M := Mn) (L := L0) (hL := hL0) (hδ := hδpos) (hT := hT.1.le)
      (hK := convex_fourBox C) (hx0 := hx0) (hxsol := hxsol) (hxK := hxK)
      (hφ := hφ) (hdiff := hdiff) (hAbound := hAbound) (hAlip := hAlip)
  refine ⟨Z, hZ0, hZcont, hZs, hZode, ?_⟩
  intro ε hε
  obtain ⟨r, hrpos, hr⟩ := hZunif ε hε
  refine ⟨r, hrpos, ?_⟩
  intro h hh hhr
  obtain ⟨hmemδ, hbound⟩ := hr h hh hhr
  exact ⟨hmem_1R (s0 + h) hmemδ, hbound⟩

/-- 推论：对每个 `0 ≤ t < exitTime g s0`，`s ↦ (r,J,η,B)(s,t)` 在 `s0`
处可微（这是把主定理限制到严格位于出口之前的区间的直接结果）。 -/
theorem exists_realState_hasDerivAt {g : ℝ → ℝ} {s0 t : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    (ht0 : 0 ≤ t) (ht : t < exitTime g s0) :
    ∃ Z : ℝ × ℝ × ℝ × ℝ, HasDerivAt (fun s => realState g s t) Z s0 := by
  have hpos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  obtain ⟨T, hT, htT⟩ : ∃ T : ℝ, T ∈ Ioo (0 : ℝ) (exitTime g s0) ∧ t < T := by
    refine ⟨(t + exitTime g s0) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨Z, _, _, hZs, _, _⟩ := exists_secondVariation_derivative_real hs0 hg hT
  exact ⟨Z t, hZs t ⟨ht0, le_of_lt htT⟩⟩

end TransonicReaction
