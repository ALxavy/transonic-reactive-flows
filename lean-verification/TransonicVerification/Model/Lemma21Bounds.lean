import TransonicVerification.Model.UpstreamDeriv

set_option maxHeartbeats 1600000

/-!
# 引理 2.1 的条件化先验界

本模块把论文引理 2.1 的“任意局部解满足统一界”结论条件化证明，不依赖全局存在性。
解由本文件专用的谓词 `PostshockSolution` 给出：它只要求 `r,J` 在 `[0,T]` 上连续、
在 `[0,T)` 上满足波后 ODE，`H` 满足 `H'=g≥0`，以及初始条件与 `r≤R`、`H≤49/10`。

核心步骤：
* 由 `H'=g≥0` 得 `H` 在 `[0,T]` 上单调，从而 `H≥9/2`；
* 用“右侧严格增加 + 上确界”论证证明前向不变性 `jOne ≤ J` 与 `s ≤ r`；
* 在不变集上由角点估计得 `u>0, W>0, r'>0, J'>0`；
* 对 `(J²-bH₀)/r⁴` 与上游的 `(jUp²-bH₀)/r⁴` 分别求导，证明单调不增，
  再由上游初值比较得 `J<343/100`；
* 最后调用 `StateBounds.uW_bounds_of_box` 与 `d_lower_of_box` 得到全部状态界。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

/-- 论文中的常数 `bH₀ = (2/7)(9/2)`。 -/
def cH : ℝ := b * (9 / 2)

lemma cH_eq : cH = 9 / 7 := by norm_num [cH, b]

lemma cH_pos : 0 < cH := by norm_num [cH, b]

/-- 上游函数 `r ↦ (jUp(r)² - bH₀)/r⁴`。 -/
def phiUp (r : ℝ) : ℝ := ((jUp r) ^ 2 - cH) / r ^ 4

/-- 波后函数 `τ ↦ (J(τ)² - bH₀)/r(τ)⁴`。 -/
def psiDown (r J : ℝ → ℝ) : ℝ → ℝ :=
  fun τ => ((J τ) ^ 2 - cH) / (r τ) ^ 4

/-- 引理 2.1 的条件化解谓词（本文件专用）。 -/
structure PostshockSolution (s T : ℝ) (r J H g : ℝ → ℝ) : Prop where
  hs : 1 ≤ s ∧ s ≤ R
  hT : 0 ≤ T
  hg_cont : ContinuousOn g (Set.Ici 0)
  hg_nonneg : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ g τ
  hH_cont : ContinuousOn H (Set.Icc 0 T)
  hH_deriv : ∀ τ ∈ Set.Ioo 0 T, HasDerivAt H (g τ) τ
  hH0 : H 0 = 9 / 2
  hH_upper : ∀ τ ∈ Set.Icc 0 T, H τ ≤ 49 / 10
  hr_cont : ContinuousOn r (Set.Icc 0 T)
  hJ_cont : ContinuousOn J (Set.Icc 0 T)
  hr0 : r 0 = s
  hJ0 : J 0 = jUp s
  hr_upper : ∀ τ ∈ Set.Icc 0 T, r τ ≤ R
  hr_ode : ∀ τ ∈ Set.Ico 0 T,
    HasDerivWithinAt r (uSmall (J τ) (H τ)) (Set.Icc 0 T) τ
  hJ_ode : ∀ τ ∈ Set.Ico 0 T,
    HasDerivWithinAt J
      (2 * uSmall (J τ) (H τ) * (J τ - uSmall (J τ) (H τ)) / r τ)
      (Set.Icc 0 T) τ

/-! ### 导数符号与单调性 -/

lemma antitoneOn_Icc_of_hasDerivWithinAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hle : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (hderiv x hx).differentiableWithinAt.mono Ioo_subset_Icc_self
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt f (f' x) x :=
      (hderiv x hx).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    rw [hd.deriv]
    exact hle x hx

/-- 若在 `[a,b]` 内部某点的右侧导数为正，则在该点右侧严格增加。 -/
lemma exists_gt_right_of_hasDerivWithinAt_pos {f : ℝ → ℝ} {f' T b : ℝ}
    (hb0 : 0 ≤ b)
    (hd : HasDerivWithinAt f f' (Set.Icc 0 T) b) (hf' : 0 < f') :
    ∃ δ > 0, ∀ t, b < t → t < T → t < b + δ → f b < f t := by
  have htend : Tendsto (slope f b) (𝓝[Set.Icc 0 T \ {b}] b) (𝓝 f') :=
    hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hev : ∀ᶠ y in 𝓝[Set.Icc 0 T \ {b}] b, 0 < slope f b y :=
    htend.eventually (isOpen_Ioi.mem_nhds hf')
  have hsub : (Set.Icc 0 T ∩ Set.Ioi b) ⊆ Set.Icc 0 T \ {b} := by
    intro y hy
    exact ⟨hy.1, ne_of_gt hy.2⟩
  have hev' : ∀ᶠ y in 𝓝[Set.Icc 0 T ∩ Set.Ioi b] b, 0 < slope f b y :=
    hev.filter_mono (nhdsWithin_mono b hsub)
  rw [eventually_iff, Metric.mem_nhdsWithin_iff] at hev'
  obtain ⟨δ, hδ, hball⟩ := hev'
  refine ⟨δ, hδ, ?_⟩
  intro t hbt htT htb
  have hmem : t ∈ Set.Icc 0 T ∩ Set.Ioi b :=
    ⟨⟨le_trans hb0 (le_of_lt hbt), le_of_lt htT⟩, hbt⟩
  have hdist : dist t b < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbt)]
    linarith
  have hpos : 0 < slope f b t := hball ⟨by simpa [Metric.mem_ball] using hdist, hmem⟩
  have hdiff : 0 < f t - f b := by
    have hinv : 0 < (t - b)⁻¹ := inv_pos.mpr (sub_pos.mpr hbt)
    have hslope : slope f b t = (t - b)⁻¹ * (f t - f b) := by
      simp [slope, smul_eq_mul]
    rw [hslope] at hpos
    by_contra hle
    push Not at hle
    have : (t - b)⁻¹ * (f t - f b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hinv) hle
    linarith
  linarith

/-- 前向不变性的一般形式：闭集、包含左端点、且在每个内部点有右侧邻域仍留在集合中。 -/
lemma forward_invariant_Icc {A : Set ℝ} {T : ℝ}
    (hAclosed : IsClosed A) (h0 : (0 : ℝ) ∈ A)
    (hright : ∀ b ∈ A, b < T → ∃ δ > 0,
      ∀ t ∈ Set.Icc 0 T, b < t → t < b + δ → t ∈ A) :
    Set.Icc 0 T ⊆ A := by
  intro τ hτ
  by_contra hτA
  let B : Set ℝ := Set.Icc 0 T \ A
  have hBne : B.Nonempty := ⟨τ, hτ, hτA⟩
  have hBdd : BddBelow B := ⟨0, by intro x hx; exact hx.1.1⟩
  let b : ℝ := sInf B
  have hb_ge : 0 ≤ b := le_csInf hBne (by intro x hx; exact hx.1.1)
  have hBne' : B.Nonempty := hBne
  obtain ⟨x0, hx0B⟩ := hBne'
  have hb_le_T : b ≤ T := le_trans (csInf_le hBdd hx0B) hx0B.1.2
  have hbIcc : b ∈ Set.Icc 0 T := ⟨hb_ge, hb_le_T⟩
  have hbA : b ∈ A := by
    by_contra hbnot
    have hbne : b ≠ 0 := by
      intro hb0
      apply hbnot
      rw [hb0]
      exact h0
    have hbpos : 0 < b := lt_of_le_of_ne hb_ge (Ne.symm hbne)
    have hopen : Aᶜ ∈ 𝓝 b := hAclosed.isOpen_compl.mem_nhds hbnot
    rw [Metric.mem_nhds_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen
    let e : ℝ := min ε (b / 2)
    have hepos : 0 < e := lt_min hε (half_pos hbpos)
    have hdiff : |(b - e / 2) - b| < ε := by
      rw [show b - e / 2 - b = -(e / 2) by ring, abs_neg,
        abs_of_pos (half_pos hepos)]
      have hle : e ≤ ε := min_le_left _ _
      linarith
    have hdist : dist (b - e / 2) b < ε := by
      rw [Real.dist_eq]
      exact hdiff
    have htin : b - e / 2 ∈ Metric.ball b ε := by
      simpa [Metric.mem_ball] using hdist
    have htnotA : b - e / 2 ∉ A := by
      intro htA
      exact hball htin htA
    have htIcc : b - e / 2 ∈ Set.Icc 0 T := by
      constructor
      · have hle : e ≤ b / 2 := min_le_right _ _
        linarith
      · have hepos' : 0 < e := hepos
        linarith
    have htB : b - e / 2 ∈ B := ⟨htIcc, htnotA⟩
    have hle' : b ≤ b - e / 2 := csInf_le hBdd htB
    have : 0 < e / 2 := half_pos hepos
    linarith
  by_cases hbT : b < T
  · obtain ⟨δ, hδpos, hδA⟩ := hright b hbA hbT
    have hlt : b < b + δ / 2 := by linarith
    obtain ⟨t, htB, htb⟩ := exists_lt_of_csInf_lt hBne hlt
    have hb_le_t : b ≤ t := csInf_le hBdd htB
    have hbt : b < t := lt_of_le_of_ne hb_le_t (by intro h; apply htB.2; rw [← h]; exact hbA)
    exact htB.2 (hδA t htB.1 hbt (by linarith))
  · have hbTle : T ≤ b := le_of_not_gt hbT
    have hb_eq_T : b = T := le_antisymm hb_le_T hbTle
    obtain ⟨x, hxB⟩ := hBne
    have hb_le_x : b ≤ x := csInf_le hBdd hxB
    have hx_eq_b : x = b := le_antisymm (by rw [hb_eq_T]; exact hxB.1.2) hb_le_x
    exact hxB.2 (by rw [hx_eq_b]; exact hbA)

/-! ### 静态正性 -/

lemma u_W_pos_and_d_pos {Jv Hv : ℝ} (hJ : jOne ≤ Jv)
    (hHlo : (9 / 2 : ℝ) ≤ Hv) (hHhi : Hv ≤ 49 / 10) :
    0 < dDisc Jv Hv ∧ 0 < uSmall Jv Hv ∧ 0 < Jv - uSmall Jv Hv := by
  have hd : (869 / 1000 : ℝ) < dDisc Jv Hv := d_lower_of_box hJ hHhi
  have hdpos : 0 < dDisc Jv Hv := lt_trans (by norm_num) hd
  have hJpos : 0 < Jv := lt_of_lt_of_le jOne_pos hJ
  have hHpos : 0 < Hv := by linarith
  have hu_eq := uSmall_eq_rational hJ hHhi
  have hden : 0 < Jv + dDisc Jv Hv := by positivity
  have hu : 0 < uSmall Jv Hv := by
    rw [hu_eq]
    have hnum : 0 < 2 * b * Hv := by
      have hb : 0 < b := b_pos
      positivity
    exact div_pos hnum hden
  have hW : 0 < Jv - uSmall Jv Hv := by
    rw [W_eq_linear Jv Hv]
    have : 0 < 5 * Jv + 7 * dDisc Jv Hv := by positivity
    positivity
  exact ⟨hdpos, hu, hW⟩

/-! ### 焓函数的单调性与下界 -/

lemma H_lower {s T : ℝ} {r J H g : ℝ → ℝ} (h : PostshockSolution s T r J H g) :
    ∀ τ ∈ Set.Icc 0 T, (9 / 2 : ℝ) ≤ H τ := by
  have hmono : MonotoneOn H (Set.Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) h.hH_cont
    · intro x hx
      rw [interior_Icc] at hx
      exact (h.hH_deriv x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact h.hg_nonneg x (le_of_lt hx.1)
  intro τ hτ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, h.hT⟩
  have hm := hmono h0 hτ hτ.1
  simpa [h.hH0] using hm

/-! ### 上游支在入口端的连续性 -/

lemma Uup_tendsto_one_Icc : Tendsto Uup (𝓝[Set.Icc (1 : ℝ) R] 1) (𝓝 (2 : ℝ)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact lt_of_lt_of_le ha (Uup_mem hr).1
  · intro a ha
    by_cases hsqrt : a ≤ Real.sqrt 5
    · by_cases heq : a = Real.sqrt 5
      · subst heq
        have hR : (1 : ℝ) < R := by norm_num [R]
        have hmem : Set.Iio R ∈ 𝓝[Set.Icc (1 : ℝ) R] 1 :=
          mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hR)
        filter_upwards [self_mem_nhdsWithin, hmem] with r hr hrR
        have hlt : Uup r < Uup R :=
          Uup_strictMonoOn hr (by constructor <;> norm_num [R]) hrR
        rwa [Uup_at_R] at hlt
      · have halt : a < Real.sqrt 5 := lt_of_le_of_ne hsqrt heq
        have hFa : F0 a < 4 := by
          have hmema : a ∈ Set.Icc (2 : ℝ) (Real.sqrt 5) :=
            ⟨le_of_lt ha, le_of_lt halt⟩
          have hmem2 : (2 : ℝ) ∈ Set.Icc (2 : ℝ) (Real.sqrt 5) :=
            ⟨le_rfl, two_le_sqrt_five⟩
          have hlt := F0_strictAntiOn hmem2 hmema ha
          simpa [F0_at_two] using hlt
        have hycont : ContinuousAt (fun r : ℝ => 4 / r ^ 4) 1 := by
          have hden : ContinuousAt (fun r : ℝ => r ^ 4) 1 := by fun_prop
          exact continuousAt_const.div hden
            (pow_ne_zero 4 (one_ne_zero : (1 : ℝ) ≠ 0))
        have hytend : Tendsto (fun r : ℝ => 4 / r ^ 4)
            (𝓝[Set.Icc (1 : ℝ) R] 1) (𝓝 (4 : ℝ)) := by
          have hlim : Tendsto (fun r : ℝ => 4 / r ^ 4) (𝓝 (1 : ℝ)) (𝓝 (4 : ℝ)) := by
            simpa using hycont.tendsto
          exact hlim.mono_left nhdsWithin_le_nhds
        have hyev : ∀ᶠ r in 𝓝[Set.Icc (1 : ℝ) R] 1, F0 a < 4 / r ^ 4 :=
          hytend.eventually (isOpen_Ioi.mem_nhds (by simpa using hFa))
        filter_upwards [self_mem_nhdsWithin, hyev] with r hr hyr
        by_contra hge
        push Not at hge
        have hUm := Uup_mem hr
        rcases lt_or_eq_of_le hge with hlt | heqU
        · have hmema : a ∈ Set.Icc (2 : ℝ) (Real.sqrt 5) :=
            ⟨le_of_lt ha, le_of_lt halt⟩
          have hFa' : F0 (Uup r) < F0 a := F0_strictAntiOn hmema hUm hlt
          rw [Uup_spec hr] at hFa'
          linarith
        · rw [← Uup_spec hr] at hyr
          rw [heqU] at hyr
          exact lt_irrefl _ hyr
    · have hgt : Real.sqrt 5 < a := lt_of_not_ge hsqrt
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact lt_of_le_of_lt (Uup_mem hr).2 hgt

lemma jUp_tendsto_one : Tendsto jUp (𝓝[Set.Icc (1 : ℝ) R] 1) (𝓝 jOne) := by
  have hj : ContinuousAt j (2 : ℝ) :=
    (j_hasDerivAt (by norm_num : (2 : ℝ) ≠ 0)).continuousAt
  have hcomp : Tendsto (fun r : ℝ => j (Uup r)) (𝓝[Set.Icc (1 : ℝ) R] 1) (𝓝 (j 2)) :=
    hj.tendsto.comp Uup_tendsto_one_Icc
  have hj2 : j 2 = jOne := by rw [j_one]; rfl
  rw [hj2] at hcomp
  unfold jUp
  exact hcomp

/-! ### 上游单调量 `(jUp² - bH₀)/r⁴` -/

lemma phiUp_hasDerivAt {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) R) :
    HasDerivAt phiUp (4 * (cH - jUp r * Uup r) / r ^ 5) r := by
  unfold phiUp
  have hrpos : 0 < r := by linarith [hr.1]
  have hderiv_j : HasDerivAt jUp (2 * (jUp r - Uup r) / r) r := by
    have h := jUp_hasDerivAt hr
    have hd1 : deriv jUp r = 2 * ((9 - (Uup r) ^ 2) / 5) / (gamma * r * Uup r) := h.deriv
    have hd2 : deriv jUp r = 2 * (jUp r - Uup r) / r := jUp_deriv_eq hr
    have heq : 2 * ((9 - (Uup r) ^ 2) / 5) / (gamma * r * Uup r) =
        2 * (jUp r - Uup r) / r := by rw [← hd1, hd2]
    exact h.congr_deriv heq
  have hnum : HasDerivAt (fun x : ℝ => (jUp x) ^ 2 - cH)
      (2 * jUp r * (2 * (jUp r - Uup r) / r)) r := by
    have hp : HasDerivAt (fun x : ℝ => (jUp x) ^ 2)
        (2 * (jUp r) ^ (2 - 1) * (2 * (jUp r - Uup r) / r)) r :=
      hderiv_j.pow 2
    have := hp.sub_const cH
    simpa using this
  have hden : HasDerivAt (fun x : ℝ => x ^ 4) (4 * r ^ 3) r := by
    simpa using (hasDerivAt_pow 4 r)
  have hq := hnum.div hden (pow_ne_zero 4 hrpos.ne')
  refine hq.congr_deriv ?_
  field_simp [hrpos.ne']
  ring

lemma phiUp_antitoneOn_Ioo : AntitoneOn phiUp (Set.Ioo (1 : ℝ) R) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 1 R)
  · intro x hx
    exact (phiUp_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (phiUp_hasDerivAt hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(phiUp_hasDerivAt hx).deriv]
    have hxpos : 0 < x := by linarith [hx.1]
    have hU := Uup_mem_Ioo_of_mem_Ioo hx
    have hUpos : 0 < Uup x := by linarith [hU.1]
    have hprod : jUp x * Uup x = A * (Uup x) ^ 2 + cH := by
      unfold jUp j cH
      field_simp [hUpos.ne']
    have hge : cH ≤ jUp x * Uup x := by
      have hA : 0 ≤ A * (Uup x) ^ 2 := mul_nonneg A_nonneg (sq_nonneg _)
      rw [hprod]
      linarith
    have hnum : 4 * (cH - jUp x * Uup x) ≤ 0 := by nlinarith
    have hden : 0 < x ^ 5 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)

lemma phiUp_one_eq : phiUp 1 = jOne ^ 2 - cH := by
  unfold phiUp
  rw [jUp_one]
  norm_num

lemma phiUp_at_R_le : phiUp R ≤ phiUp 1 := by
  have hjR : (jUp R) ^ 2 = 1521 / 245 := by
    unfold jUp
    rw [Uup_at_R]
    exact j_at_R_sq
  rw [phiUp_one_eq]
  unfold phiUp
  rw [hjR]
  norm_num [R, cH, b, jOne]

lemma phiUp_le_one {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) R) :
    phiUp s ≤ phiUp 1 := by
  rcases eq_or_lt_of_le hs.1 with h1 | hgt
  · rw [← h1]
  · by_cases hsR : s = R
    · rw [hsR]
      exact phiUp_at_R_le
    · have hsIoo : s ∈ Set.Ioo (1 : ℝ) R := ⟨hgt, lt_of_le_of_ne hs.2 hsR⟩
      have hanti := phiUp_antitoneOn_Ioo
      have hsub : Set.Ioo (1 : ℝ) R ⊆ Set.Icc (1 : ℝ) R :=
        fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hJ : Tendsto jUp (𝓝[Set.Ioo (1 : ℝ) R] 1) (𝓝 jOne) :=
        jUp_tendsto_one.mono_left (nhdsWithin_mono 1 hsub)
      have hφtend : Tendsto phiUp (𝓝[Set.Ioo (1 : ℝ) R] 1) (𝓝 (phiUp 1)) := by
        have hid : Tendsto (fun r : ℝ => r) (𝓝[Set.Ioo (1 : ℝ) R] 1) (𝓝 (1 : ℝ)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have hnum : Tendsto (fun r : ℝ => (jUp r) ^ 2 - cH)
            (𝓝[Set.Ioo (1 : ℝ) R] 1) (𝓝 (jOne ^ 2 - cH)) :=
          (hJ.pow 2).sub tendsto_const_nhds
        have hden : Tendsto (fun r : ℝ => r ^ 4)
            (𝓝[Set.Ioo (1 : ℝ) R] 1) (𝓝 ((1 : ℝ) ^ 4)) :=
          hid.pow 4
        have hquot : Tendsto (fun r : ℝ => ((jUp r) ^ 2 - cH) / r ^ 4)
            (𝓝[Set.Ioo (1 : ℝ) R] 1) (𝓝 (jOne ^ 2 - cH)) := by
          have h := hnum.div hden
            (pow_ne_zero 4 (one_ne_zero : (1 : ℝ) ≠ 0))
          have hfun : ((fun r : ℝ => (jUp r) ^ 2 - cH) / (fun r : ℝ => r ^ 4)) =
              (fun r : ℝ => ((jUp r) ^ 2 - cH) / r ^ 4) := by
            ext r
            rfl
          rw [hfun] at h
          simpa using h
        have hphi1 : phiUp 1 = jOne ^ 2 - cH := phiUp_one_eq
        rw [hphi1]
        change Tendsto (fun r : ℝ => ((jUp r) ^ 2 - cH) / r ^ 4)
          (𝓝[Set.Ioo (1 : ℝ) R] 1) (𝓝 (jOne ^ 2 - cH))
        exact hquot
      have hev : ∀ᶠ t in 𝓝[Set.Ioo (1 : ℝ) R] 1, phiUp s ≤ phiUp t := by
        have hmem : ∀ᶠ t in 𝓝[Set.Ioo (1 : ℝ) R] 1, t < s := by
          have hopen : Set.Iio s ∈ 𝓝 (1 : ℝ) := isOpen_Iio.mem_nhds hgt
          exact eventually_iff.mpr (mem_nhdsWithin_of_mem_nhds hopen)
        filter_upwards [self_mem_nhdsWithin, hmem] with t ht hts
        exact hanti ht hsIoo (le_of_lt hts)
      haveI : NeBot (𝓝[Set.Ioo (1 : ℝ) R] 1) := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        rw [closure_Ioo (by norm_num [R] : (1 : ℝ) ≠ R)]
        exact ⟨le_rfl, le_of_lt (by norm_num [R] : (1 : ℝ) < R)⟩
      exact ge_of_tendsto hφtend hev

/-! ### 前向不变性：`J ≥ jOne` 与 `r ≥ s` -/

lemma postshock_invariant {s T : ℝ} {r J H g : ℝ → ℝ}
    (h : PostshockSolution s T r J H g) :
    ∀ τ ∈ Set.Icc 0 T, jOne ≤ J τ ∧ s ≤ r τ := by
  let A : Set ℝ := {τ | τ ∈ Set.Icc 0 T ∧ jOne ≤ J τ ∧ s ≤ r τ}
  have hAclosed : IsClosed A := by
    have h1 : IsClosed (Set.Icc (0 : ℝ) T ∩ J ⁻¹' Set.Ici jOne) :=
      h.hJ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have h2 : IsClosed (Set.Icc (0 : ℝ) T ∩ r ⁻¹' Set.Ici s) :=
      h.hr_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have h12 : IsClosed ((Set.Icc (0 : ℝ) T ∩ J ⁻¹' Set.Ici jOne) ∩
        (Set.Icc (0 : ℝ) T ∩ r ⁻¹' Set.Ici s)) := h1.inter h2
    convert h12 using 1
    ext τ
    simp [A, and_left_comm, and_comm]
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, h.hT⟩, ?_, ?_⟩
    · rw [h.hJ0]
      exact jUp_ge_jOne ⟨h.hs.1, h.hs.2⟩
    · rw [h.hr0]
  have hright : ∀ b ∈ A, b < T → ∃ δ > 0,
      ∀ t ∈ Set.Icc 0 T, b < t → t < b + δ → t ∈ A := by
    intro b hbA hbT
    have hbIcc : b ∈ Set.Icc 0 T := hbA.1
    have hbJ : jOne ≤ J b := hbA.2.1
    have hbr : s ≤ r b := hbA.2.2
    have hbIco : b ∈ Set.Ico 0 T := ⟨hbIcc.1, hbT⟩
    have hHlo : (9 / 2 : ℝ) ≤ H b := H_lower h b hbIcc
    have hHhi : H b ≤ 49 / 10 := h.hH_upper b hbIcc
    have hpos := u_W_pos_and_d_pos hbJ hHlo hHhi
    have hrpos : 0 < r b := by linarith [h.hs.1, hbr]
    have hJderiv_pos :
        0 < 2 * uSmall (J b) (H b) * (J b - uSmall (J b) (H b)) / r b := by
      have hu : 0 < uSmall (J b) (H b) := hpos.2.1
      have hW : 0 < J b - uSmall (J b) (H b) := hpos.2.2
      positivity
    obtain ⟨δJ, hδJpos, hδJ⟩ :=
      exists_gt_right_of_hasDerivWithinAt_pos hbIcc.1 (h.hJ_ode b hbIco) hJderiv_pos
    obtain ⟨δr, hδrpos, hδr⟩ :=
      exists_gt_right_of_hasDerivWithinAt_pos hbIcc.1 (h.hr_ode b hbIco) hpos.2.1
    refine ⟨min (min δJ δr) (T - b), ?_, ?_⟩
    · exact lt_min (lt_min hδJpos hδrpos) (sub_pos.mpr hbT)
    · intro t htIcc hbt htb
      have hδJle : min (min δJ δr) (T - b) ≤ δJ :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      have hδrle : min (min δJ δr) (T - b) ≤ δr :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      have hδTle : min (min δJ δr) (T - b) ≤ T - b := min_le_right _ _
      have htT : t < T := by linarith
      have hJt : jOne < J t :=
        lt_of_le_of_lt hbJ (hδJ t hbt htT (by linarith))
      have hrt : s < r t :=
        lt_of_le_of_lt hbr (hδr t hbt htT (by linarith))
      exact ⟨htIcc, le_of_lt hJt, le_of_lt hrt⟩
  intro τ hτ
  have hτA : τ ∈ A := forward_invariant_Icc hAclosed h0A hright hτ
  exact ⟨hτA.2.1, hτA.2.2⟩

/-! ### 波后单调量 `(J² - bH₀)/r⁴` -/

lemma psiDown_hasDerivAt {r J : ℝ → ℝ} {τ u : ℝ} (hrpos : 0 < r τ)
    (hJ : HasDerivAt J (2 * u * (J τ - u) / r τ) τ)
    (hr : HasDerivAt r u τ) :
    HasDerivAt (psiDown r J) (4 * u * (cH - J τ * u) / (r τ) ^ 5) τ := by
  unfold psiDown
  have hnum : HasDerivAt (fun x : ℝ => (J x) ^ 2 - cH)
      (2 * J τ * (2 * u * (J τ - u) / r τ)) τ := by
    have hp : HasDerivAt (fun x : ℝ => (J x) ^ 2)
        (2 * (J τ) ^ (2 - 1) * (2 * u * (J τ - u) / r τ)) τ := hJ.pow 2
    have hsub := hp.sub_const cH
    simpa using hsub
  have hden : HasDerivAt (fun x : ℝ => (r x) ^ 4) (4 * (r τ) ^ 3 * u) τ := by
    have h := hr.pow 4
    have hfun : (r ^ 4 : ℝ → ℝ) = fun x : ℝ => (r x) ^ 4 := by
      ext x
      rfl
    rw [hfun] at h
    simpa using h
  have hq := hnum.div hden (pow_ne_zero 4 hrpos.ne')
  refine hq.congr_deriv ?_
  field_simp [hrpos.ne']
  ring

lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hderiv : ∀ x ∈ Set.Ioo 0 T, ∃ f', HasDerivAt f f' x ∧ f' ≤ 0) :
    AntitoneOn f (Set.Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hf
  · intro x hx
    rw [interior_Icc] at hx ⊢
    obtain ⟨f', hf', _⟩ := hderiv x hx
    exact hf'.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨f', hf', hle⟩ := hderiv x hx
    rw [hf'.deriv]
    exact hle

lemma psiDown_antitone {s T : ℝ} {r J H g : ℝ → ℝ}
    (h : PostshockSolution s T r J H g) :
    AntitoneOn (psiDown r J) (Set.Icc 0 T) := by
  have hP := postshock_invariant h
  have hrpos : ∀ x ∈ Set.Icc 0 T, 0 < r x := by
    intro x hx
    have := (hP x hx).2
    linarith [h.hs.1, this]
  apply antitoneOn_Icc_of_hasDerivAt_nonpos
  · unfold psiDown
    have hnum : ContinuousOn (fun x : ℝ => (J x) ^ 2 - cH) (Set.Icc 0 T) :=
      (h.hJ_cont.pow 2).sub continuousOn_const
    have hden : ContinuousOn (fun x : ℝ => (r x) ^ 4) (Set.Icc 0 T) := h.hr_cont.pow 4
    exact hnum.div hden (fun x hx => pow_ne_zero 4 (hrpos x hx).ne')
  · intro x hx
    have hxIcc : x ∈ Set.Icc 0 T := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hxIco : x ∈ Set.Ico 0 T := ⟨le_of_lt hx.1, hx.2⟩
    have hrx : 0 < r x := hrpos x hxIcc
    have hJd : HasDerivAt J
        (2 * uSmall (J x) (H x) * (J x - uSmall (J x) (H x)) / r x) x :=
      (h.hJ_ode x hxIco).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hrd : HasDerivAt r (uSmall (J x) (H x)) x :=
      (h.hr_ode x hxIco).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    refine ⟨4 * uSmall (J x) (H x) * (cH - J x * uSmall (J x) (H x)) / (r x) ^ 5,
      psiDown_hasDerivAt hrx hJd hrd, ?_⟩
    have hxP := hP x hxIcc
    have hHlo : (9 / 2 : ℝ) ≤ H x := H_lower h x hxIcc
    have hHhi : H x ≤ 49 / 10 := h.hH_upper x hxIcc
    have hu : 0 < uSmall (J x) (H x) := (u_W_pos_and_d_pos hxP.1 hHlo hHhi).2.1
    have hquad := smallRoot_satisfies_quadratic (J x) (H x)
      (radicand_nonneg_of_box hxP.1 hHhi)
    have hJu_ge : cH ≤ J x * uSmall (J x) (H x) := by
      have hbH : b * (9 / 2) ≤ b * H x :=
        mul_le_mul_of_nonneg_left hHlo (le_of_lt b_pos)
      have hAu2 : 0 ≤ A * (uSmall (J x) (H x)) ^ 2 :=
        mul_nonneg A_nonneg (sq_nonneg _)
      have hcH : cH = b * (9 / 2) := rfl
      nlinarith [hquad, hAu2, hbH]
    have hnum : 4 * uSmall (J x) (H x) * (cH - J x * uSmall (J x) (H x)) ≤ 0 := by
      have hle : cH - J x * uSmall (J x) (H x) ≤ 0 := by linarith
      have hnonneg : 0 ≤ 4 * uSmall (J x) (H x) := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hnonneg hle
    have hden : 0 < (r x) ^ 5 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)

/-! ### 引理 2.1 的六个统一界 -/

theorem postshock_bounds {s T : ℝ} {r J H g : ℝ → ℝ}
    (h : PostshockSolution s T r J H g) :
    ∀ τ ∈ Set.Icc 0 T,
      jOne ≤ J τ ∧
      J τ < 343 / 100 ∧
      (869 / 1000 : ℝ) < dDisc (J τ) (H τ) ∧
      (41 / 100 : ℝ) < uSmall (J τ) (H τ) ∧
      uSmall (J τ) (H τ) < (87 / 100 : ℝ) ∧
      (1489 / 1000 : ℝ) < J τ - uSmall (J τ) (H τ) := by
  have hP := postshock_invariant h
  have hpsi := psiDown_antitone h
  intro τ hτ
  have hτP := hP τ hτ
  have hJlo : jOne ≤ J τ := hτP.1
  have hrlo : s ≤ r τ := hτP.2
  have hrpos : 0 < r τ := by linarith [h.hs.1, hrlo]
  have hHlo : (9 / 2 : ℝ) ≤ H τ := H_lower h τ hτ
  have hHhi : H τ ≤ 49 / 10 := h.hH_upper τ hτ
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, h.hT⟩
  have hψle : psiDown r J τ ≤ psiDown r J 0 := hpsi h0mem hτ hτ.1
  have hψ0 : psiDown r J 0 = phiUp s := by
    unfold psiDown phiUp
    rw [h.hJ0, h.hr0]
  have hphi_le : phiUp s ≤ phiUp 1 := phiUp_le_one ⟨h.hs.1, h.hs.2⟩
  have hψle' : ((J τ) ^ 2 - cH) / (r τ) ^ 4 ≤ jOne ^ 2 - cH := by
    calc
      ((J τ) ^ 2 - cH) / (r τ) ^ 4 = psiDown r J τ := rfl
      _ ≤ psiDown r J 0 := hψle
      _ = phiUp s := hψ0
      _ ≤ phiUp 1 := hphi_le
      _ = jOne ^ 2 - cH := phiUp_one_eq
  have hr4pos : 0 < (r τ) ^ 4 := by positivity
  have hbase : (J τ) ^ 2 - cH ≤ (jOne ^ 2 - cH) * (r τ) ^ 4 := by
    rw [div_le_iff₀ hr4pos] at hψle'
    exact hψle'
  have hJsq_le : (J τ) ^ 2 ≤ cH + (jOne ^ 2 - cH) * (r τ) ^ 4 := by linarith
  have hcoef : 0 ≤ jOne ^ 2 - cH := by norm_num [jOne, cH, b]
  have hrpow_le : (r τ) ^ 4 ≤ R ^ 4 :=
    pow_le_pow_left₀ (le_of_lt hrpos) (h.hr_upper τ hτ) 4
  have hJsq_R : (J τ) ^ 2 ≤ cH + (jOne ^ 2 - cH) * R ^ 4 := by
    have := mul_le_mul_of_nonneg_left hrpow_le hcoef
    linarith
  have hglob : cH + (jOne ^ 2 - cH) * R ^ 4 < (343 / 100) ^ 2 := by
    have hg := global_J_sq_upper
    have h343 : (3.43 : ℝ) = 343 / 100 := by norm_num
    rw [h343] at hg
    simpa [cH, jOne] using hg
  have hJsq_lt : (J τ) ^ 2 < (343 / 100) ^ 2 := lt_of_le_of_lt hJsq_R hglob
  have hJhi : J τ < 343 / 100 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 343 / 100) hJsq_lt
  have huW := uW_bounds_of_box hJlo hJhi hHlo hHhi
  have hd := d_lower_of_box hJlo hHhi
  exact ⟨hJlo, hJhi, hd, huW.1, huW.2.1, huW.2.2⟩

end TransonicReaction
