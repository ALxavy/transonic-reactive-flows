import TransonicVerification.Construction.PeakEstimates

set_option maxHeartbeats 1600000

/-!
# 第 3 章：极值的存在、位置与次序

本模块在 `PeakEstimates` 已有的放热率端点估计与区间导数估计之上，形式化论文
命题 3.1（极值个数、位置与严格单调区间）和引理 3.2（极值高度与严格嵌套）。

真实 ODE 层尚未给出对所有交点的 `ExitGammaData` 实例，因此这里用
`ExtremumData` 与 `PressureCurve` 两个显式接口把尚未实例化的 Γ 层估计隔离出来：

* `ExtremumData n` 给出阈值函数 `Γ : ℝ → ℝ`，要求短时 `10 < Γ < 153/10`、
  全局 `Γ > 15/2`，以及在每个交点 `gChain n t = Γ t` 处
  `Γ` 可微且 `0 < Γ'(t) < 90`；
* `PressureCurve D T` 给出压力曲线 `P` 与系数 `a`，要求 `T > 4 t_{n-1}`、
  `a > 0` 于 `[0,T]`、`a` 连续，并满足 `P'(t) = a(t) (Γ(t) - g(t))`。

这些前提正是 `ShortTimeBounds`（`10<Γ<153/10`、`a` 的数值界）与
`SecondVariation`（交点处的 `0<Γ̇<90`）在后续真实 ODE 实例化时要提供的结论；
本文件不把它们冒充为已证，也不使用 `sorry`、axiom 或 unsafe。

主要定义与结论：

* `upperCritical D i`、`lowerCritical D i`：
  `gChain n = Γ` 在 `(0.1 t_i, 0.3 t_i)`、`(2.5 t_i, 4 t_i)` 中的唯一根；
* `proposition_3_1`：`2n` 个临界点恰为上述两类根，压力逐段严格单调；
* `lemma_3_2`：在短时 `a` 的数值界 `237/1000 < a < 316/1000` 下，
  极值满足论文式 (3.1.1) 的高度估计与严格嵌套次序。
-/

noncomputable section

open Real Set Filter
open MeasureTheory
open scoped Topology

namespace TransonicReaction

/-! ## 显式抽象接口 -/

/-- 命题 3.1 所需的阈值层假设。

`Gamma_short_gt`、`Gamma_short_lt` 对应短时 `10<Γ<153/10`；
`Gamma_gt` 对应尾段的 `Γ>15/2`；`Gamma_deriv_at_root` 是交点处
`Γ` 可微且 `0<Γ̇<90` 的条件化二阶变分接口。 -/
structure ExtremumData (n : ℕ) where
  hn : 0 < n
  Gamma : ℝ → ℝ
  Gamma_continuous : Continuous Gamma
  Gamma_short_gt : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (10 : ℝ) < Gamma t
  Gamma_short_lt : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Gamma t < (153 : ℝ) / 10
  Gamma_gt : ∀ t, (15 : ℝ) / 2 < Gamma t
  Gamma_deriv_at_root : ∀ t, gChain n t = Gamma t →
    HasDerivAt Gamma (deriv Gamma t) t ∧
      (0 : ℝ) < deriv Gamma t ∧ deriv Gamma t < 90

/-- 命题 3.1 所需的压力层假设：`P'=a(Γ-g)`，`a>0`，且压力时间区间越过
最后一个峰 `4 t_{n-1}`。 -/
structure PressureCurve {n : ℕ} (D : ExtremumData n) (T : ℝ) where
  P : ℝ → ℝ
  a : ℝ → ℝ
  T_gt : 4 * twoStepTime n (n - 1) < T
  a_pos : ∀ t ∈ Icc (0 : ℝ) T, 0 < a t
  a_continuous : ContinuousOn a (Icc (0 : ℝ) T)
  P_deriv : ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivAt P (a t * (D.Gamma t - gChain n t)) t

/-! ## 基本连续性、时间尺度比较 -/

lemma gChain_continuous (n : ℕ) (hn : 0 < n) :
    Continuous (fun t : ℝ => gChain n t) :=
  continuous_iff_continuousAt.mpr (fun t => (gChain_hasDerivAt n hn t).continuousAt)

lemma twoStepTime_pos' {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    0 < twoStepTime n i := twoStepTime_pos hn hi

lemma twoStepTime_lt_one_twohundred {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    twoStepTime n i < (1 / 200 : ℝ) := by
  have hlast := twoStepTime_last_lt hn
  have hli : i ≤ n - 1 := by omega
  have hmono : twoStepTime n i ≤ twoStepTime n (n - 1) := by
    have hratio := twoStepTime_ratio_le hn (n := n) (i := n - 1) (j := i) hli
    have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
    have hpow : (1 : ℝ) ≤ (500 : ℝ) ^ (n - 1 - i) := by
      exact one_le_pow₀ (by norm_num)
    have hdiv : (1 : ℝ) ≤ twoStepTime n (n - 1) / twoStepTime n i := by
      rw [hratio]
      exact hpow
    exact (one_le_div hti).mp hdiv
  norm_num at hlast
  linarith

lemma twoStepTime_lt_one_fifty {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    twoStepTime n i < (1 / 50 : ℝ) := by
  have h := twoStepTime_lt_one_twohundred hn hi
  norm_num at h ⊢
  linarith

lemma four_mul_twoStepTime_lt_one_fifty {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    4 * twoStepTime n i < (1 / 50 : ℝ) := by
  have h := twoStepTime_lt_one_twohundred hn hi
  norm_num at h ⊢
  linarith

lemma twoStepTime_ge_500_mul {n i j : ℕ} (hn : 0 < n) (hi : i < n) (hij : i < j) :
    (500 : ℝ) * twoStepTime n i ≤ twoStepTime n j := by
  have hratio := twoStepTime_ratio_le hn (n := n) (i := j) (j := i) (le_of_lt hij)
  have hpow : (500 : ℝ) ≤ (500 : ℝ) ^ (j - i) := by
    calc (500 : ℝ) = (500 : ℝ) ^ 1 := by norm_num
      _ ≤ (500 : ℝ) ^ (j - i) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiv : (500 : ℝ) ≤ twoStepTime n j / twoStepTime n i := by
    rw [hratio]
    exact hpow
  exact (le_div_iff₀ (twoStepTime_pos hn hi)).mp hdiv

lemma twoStepTime_le_last {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    twoStepTime n i ≤ twoStepTime n (n - 1) := by
  have hratio := twoStepTime_ratio_le hn (n := n) (i := n - 1) (j := i) (by omega)
  have hpow : (1 : ℝ) ≤ (500 : ℝ) ^ (n - 1 - i) := one_le_pow₀ (by norm_num)
  have hdiv : (1 : ℝ) ≤ twoStepTime n (n - 1) / twoStepTime n i := by
    rw [hratio]
    exact hpow
  exact (one_le_div (twoStepTime_pos hn hi)).mp hdiv

/-! ## 导数在零点处为正时的零点唯一性 -/

private lemma extrema_exists_left_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {x c : ℝ}
    (hf : HasDerivAt f c x) (hc : 0 < c) :
    ∃ δ > 0, ∀ t ∈ Ioo (x - δ) x, f t < f x := by
  have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), (0 : ℝ) < s⁻¹ • (f (x + s) - f x) := by
    have hlim := hf.tendsto_slope_zero_left
    simpa [smul_eq_mul] using hlim.eventually (Ioi_mem_nhds hc)
  obtain ⟨δ, hδneg, hδsub⟩ := (nhdsLT_basis (0 : ℝ)).eventually_iff.mp hev
  refine ⟨-δ, neg_pos.mpr hδneg, ?_⟩
  intro t ht
  let s : ℝ := t - x
  have hs : s ∈ Ioo δ (0 : ℝ) := by
    constructor
    · dsimp [s]
      linarith [ht.1]
    · exact sub_neg.mpr ht.2
  have hslope : (0 : ℝ) < s⁻¹ • (f (x + s) - f x) := hδsub hs
  simp only [smul_eq_mul] at hslope
  have hdiff : f (x + s) - f x < 0 := by
    have hprod : s * (s⁻¹ * (f (x + s) - f x)) < 0 :=
      mul_neg_of_neg_of_pos hs.2 hslope
    have heq : s * (s⁻¹ * (f (x + s) - f x)) = f (x + s) - f x := by
      rw [← mul_assoc, mul_inv_cancel₀ hs.2.ne, one_mul]
    linarith
  have hsum : x + s = t := by dsimp [s]; ring
  rw [hsum] at hdiff
  linarith

private lemma extrema_exists_right_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {x c : ℝ}
    (hf : HasDerivAt f c x) (hc : 0 < c) :
    ∃ δ > 0, ∀ t ∈ Ioo x (x + δ), f x < f t := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 : ℝ) < s⁻¹ • (f (x + s) - f x) := by
    have hlim := hf.tendsto_slope_zero_right
    simpa [smul_eq_mul] using hlim.eventually (Ioi_mem_nhds hc)
  obtain ⟨δ, hδpos, hδsub⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  refine ⟨δ, hδpos, ?_⟩
  intro t ht
  let s : ℝ := t - x
  have hs : s ∈ Ioo (0 : ℝ) δ := by
    constructor
    · exact sub_pos.mpr ht.1
    · dsimp [s]
      linarith [ht.2]
  have hslope : (0 : ℝ) < s⁻¹ • (f (x + s) - f x) := hδsub hs
  simp only [smul_eq_mul] at hslope
  have hdiff : (0 : ℝ) < f (x + s) - f x := by
    have hprod : (0 : ℝ) < s * (s⁻¹ * (f (x + s) - f x)) :=
      mul_pos hs.1 hslope
    have heq : s * (s⁻¹ * (f (x + s) - f x)) = f (x + s) - f x := by
      rw [← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul]
    linarith
  have hsum : x + s = t := by dsimp [s]; ring
  rw [hsum] at hdiff
  linarith

/-- 若 `f` 在 `[a,b]` 上连续、端点异号，且在 `[a,b]` 中每个零点处的导数都
严格为正，则 `f` 在 `(a,b)` 中恰有一个零点。 -/
private lemma exists_unique_zero_of_pos_deriv_at_zero
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : Continuous f) (ha : f a < 0) (hb : 0 < f b)
    (hderiv : ∀ x ∈ Icc a b, f x = 0 →
      ∃ c, 0 < c ∧ HasDerivAt f c x) :
    ∃! x : ℝ, x ∈ Ioo a b ∧ f x = 0 := by
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc hab.le hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  have hxIoo : x ∈ Ioo a b := by
    constructor
    · rcases lt_or_eq_of_le hxIcc.1 with h | h
      · exact h
      · exfalso
        have hfa : f a = 0 := by rw [h]; exact hx0
        linarith
    · rcases lt_or_eq_of_le hxIcc.2 with h | h
      · exact h
      · exfalso
        have hfb : f b = 0 := by rw [← h]; exact hx0
        linarith
  refine ⟨x, ⟨hxIoo, hx0⟩, ?_⟩
  intro y hy
  by_contra hyx
  have key : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → f u = 0 → f v = 0 →
      u < v → False := by
    intro u v hu hv hfu hfv huv
    obtain ⟨cu, hcupos, hcud⟩ := hderiv u hu hfu
    obtain ⟨δu, hδupos, hδu⟩ :=
      extrema_exists_right_gt_of_hasDerivAt_pos hcud hcupos
    let z : ℝ := (u + min v (u + δu)) / 2
    have hmin : u < min v (u + δu) := lt_min huv (by linarith)
    have hzu : u < z := by dsimp [z]; linarith
    have hzv : z < v := by
      have hle : z < min v (u + δu) := by dsimp [z]; linarith
      exact lt_of_lt_of_le hle (min_le_left _ _)
    have hzδ : z < u + δu := by
      have hle : z < min v (u + δu) := by dsimp [z]; linarith
      exact lt_of_lt_of_le hle (min_le_right _ _)
    have hzmema : z ∈ Icc a b :=
      ⟨le_trans hu.1 hzu.le, le_trans hzv.le hv.2⟩
    have hfz : 0 < f z := by
      have hlt := hδu z ⟨hzu, hzδ⟩
      linarith
    let S : Set ℝ := {t : ℝ | t ∈ Icc z v ∧ f t = 0}
    have hSne : S.Nonempty := ⟨v, ⟨⟨hzv.le, le_rfl⟩, hfv⟩⟩
    have hSbdd : BddBelow S := ⟨z, fun t ht => ht.1.1⟩
    have hSclosed : IsClosed S := by
      have h1 : IsClosed (Icc z v) := isClosed_Icc
      have h2 : IsClosed {t : ℝ | f t = 0} := isClosed_eq hcont continuous_const
      exact h1.inter h2
    let c : ℝ := sInf S
    have hcS : c ∈ S := hSclosed.csInf_mem hSne hSbdd
    have hccI : c ∈ Icc z v := hcS.1
    have hfc : f c = 0 := hcS.2
    have hcz : z < c := by
      rcases lt_or_eq_of_le hccI.1 with hlt | heq
      · exact hlt
      · exfalso
        have : f z = 0 := by rw [heq]; exact hfc
        linarith
    obtain ⟨cc, hccpos, hccd⟩ := hderiv c ⟨le_trans hu.1 (le_trans hzu.le hccI.1),
      le_trans hccI.2 hv.2⟩ hfc
    obtain ⟨ε, hεpos, hεlt⟩ :=
      extrema_exists_left_lt_of_hasDerivAt_pos hccd hccpos
    let big : ℝ := max z (c - ε)
    have hbigc : big < c := max_lt hcz (by linarith)
    let t : ℝ := (big + c) / 2
    have hbigt : big < t := by dsimp [t]; linarith
    have htc : t < c := by dsimp [t]; linarith
    have hzt : z < t := lt_of_le_of_lt (le_max_left _ _) hbigt
    have hεt : c - ε < t := lt_of_le_of_lt (le_max_right _ _) hbigt
    have hft : f t < 0 := by
      have hlt := hεlt t ⟨hεt, htc⟩
      linarith
    have hzcont : ContinuousOn f (Icc z t) := hcont.continuousOn
    obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc' (le_of_lt hzt) hzcont
      (show (0 : ℝ) ∈ Icc (f t) (f z) from ⟨hft.le, hfz.le⟩)
    have hrz : z < r := by
      rcases lt_or_eq_of_le hrIcc.1 with hlt | heq
      · exact hlt
      · exfalso
        have : f z = 0 := by rw [heq]; exact hr0
        linarith
    have hrt : r < t := by
      rcases lt_or_eq_of_le hrIcc.2 with hlt | heq
      · exact hlt
      · exfalso
        have : f t = 0 := by rw [← heq]; exact hr0
        linarith
    have hrS : r ∈ S := ⟨⟨hrz.le, le_trans hrt.le (le_trans htc.le hccI.2)⟩, hr0⟩
    have hcr : c ≤ r := csInf_le hSbdd hrS
    linarith
  rcases lt_or_gt_of_ne (Ne.symm hyx) with hxy | hyx'
  · exact key x y ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩
      ⟨le_of_lt hy.1.1, le_of_lt hy.1.2⟩ hx0 hy.2 hxy
  · exact key y x ⟨le_of_lt hy.1.1, le_of_lt hy.1.2⟩
      ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩ hy.2 hx0 hyx'

/-- 在开区间 `(p,q)` 上若无零点且某内点取负值，则整个区间取负值。 -/
private lemma sign_neg_on_Ioo_of_no_zero {f : ℝ → ℝ} {p q w : ℝ}
    (hpq : p < q) (hcont : Continuous f) (hw : w ∈ Ioo p q)
    (hsign : f w < 0) (hno : ∀ x ∈ Ioo p q, f x ≠ 0) :
    ∀ x ∈ Ioo p q, f x < 0 := by
  intro x hx
  by_contra hnot
  have hxge : 0 ≤ f x := le_of_not_gt hnot
  rcases lt_trichotomy w x with hwx | heq | hxw
  · have hfxpos : 0 < f x := lt_of_le_of_ne hxge (Ne.symm (hno x hx))
    obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc hwx.le hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (f w) (f x) from ⟨hsign.le, hfxpos.le⟩)
    have hrneW : r ≠ w := by
      intro h
      rw [h] at hr0
      linarith
    have hrneX : r ≠ x := by
      intro h
      rw [h] at hr0
      linarith
    have hrIoo : r ∈ Ioo p q :=
      ⟨lt_of_lt_of_le hw.1 hrIcc.1, lt_of_le_of_lt hrIcc.2 hx.2⟩
    exact hno r hrIoo hr0
  · rw [heq] at hsign
    linarith
  · have hfxpos : 0 < f x := lt_of_le_of_ne hxge (Ne.symm (hno x hx))
    obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc' hxw.le hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (f w) (f x) from ⟨hsign.le, hfxpos.le⟩)
    have hrneX : r ≠ x := by
      intro h
      rw [h] at hr0
      linarith
    have hrneW : r ≠ w := by
      intro h
      rw [h] at hr0
      linarith
    have hrIoo : r ∈ Ioo p q :=
      ⟨lt_of_lt_of_le hx.1 hrIcc.1, lt_of_le_of_lt hrIcc.2 hw.2⟩
    exact hno r hrIoo hr0

/-- 在开区间 `(p,q)` 上若无零点且某内点取正值，则整个区间取正值。 -/
private lemma sign_pos_on_Ioo_of_no_zero {f : ℝ → ℝ} {p q w : ℝ}
    (hpq : p < q) (hcont : Continuous f) (hw : w ∈ Ioo p q)
    (hsign : 0 < f w) (hno : ∀ x ∈ Ioo p q, f x ≠ 0) :
    ∀ x ∈ Ioo p q, 0 < f x := by
  have h := sign_neg_on_Ioo_of_no_zero (f := fun x => -f x)
    hpq hcont.neg hw (by linarith [hsign]) (fun x hx hx0 => hno x hx (neg_eq_zero.mp hx0))
  intro x hx
  have := h x hx
  linarith

/-! ## 两类窗口中根的存在唯一性 -/

lemma upper_window_unique (D : ExtremumData n) {i : ℕ} (hi : i < n) :
    ∃! x : ℝ, x ∈ Ioo ((1 / 10 : ℝ) * twoStepTime n i)
        ((3 / 10 : ℝ) * twoStepTime n i) ∧
      gChain n x = D.Gamma x := by
  have hn : 0 < n := D.hn
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have hti_lt := twoStepTime_lt_one_twohundred hn hi
  let a : ℝ := (1 / 10 : ℝ) * twoStepTime n i
  let b : ℝ := (3 / 10 : ℝ) * twoStepTime n i
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hcont : Continuous (fun t : ℝ => gChain n t - D.Gamma t) :=
    (gChain_continuous n hn).sub D.Gamma_continuous
  have haMem : a ∈ Icc (0 : ℝ) (1 / 50) := by
    constructor <;> dsimp [a] <;> nlinarith
  have hbMem : b ∈ Icc (0 : ℝ) (1 / 50) := by
    constructor <;> dsimp [b] <;> nlinarith
  have hfa : gChain n a - D.Gamma a < 0 := by
    have hg := gChain_left_endpoint_lt hn hi
    have hG := D.Gamma_short_gt a haMem
    dsimp [a] at hG ⊢
    linarith
  have hfb : 0 < gChain n b - D.Gamma b := by
    have hg := gChain_gt_at_three_tenths hn hi
    have hG := D.Gamma_short_lt b hbMem
    dsimp [b] at hG ⊢
    linarith
  have hmain : ∃! x : ℝ, x ∈ Ioo a b ∧ gChain n x - D.Gamma x = 0 := by
    refine exists_unique_zero_of_pos_deriv_at_zero hab hcont hfa hfb ?_
    intro x hxIcc hxroot
    have hx1 : (1 / 10 : ℝ) * twoStepTime n i ≤ x := hxIcc.1
    have hx2 : x ≤ (3 / 10 : ℝ) * twoStepTime n i := hxIcc.2
    have hsum : (40 : ℝ) < twoStepTime n i * deriv (fun s : ℝ => gChain n s) x :=
      gChain_deriv_first_interval hn hi hx1 hx2
    rw [gChain_deriv_eq n hn x] at hsum
    have hroot' : gChain n x = D.Gamma x := sub_eq_zero.mp hxroot
    have hGd := D.Gamma_deriv_at_root x hroot'
    have hG90 : deriv D.Gamma x < 90 := hGd.2.2
    have h90 : 90 * twoStepTime n i < (9 / 20 : ℝ) := by nlinarith
    have hmul : twoStepTime n i * deriv D.Gamma x <
        twoStepTime n i * 90 := mul_lt_mul_of_pos_left hG90 hti
    have hpos : 0 < (∑ j ∈ Finset.range n, gTermDeriv n j x) - deriv D.Gamma x := by
      by_contra hnot
      have hle : (∑ j ∈ Finset.range n, gTermDeriv n j x) - deriv D.Gamma x ≤ 0 :=
        le_of_not_gt hnot
      have hmulnonpos : twoStepTime n i *
          ((∑ j ∈ Finset.range n, gTermDeriv n j x) - deriv D.Gamma x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hti.le hle
      nlinarith
    exact ⟨_, hpos, (gChain_hasDerivAt n hn x).sub hGd.1⟩
  simpa [a, b, sub_eq_zero] using hmain

lemma lower_window_unique (D : ExtremumData n) {i : ℕ} (hi : i < n) :
    ∃! x : ℝ, x ∈ Ioo ((5 / 2 : ℝ) * twoStepTime n i)
        (4 * twoStepTime n i) ∧
      gChain n x = D.Gamma x := by
  have hn : 0 < n := D.hn
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have hti_lt := twoStepTime_lt_one_twohundred hn hi
  let a : ℝ := (5 / 2 : ℝ) * twoStepTime n i
  let b : ℝ := 4 * twoStepTime n i
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hcont : Continuous (fun t : ℝ => D.Gamma t - gChain n t) :=
    D.Gamma_continuous.sub (gChain_continuous n hn)
  have haMem : a ∈ Icc (0 : ℝ) (1 / 50) := by
    constructor <;> dsimp [a] <;> nlinarith
  have hbMem : b ∈ Icc (0 : ℝ) (1 / 50) := by
    constructor <;> dsimp [b] <;> nlinarith
  have hfa : D.Gamma a - gChain n a < 0 := by
    have hg := gChain_gt_at_five_halves hn hi
    have hG := D.Gamma_short_lt a haMem
    dsimp [a] at hG ⊢
    linarith
  have hfb : 0 < D.Gamma b - gChain n b := by
    have hg := gChain_right_endpoint_lt hn hi
    have hG := D.Gamma_short_gt b hbMem
    dsimp [b] at hG ⊢
    linarith
  have hmain : ∃! x : ℝ, x ∈ Ioo a b ∧ D.Gamma x - gChain n x = 0 := by
    refine exists_unique_zero_of_pos_deriv_at_zero hab hcont hfa hfb ?_
    intro x hxIcc hxroot
    have hx1 : (5 / 2 : ℝ) * twoStepTime n i ≤ x := hxIcc.1
    have hx2 : x ≤ 4 * twoStepTime n i := hxIcc.2
    have hsum : twoStepTime n i * deriv (fun s : ℝ => gChain n s) x < -4 :=
      gChain_deriv_second_interval hn hi hx1 hx2
    rw [gChain_deriv_eq n hn x] at hsum
    have hroot' : gChain n x = D.Gamma x := (sub_eq_zero.mp hxroot).symm
    have hGd := D.Gamma_deriv_at_root x hroot'
    have hGpos : 0 < deriv D.Gamma x := hGd.2.1
    have hmul : 0 < twoStepTime n i * deriv D.Gamma x :=
      mul_pos hti hGpos
    have hpos : 0 < deriv D.Gamma x -
        (∑ j ∈ Finset.range n, gTermDeriv n j x) := by
      by_contra hnot
      have hle : deriv D.Gamma x - (∑ j ∈ Finset.range n, gTermDeriv n j x) ≤ 0 :=
        le_of_not_gt hnot
      have hmulnonpos : twoStepTime n i *
          (deriv D.Gamma x - (∑ j ∈ Finset.range n, gTermDeriv n j x)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hti.le hle
      nlinarith
    exact ⟨_, hpos, hGd.1.sub (gChain_hasDerivAt n hn x)⟩
  have heqpred : ∀ x : ℝ, D.Gamma x - gChain n x = 0 ↔ gChain n x = D.Gamma x := by
    intro x
    constructor <;> intro h <;> linarith
  simpa [a, b, heqpred] using hmain

/-! ## 临界点函数与基本定位 -/

noncomputable def upperCritical (D : ExtremumData n) (i : ℕ) : ℝ :=
  if h : i < n then Classical.choose (upper_window_unique D h) else 0

noncomputable def lowerCritical (D : ExtremumData n) (i : ℕ) : ℝ :=
  if h : i < n then Classical.choose (lower_window_unique D h) else 0

lemma upperCritical_mem (D : ExtremumData n) {i : ℕ} (hi : i < n) :
    upperCritical D i ∈ Ioo ((1 / 10 : ℝ) * twoStepTime n i)
        ((3 / 10 : ℝ) * twoStepTime n i) ∧
      gChain n (upperCritical D i) = D.Gamma (upperCritical D i) := by
  unfold upperCritical
  rw [dif_pos hi]
  exact (Classical.choose_spec (upper_window_unique D hi)).1

lemma lowerCritical_mem (D : ExtremumData n) {i : ℕ} (hi : i < n) :
    lowerCritical D i ∈ Ioo ((5 / 2 : ℝ) * twoStepTime n i)
        (4 * twoStepTime n i) ∧
      gChain n (lowerCritical D i) = D.Gamma (lowerCritical D i) := by
  unfold lowerCritical
  rw [dif_pos hi]
  exact (Classical.choose_spec (lower_window_unique D hi)).1

lemma upperCritical_unique (D : ExtremumData n) {i : ℕ} (hi : i < n) {x : ℝ}
    (hx : x ∈ Ioo ((1 / 10 : ℝ) * twoStepTime n i)
        ((3 / 10 : ℝ) * twoStepTime n i) ∧ gChain n x = D.Gamma x) :
    x = upperCritical D i := by
  unfold upperCritical
  rw [dif_pos hi]
  exact (Classical.choose_spec (upper_window_unique D hi)).2 x hx

lemma lowerCritical_unique (D : ExtremumData n) {i : ℕ} (hi : i < n) {x : ℝ}
    (hx : x ∈ Ioo ((5 / 2 : ℝ) * twoStepTime n i)
        (4 * twoStepTime n i) ∧ gChain n x = D.Gamma x) :
    x = lowerCritical D i := by
  unfold lowerCritical
  rw [dif_pos hi]
  exact (Classical.choose_spec (lower_window_unique D hi)).2 x hx

lemma upperCritical_lt_lowerCritical (D : ExtremumData n) {i : ℕ} (hi : i < n) :
    upperCritical D i < lowerCritical D i := by
  have hu := (upperCritical_mem D hi).1
  have hl := (lowerCritical_mem D hi).1
  have hti := twoStepTime_pos D.hn hi
  have h1 : upperCritical D i < (3 / 10 : ℝ) * twoStepTime n i := hu.2
  have h2 : (3 / 10 : ℝ) * twoStepTime n i < (5 / 2 : ℝ) * twoStepTime n i := by nlinarith
  have h3 : (5 / 2 : ℝ) * twoStepTime n i < lowerCritical D i := hl.1
  linarith

lemma lowerCritical_lt_upperCritical_of_lt (D : ExtremumData n) {i j : ℕ}
    (hij : i < j) (hj : j < n) : lowerCritical D i < upperCritical D j := by
  have hi : i < n := lt_trans hij hj
  have hl := (lowerCritical_mem D hi).1
  have hu := (upperCritical_mem D hj).1
  have h1 : lowerCritical D i < 4 * twoStepTime n i := hl.2
  have h500 := twoStepTime_ge_500_mul D.hn hi hij
  have h2 : 4 * twoStepTime n i < (1 / 10 : ℝ) * twoStepTime n j := by
    nlinarith [twoStepTime_pos D.hn hi]
  have h3 : (1 / 10 : ℝ) * twoStepTime n j < upperCritical D j := hu.1
  linarith

lemma upperCritical_lt_upperCritical_of_lt (D : ExtremumData n) {i j : ℕ}
    (hij : i < j) (hj : j < n) : upperCritical D i < upperCritical D j := by
  have hi : i < n := lt_trans hij hj
  have h1 := upperCritical_lt_lowerCritical D hi
  have h2 := lowerCritical_lt_upperCritical_of_lt D hij hj
  linarith

lemma lowerCritical_lt_lowerCritical_of_lt (D : ExtremumData n) {i j : ℕ}
    (hij : i < j) (hj : j < n) : lowerCritical D i < lowerCritical D j := by
  have hi : i < n := lt_trans hij hj
  have h1 := lowerCritical_lt_upperCritical_of_lt D hij hj
  have h2 := upperCritical_lt_lowerCritical D hj
  linarith

lemma critical_le_lowerLast (D : ExtremumData n) {i : ℕ} (hi : i < n) :
    upperCritical D i ≤ lowerCritical D (n - 1) ∧
      lowerCritical D i ≤ lowerCritical D (n - 1) := by
  have hlast : n - 1 < n := by omega
  have hul := upperCritical_lt_lowerCritical D hi
  constructor
  · have h1 : upperCritical D i < lowerCritical D i := hul
    by_cases heq : i = n - 1
    · subst heq; linarith
    · have hlt : i < n - 1 := by omega
      have h2 : lowerCritical D i ≤ lowerCritical D (n - 1) :=
        (lowerCritical_lt_lowerCritical_of_lt D hlt hlast).le
      linarith
  · by_cases heq : i = n - 1
    · subst heq; linarith
    · have hlt : i < n - 1 := by omega
      exact (lowerCritical_lt_lowerCritical_of_lt D hlt hlast).le

/-! ## 所有零点的分类 -/

/-- 若 `x∈[0,T]` 是 `gChain n = Γ` 的根，则它必为某个 `upperCritical` 或
`lowerCritical`。 -/
lemma root_eq_upper_or_lower (D : ExtremumData n) {x : ℝ} (hx0 : 0 ≤ x)
    (hroot : gChain n x = D.Gamma x) :
    (∃ i, i < n ∧ x = upperCritical D i) ∨
      (∃ i, i < n ∧ x = lowerCritical D i) := by
  have hn : 0 < n := D.hn
  have hlast : n - 1 < n := by omega
  have hlastpos : 0 < twoStepTime n (n - 1) := twoStepTime_pos hn hlast
  -- 首先排除尾段 `x ≥ 4 t_{n-1}`。
  by_cases htail : 4 * twoStepTime n (n - 1) ≤ x
  · have hg := gChain_lt_seven_point_five_after_last hn htail
    have hG := D.Gamma_gt x
    linarith [hroot, hg, hG]
  · have hxltLast : x < 4 * twoStepTime n (n - 1) := lt_of_not_ge htail
    have hxltShort : x < (1 / 50 : ℝ) :=
      lt_trans hxltLast (four_mul_twoStepTime_lt_one_fifty hn hlast)
    have hxMemShort : x ∈ Icc (0 : ℝ) (1 / 50) := ⟨hx0, hxltShort.le⟩
    have hGgt := D.Gamma_short_gt x hxMemShort
    have hGlt := D.Gamma_short_lt x hxMemShort
    -- 排除首段 `x ≤ 0.1 t_0`。
    by_cases hhead : x ≤ (1 / 10 : ℝ) * twoStepTime n 0
    · have hg := gChain_lt_ten_before_first hn hx0 hhead
      linarith [hroot, hg, hGgt]
    · have hxgtHead : (1 / 10 : ℝ) * twoStepTime n 0 < x := lt_of_not_ge hhead
      -- 取满足 `0.1 t_i ≤ x` 的最大指标 `i`。
      classical
      let S : Finset ℕ := (Finset.range n).filter
        (fun j => (1 / 10 : ℝ) * twoStepTime n j ≤ x)
      have hSne : S.Nonempty := by
        refine ⟨0, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_range.mpr hn, hxgtHead.le⟩
      let i : ℕ := S.max' hSne
      have hiS : i ∈ S := Finset.max'_mem S hSne
      have hiMem := Finset.mem_filter.mp hiS
      have hi : i < n := Finset.mem_range.mp hiMem.1
      have hile : (1 / 10 : ℝ) * twoStepTime n i ≤ x := hiMem.2
      -- 由 `x` 是根，排除了端点 `x = 0.1 t_i`。
      have hilt : (1 / 10 : ℝ) * twoStepTime n i < x := by
        rcases lt_or_eq_of_le hile with hlt | heq
        · exact hlt
        · exfalso
          have hg := gChain_left_endpoint_lt hn hi
          rw [← heq] at hroot hGgt
          linarith [hroot, hg, hGgt]
      have hti_pos : 0 < twoStepTime n i := twoStepTime_pos hn hi
      by_cases hx1 : x ≤ (3 / 10 : ℝ) * twoStepTime n i
      · left
        refine ⟨i, hi, ?_⟩
        have hxlt1 : x < (3 / 10 : ℝ) * twoStepTime n i := by
          rcases lt_or_eq_of_le hx1 with hlt | heq
          · exact hlt
          · exfalso
            have hg := gChain_gt_at_three_tenths hn hi
            rw [heq] at hroot hGlt
            linarith [hroot, hg, hGlt]
        exact upperCritical_unique D hi ⟨⟨hilt, hxlt1⟩, hroot⟩
      · have hx1' : (3 / 10 : ℝ) * twoStepTime n i < x := lt_of_not_ge hx1
        by_cases hx2 : x ≤ (5 / 2 : ℝ) * twoStepTime n i
        · exfalso
          have hg := gChain_gt_between hn hi hx1'.le hx2
          linarith [hroot, hg, hGlt]
        · have hx2' : (5 / 2 : ℝ) * twoStepTime n i < x := lt_of_not_ge hx2
          by_cases hx3 : x ≤ 4 * twoStepTime n i
          · right
            refine ⟨i, hi, ?_⟩
            have hxlt4 : x < 4 * twoStepTime n i := by
              rcases lt_or_eq_of_le hx3 with hlt | heq
              · exact hlt
              · exfalso
                have hg := gChain_right_endpoint_lt hn hi
                rw [heq] at hroot hGgt
                linarith [hroot, hg, hGgt]
            exact lowerCritical_unique D hi ⟨⟨hx2', hxlt4⟩, hroot⟩
          · have hx3' : 4 * twoStepTime n i < x := lt_of_not_ge hx3
            -- 此时 `i` 不可能是最后一个指标。
            have hi_lt : i + 1 < n := by
              by_contra hnot
              have hiEq : i = n - 1 := by omega
              rw [hiEq] at hx3'
              linarith
            have hnext : x < (1 / 10 : ℝ) * twoStepTime n (i + 1) := by
              by_contra hnot
              have hge : (1 / 10 : ℝ) * twoStepTime n (i + 1) ≤ x := le_of_not_gt hnot
              have hmem : i + 1 ∈ S := by
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_range.mpr hi_lt, hge⟩
              have hleMax : i + 1 ≤ i := Finset.le_max' S (i + 1) hmem
              omega
            have hg := gChain_lt_ten_between_next hn hi_lt hx3'.le hnext.le
            linarith [hroot, hg, hGgt]

/-! ## 临界点的正性、上界与极值次序 -/

lemma upperCritical_pos (D : ExtremumData n) {i : ℕ} (hi : i < n) :
    0 < upperCritical D i := by
  have hu := (upperCritical_mem D hi).1
  have hti := twoStepTime_pos D.hn hi
  nlinarith [hu.1, hti]

lemma lowerCritical_pos (D : ExtremumData n) {i : ℕ} (hi : i < n) :
    0 < lowerCritical D i := by
  have hl := (lowerCritical_mem D hi).1
  have hti := twoStepTime_pos D.hn hi
  nlinarith [hl.1, hti]

lemma upperCritical_lt_T (D : ExtremumData n) {T : ℝ} (Q : PressureCurve D T)
    {i : ℕ} (hi : i < n) : upperCritical D i < T := by
  have hu := (upperCritical_mem D hi).1
  have hti := twoStepTime_pos D.hn hi
  have hle := twoStepTime_le_last D.hn hi
  have hlastpos : 0 < twoStepTime n (n - 1) := twoStepTime_pos D.hn (by omega)
  have h1 : upperCritical D i < (3 / 10 : ℝ) * twoStepTime n i := hu.2
  have h2 : (3 / 10 : ℝ) * twoStepTime n i ≤ 4 * twoStepTime n i := by
    nlinarith [hti]
  have h3 : 4 * twoStepTime n i ≤ 4 * twoStepTime n (n - 1) := by
    nlinarith [hle]
  have h4 : 4 * twoStepTime n (n - 1) < T := Q.T_gt
  linarith

lemma lowerCritical_lt_T (D : ExtremumData n) {T : ℝ} (Q : PressureCurve D T)
    {i : ℕ} (hi : i < n) : lowerCritical D i < T := by
  have hl := (lowerCritical_mem D hi).1
  have hti := twoStepTime_pos D.hn hi
  have hle := twoStepTime_le_last D.hn hi
  have hlastpos : 0 < twoStepTime n (n - 1) := twoStepTime_pos D.hn (by omega)
  have h3 : 4 * twoStepTime n i ≤ 4 * twoStepTime n (n - 1) := by
    nlinarith [hle]
  have h4 : 4 * twoStepTime n (n - 1) < T := Q.T_gt
  linarith [hl.2, h3, h4]

lemma upperCritical_zero_le_root (D : ExtremumData n) {x : ℝ} (hx0 : 0 ≤ x)
    (hroot : gChain n x = D.Gamma x) : upperCritical D 0 ≤ x := by
  have h0 : 0 < n := D.hn
  have hcls := root_eq_upper_or_lower D hx0 hroot
  rcases hcls with ⟨j, hj, hxeq⟩ | ⟨j, hj, hxeq⟩
  · rw [hxeq]
    by_cases hj0 : j = 0
    · subst j; exact le_rfl
    · exact (upperCritical_lt_upperCritical_of_lt D (Nat.pos_of_ne_zero hj0) hj).le
  · rw [hxeq]
    have h1 : upperCritical D 0 ≤ upperCritical D j := by
      by_cases hj0 : j = 0
      · subst j; exact le_rfl
      · exact (upperCritical_lt_upperCritical_of_lt D (Nat.pos_of_ne_zero hj0) hj).le
    exact le_trans h1 (upperCritical_lt_lowerCritical D hj).le

lemma root_le_lowerCritical_last (D : ExtremumData n) {x : ℝ} (hx0 : 0 ≤ x)
    (hroot : gChain n x = D.Gamma x) : x ≤ lowerCritical D (n - 1) := by
  have hcls := root_eq_upper_or_lower D hx0 hroot
  rcases hcls with ⟨j, hj, hxeq⟩ | ⟨j, hj, hxeq⟩
  · rw [hxeq]
    exact (critical_le_lowerLast D hj).1
  · rw [hxeq]
    exact (critical_le_lowerLast D hj).2

private lemma no_root_zero_upper (D : ExtremumData n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (upperCritical D 0)) :
    gChain n x ≠ D.Gamma x := by
  intro hroot
  have hle := upperCritical_zero_le_root D (le_of_lt hx.1) hroot
  linarith [hx.2, hle]

private lemma no_root_after_lowerLast (D : ExtremumData n) {x : ℝ}
    (hx : lowerCritical D (n - 1) < x) : gChain n x ≠ D.Gamma x := by
  intro hroot
  have hlast : n - 1 < n := by have := D.hn; omega
  have hpos := lowerCritical_pos D hlast
  have hle := root_le_lowerCritical_last D (le_of_lt (lt_trans hpos hx)) hroot
  linarith

private lemma no_root_between_upper_lower (D : ExtremumData n) {i : ℕ} {x : ℝ}
    (hi : i < n) (hx : x ∈ Ioo (upperCritical D i) (lowerCritical D i)) :
    gChain n x ≠ D.Gamma x := by
  intro hroot
  have hx0 : 0 ≤ x := le_of_lt (lt_trans (upperCritical_pos D hi) hx.1)
  have hcls := root_eq_upper_or_lower D hx0 hroot
  rcases hcls with ⟨j, hj, hxeq⟩ | ⟨j, hj, hxeq⟩
  · rw [hxeq] at hx
    rcases lt_trichotomy j i with hji | hjeq | hij
    · have hlt := upperCritical_lt_upperCritical_of_lt D hji hi
      linarith [hx.1, hlt]
    · subst j
      linarith [hx.1]
    · have hlt := lowerCritical_lt_upperCritical_of_lt D hij hj
      linarith [hx.2, hlt]
  · rw [hxeq] at hx
    rcases lt_trichotomy j i with hji | hjeq | hij
    · have hlt := lowerCritical_lt_upperCritical_of_lt D hji hi
      linarith [hx.1, hlt]
    · subst j
      linarith [hx.2]
    · have hlt := lowerCritical_lt_lowerCritical_of_lt D hij hj
      linarith [hx.2, hlt]

private lemma no_root_between_lower_upper (D : ExtremumData n) {i : ℕ} {x : ℝ}
    (hi_lt : i + 1 < n)
    (hx : x ∈ Ioo (lowerCritical D i) (upperCritical D (i + 1))) :
    gChain n x ≠ D.Gamma x := by
  intro hroot
  have hi : i < n := by omega
  have hx0 : 0 ≤ x := le_of_lt (lt_trans (lowerCritical_pos D hi) hx.1)
  have hcls := root_eq_upper_or_lower D hx0 hroot
  rcases hcls with ⟨j, hj, hxeq⟩ | ⟨j, hj, hxeq⟩
  · rw [hxeq] at hx
    rcases lt_trichotomy j i with hji | hjeq | hij
    · have hlt := upperCritical_lt_upperCritical_of_lt D hji hi
      have hul := upperCritical_lt_lowerCritical D hi
      linarith [hx.1, hlt, hul]
    · subst j
      have hul := upperCritical_lt_lowerCritical D hi
      linarith [hx.1, hul]
    · have huj : upperCritical D (i + 1) < upperCritical D j := by
        by_cases heq : j = i + 1
        · subst j; linarith [hx.2]
        · have hltj : i + 1 < j := by omega
          exact upperCritical_lt_upperCritical_of_lt D hltj hj
      linarith [hx.2, huj]
  · rw [hxeq] at hx
    rcases lt_trichotomy j i with hji | hjeq | hij
    · have hlt := lowerCritical_lt_lowerCritical_of_lt D hji hi
      linarith [hx.1, hlt]
    · subst j
      linarith [hx.1]
    · have hlj : lowerCritical D (i + 1) ≤ lowerCritical D j := by
        by_cases heq : j = i + 1
        · subst j; exact le_rfl
        · have hltj : i + 1 < j := by omega
          exact (lowerCritical_lt_lowerCritical_of_lt D hltj hj).le
      have hul : upperCritical D (i + 1) < lowerCritical D (i + 1) :=
        upperCritical_lt_lowerCritical D (by omega)
      linarith [hx.2, hlj, hul]

/-! ## 相邻临界点之间的符号 -/

lemma g_lt_Gamma_on_zero_upper (D : ExtremumData n) :
    ∀ x ∈ Ioo (0 : ℝ) (upperCritical D 0), gChain n x < D.Gamma x := by
  have hn : 0 < n := D.hn
  have hi0 : (0 : ℕ) < n := D.hn
  have hti : 0 < twoStepTime n 0 := twoStepTime_pos hn hi0
  let w : ℝ := (1 / 10 : ℝ) * twoStepTime n 0
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hw : w ∈ Ioo (0 : ℝ) (upperCritical D 0) := by
    constructor
    · exact hw0
    · have hu := (upperCritical_mem D hi0).1
      dsimp [w]
      exact hu.1
  have hwMem : w ∈ Icc (0 : ℝ) (1 / 50) := by
    constructor
    · exact hw0.le
    · have hlt := twoStepTime_lt_one_twohundred hn hi0
      dsimp [w]
      nlinarith
  have hsign : gChain n w - D.Gamma w < 0 := by
    have hg := gChain_left_endpoint_lt hn hi0
    have hG := D.Gamma_short_gt w hwMem
    dsimp [w] at hg ⊢
    linarith
  have hcont : Continuous (fun x : ℝ => gChain n x - D.Gamma x) :=
    (gChain_continuous n hn).sub D.Gamma_continuous
  have hno : ∀ x ∈ Ioo (0 : ℝ) (upperCritical D 0),
      gChain n x - D.Gamma x ≠ 0 := by
    intro x hx hx0
    exact no_root_zero_upper D hx (sub_eq_zero.mp hx0)
  have h := sign_neg_on_Ioo_of_no_zero (f := fun x : ℝ => gChain n x - D.Gamma x)
    (upperCritical_pos D hi0) hcont hw hsign hno
  intro x hx
  have hx' := h x hx
  linarith

lemma g_gt_Gamma_on_upper_lower (D : ExtremumData n) {i : ℕ} (hi : i < n) :
    ∀ x ∈ Ioo (upperCritical D i) (lowerCritical D i), D.Gamma x < gChain n x := by
  have hn : 0 < n := D.hn
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  let w : ℝ := twoStepTime n i
  have hw : w ∈ Ioo (upperCritical D i) (lowerCritical D i) := by
    constructor
    · have hu := (upperCritical_mem D hi).1
      dsimp [w]
      nlinarith [hu.2, hti]
    · have hl := (lowerCritical_mem D hi).1
      dsimp [w]
      nlinarith [hl.1, hti]
  have hwMem : w ∈ Icc (0 : ℝ) (1 / 50) := by
    constructor
    · exact hti.le
    · have hlt := twoStepTime_lt_one_fifty hn hi
      dsimp [w]
      exact hlt.le
  have hsign : D.Gamma w - gChain n w < 0 := by
    have hg := gChain_gt_between hn hi (show (3 / 10 : ℝ) * twoStepTime n i ≤ w by
      dsimp [w]; nlinarith [hti]) (show w ≤ (5 / 2 : ℝ) * twoStepTime n i by
      dsimp [w]; nlinarith [hti])
    have hG := D.Gamma_short_lt w hwMem
    dsimp [w] at hg hG ⊢
    linarith
  have hcont : Continuous (fun x : ℝ => D.Gamma x - gChain n x) :=
    D.Gamma_continuous.sub (gChain_continuous n hn)
  have hno : ∀ x ∈ Ioo (upperCritical D i) (lowerCritical D i),
      D.Gamma x - gChain n x ≠ 0 := by
    intro x hx hx0
    exact no_root_between_upper_lower D hi hx (sub_eq_zero.mp hx0).symm
  have h := sign_neg_on_Ioo_of_no_zero (f := fun x : ℝ => D.Gamma x - gChain n x)
    (upperCritical_lt_lowerCritical D hi) hcont hw hsign hno
  intro x hx
  have hx' := h x hx
  linarith

lemma g_lt_Gamma_on_lower_next (D : ExtremumData n) {i : ℕ} (hi_lt : i + 1 < n) :
    ∀ x ∈ Ioo (lowerCritical D i) (upperCritical D (i + 1)),
      gChain n x < D.Gamma x := by
  have hn : 0 < n := D.hn
  have hi : i < n := by omega
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have hsucc : twoStepTime n (i + 1) = 500 * twoStepTime n i :=
    twoStepTime_succ hn hi_lt
  let w : ℝ := 4 * twoStepTime n i
  have hw : w ∈ Ioo (lowerCritical D i) (upperCritical D (i + 1)) := by
    constructor
    · have hl := (lowerCritical_mem D hi).1
      dsimp [w]
      exact hl.2
    · have hu := (upperCritical_mem D (show i + 1 < n by omega)).1
      dsimp [w]
      nlinarith [hu.1, hsucc, hti]
  have hwMem : w ∈ Icc (0 : ℝ) (1 / 50) := by
    constructor
    · dsimp [w]; nlinarith [hti]
    · have hlt := four_mul_twoStepTime_lt_one_fifty hn hi
      dsimp [w]
      exact hlt.le
  have hsign : gChain n w - D.Gamma w < 0 := by
    have hg := gChain_right_endpoint_lt hn hi
    have hG := D.Gamma_short_gt w hwMem
    dsimp [w] at hg hG ⊢
    linarith
  have hcont : Continuous (fun x : ℝ => gChain n x - D.Gamma x) :=
    (gChain_continuous n hn).sub D.Gamma_continuous
  have hno : ∀ x ∈ Ioo (lowerCritical D i) (upperCritical D (i + 1)),
      gChain n x - D.Gamma x ≠ 0 := by
    intro x hx hx0
    exact no_root_between_lower_upper D hi_lt hx (sub_eq_zero.mp hx0)
  have h := sign_neg_on_Ioo_of_no_zero (f := fun x : ℝ => gChain n x - D.Gamma x)
    (lowerCritical_lt_upperCritical_of_lt D (by omega : i < i + 1) (by omega))
    hcont hw hsign hno
  intro x hx
  have hx' := h x hx
  linarith

lemma g_lt_Gamma_on_lower_last (D : ExtremumData n) {T : ℝ} (Q : PressureCurve D T) :
    ∀ x ∈ Ioo (lowerCritical D (n - 1)) T, gChain n x < D.Gamma x := by
  have hn : 0 < n := D.hn
  have hlast : n - 1 < n := by omega
  have hti : 0 < twoStepTime n (n - 1) := twoStepTime_pos hn hlast
  let w : ℝ := 4 * twoStepTime n (n - 1)
  have hw : w ∈ Ioo (lowerCritical D (n - 1)) T := by
    constructor
    · have hl := (lowerCritical_mem D hlast).1
      dsimp [w]
      exact hl.2
    · exact Q.T_gt
  have hwMem : w ∈ Icc (0 : ℝ) (1 / 50) := by
    constructor
    · dsimp [w]; nlinarith [hti]
    · have hlt := four_mul_twoStepTime_lt_one_fifty hn hlast
      dsimp [w]
      exact hlt.le
  have hsign : gChain n w - D.Gamma w < 0 := by
    have hg := gChain_lt_seven_point_five_after_last hn (le_refl w)
    have hG := D.Gamma_short_gt w hwMem
    dsimp [w] at hg hG ⊢
    linarith
  have hcont : Continuous (fun x : ℝ => gChain n x - D.Gamma x) :=
    (gChain_continuous n hn).sub D.Gamma_continuous
  have hno : ∀ x ∈ Ioo (lowerCritical D (n - 1)) T,
      gChain n x - D.Gamma x ≠ 0 := by
    intro x hx hx0
    exact no_root_after_lowerLast D hx.1 (sub_eq_zero.mp hx0)
  have hpal : lowerCritical D (n - 1) < T := lowerCritical_lt_T D Q hlast
  have h := sign_neg_on_Ioo_of_no_zero (f := fun x : ℝ => gChain n x - D.Gamma x)
    hpal hcont hw hsign hno
  intro x hx
  have hx' := h x hx
  linarith

/-! ## 压力的严格单调性 -/

private lemma strictMonoOn_pressure_of_g_lt_Gamma (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc (0 : ℝ) T)
    (hsign : ∀ t ∈ Ioo a b, gChain n t < D.Gamma t) :
    StrictMonoOn Q.P (Icc a b) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
  · intro t ht
    exact (Q.P_deriv t (hsub ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (Q.P_deriv t (hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htmem : t ∈ Icc (0 : ℝ) T := hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hpos : 0 < D.Gamma t - gChain n t := sub_pos.mpr (hsign t ht)
    have h := mul_pos (Q.a_pos t htmem) hpos
    simpa [mul_comm] using h

private lemma strictAntiOn_pressure_of_g_gt_Gamma (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc (0 : ℝ) T)
    (hsign : ∀ t ∈ Ioo a b, D.Gamma t < gChain n t) :
    StrictAntiOn Q.P (Icc a b) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
  · intro t ht
    exact (Q.P_deriv t (hsub ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (Q.P_deriv t (hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htmem : t ∈ Icc (0 : ℝ) T := hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hneg : D.Gamma t - gChain n t < 0 := sub_neg.mpr (hsign t ht)
    have h := mul_neg_of_pos_of_neg (Q.a_pos t htmem) hneg
    simpa [mul_comm] using h

/-- 压力临界点与 `gChain n = Γ` 的等价。 -/
lemma pressure_deriv_eq_zero_iff (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    deriv Q.P t = 0 ↔ gChain n t = D.Gamma t := by
  have hP := Q.P_deriv t ht
  rw [hP.deriv]
  have ha := Q.a_pos t ht
  constructor
  · intro h
    rcases mul_eq_zero.mp h with ha0 | hsub
    · linarith [ha, ha0]
    · linarith [sub_eq_zero.mp hsub]
  · intro hroot
    rw [hroot]
    ring

lemma criticalPoints_iff (D : ExtremumData n) {T : ℝ} (Q : PressureCurve D T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    deriv Q.P t = 0 ↔
      (∃ i, i < n ∧ t = upperCritical D i) ∨
        (∃ i, i < n ∧ t = lowerCritical D i) := by
  constructor
  · intro hzero
    have hroot := (pressure_deriv_eq_zero_iff D Q ht).mp hzero
    exact root_eq_upper_or_lower D ht.1 hroot
  · intro hcases
    have hroot : gChain n t = D.Gamma t := by
      rcases hcases with ⟨i, hi, hteq⟩ | ⟨i, hi, hteq⟩
      · rw [hteq]
        exact (upperCritical_mem D hi).2
      · rw [hteq]
        exact (lowerCritical_mem D hi).2
    exact (pressure_deriv_eq_zero_iff D Q ht).mpr hroot

/-- 命题 3.1：两类窗口中的唯一交点、临界点个数与压力严格单调区间。 -/
theorem proposition_3_1 {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    (∀ i, i < n → upperCritical D i ∈
        Ioo ((1 / 10 : ℝ) * twoStepTime n i) ((3 / 10 : ℝ) * twoStepTime n i) ∧
        gChain n (upperCritical D i) = D.Gamma (upperCritical D i)) ∧
    (∀ i, i < n → lowerCritical D i ∈
        Ioo ((5 / 2 : ℝ) * twoStepTime n i) (4 * twoStepTime n i) ∧
        gChain n (lowerCritical D i) = D.Gamma (lowerCritical D i)) ∧
    (∀ i, i < n → upperCritical D i < lowerCritical D i) ∧
    (∀ i j, i < j → j < n → lowerCritical D i < upperCritical D j) ∧
    (∀ i, i < n → deriv Q.P (upperCritical D i) = 0 ∧
        deriv Q.P (lowerCritical D i) = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) T, deriv Q.P t = 0 ↔
        (∃ i, i < n ∧ t = upperCritical D i) ∨
          (∃ i, i < n ∧ t = lowerCritical D i)) ∧
    StrictMonoOn Q.P (Icc (0 : ℝ) (upperCritical D 0)) ∧
    (∀ i, i < n →
        StrictAntiOn Q.P (Icc (upperCritical D i) (lowerCritical D i))) ∧
    (∀ i, i + 1 < n →
        StrictMonoOn Q.P (Icc (lowerCritical D i) (upperCritical D (i + 1)))) ∧
    StrictMonoOn Q.P (Icc (lowerCritical D (n - 1)) T) := by
  have hn : 0 < n := D.hn
  have hi0 : (0 : ℕ) < n := D.hn
  have hlast : n - 1 < n := by omega
  refine ⟨fun i hi => upperCritical_mem D hi, fun i hi => lowerCritical_mem D hi,
    fun i hi => upperCritical_lt_lowerCritical D hi,
    fun i j hij hj => lowerCritical_lt_upperCritical_of_lt D hij hj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · rw [pressure_deriv_eq_zero_iff D Q
        ⟨le_of_lt (upperCritical_pos D hi), le_of_lt (upperCritical_lt_T D Q hi)⟩]
      exact (upperCritical_mem D hi).2
    · rw [pressure_deriv_eq_zero_iff D Q
        ⟨le_of_lt (lowerCritical_pos D hi), le_of_lt (lowerCritical_lt_T D Q hi)⟩]
      exact (lowerCritical_mem D hi).2
  · intro t ht
    exact criticalPoints_iff D Q ht
  · apply strictMonoOn_pressure_of_g_lt_Gamma D Q
    · intro x hx
      exact ⟨hx.1, le_of_lt (lt_of_le_of_lt hx.2 (upperCritical_lt_T D Q hi0))⟩
    · exact g_lt_Gamma_on_zero_upper D
  · intro i hi
    apply strictAntiOn_pressure_of_g_gt_Gamma D Q
    · intro x hx
      exact ⟨le_of_lt (lt_of_lt_of_le (upperCritical_pos D hi) hx.1),
        le_of_lt (lt_of_le_of_lt hx.2 (lowerCritical_lt_T D Q hi))⟩
    · exact g_gt_Gamma_on_upper_lower D hi
  · intro i hi_lt
    apply strictMonoOn_pressure_of_g_lt_Gamma D Q
    · intro x hx
      have hi : i < n := by omega
      exact ⟨le_of_lt (lt_of_lt_of_le (lowerCritical_pos D hi) hx.1),
        le_of_lt (lt_of_le_of_lt hx.2 (upperCritical_lt_T D Q (by omega)))⟩
    · exact g_lt_Gamma_on_lower_next D hi_lt
  · apply strictMonoOn_pressure_of_g_lt_Gamma D Q
    · intro x hx
      exact ⟨le_of_lt (lt_of_lt_of_le (lowerCritical_pos D hlast) hx.1), hx.2⟩
    · exact g_lt_Gamma_on_lower_last D Q

/-! ## 放热累计函数的初等界 -/

lemma Sfun_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Sfun y := by
  unfold Sfun
  have h1 : (1 + y) ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : (1 + y) * Real.exp (-y) ≤ 1 := by
    calc (1 + y) * Real.exp (-y) ≤ Real.exp y * Real.exp (-y) := by
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  linarith

lemma Sfun_le_one {y : ℝ} (hy : 0 ≤ y) : Sfun y ≤ 1 := by
  unfold Sfun
  have hnonneg : 0 ≤ (1 + y) * Real.exp (-y) := by
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

lemma one_sub_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : 1 - Real.exp (-x) ≤ x := by
  have h := Real.one_sub_le_exp_neg x
  linarith

/-- `Sfun y ≤ y²/2`（`y≥0`），由 `Sfun(0)=0` 与 `Sfun'=y e^{-y}≤y` 得到。 -/
lemma Sfun_le_sq_div_two {y : ℝ} (hy : 0 ≤ y) : Sfun y ≤ y ^ 2 / 2 := by
  let h : ℝ → ℝ := fun z => z ^ 2 / 2 - Sfun z
  have hScont : Continuous Sfun :=
    continuous_iff_continuousAt.mpr (fun x => (Sfun_hasDerivAt x).continuousAt)
  have hcont : Continuous h := by
    dsimp [h]
    exact ((continuous_id.pow 2).div_const 2).sub hScont
  have hderiv : ∀ z : ℝ, HasDerivAt h (z - z * Real.exp (-z)) z := by
    intro z
    have hsq : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z := by
      have := hasDerivAt_pow 2 z
      simpa using this
    have h1 : HasDerivAt (fun w : ℝ => w ^ 2 / 2) z z := by
      have h := hsq.div_const 2
      convert h using 1
      ring
    have h2 := Sfun_hasDerivAt z
    have h3 := h1.sub h2
    convert h3 using 1
  have hmono : MonotoneOn h (Ici (0 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (D := Ici (0 : ℝ))
      (f' := fun z : ℝ => z - z * Real.exp (-z)) (convex_Ici (0 : ℝ))
      hcont.continuousOn ?_ ?_
    · intro z _hz
      exact (hderiv z).hasDerivWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 ≤ z := le_of_lt hz
      have hexp : Real.exp (-z) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      have hmul : z * Real.exp (-z) ≤ z := by
        have := mul_le_mul_of_nonneg_left hexp hz0
        simpa using this
      linarith
  have h0 : h 0 = 0 := by dsimp [h]; simp [Sfun_zero]
  have hle : h 0 ≤ h y := hmono (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp)
    (show y ∈ Ici (0 : ℝ) from hy) hy
  have hle' : 0 ≤ h y := by simpa [h0] using hle
  dsimp [h] at hle'
  linarith

lemma gChain_nonneg (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gChain n t := by
  unfold gChain
  apply Finset.sum_nonneg
  intro i hi
  rw [chainTerm_eq]
  exact add_nonneg (firstStep_nonneg n i t)
    (peak_nonneg _ _ (twoStepTime_pos hn (Finset.mem_range.mp hi)) ht)

/-- 第 `i` 条链的累计放热：第一步放热加第二步峰的积分。 -/
def cumulativeTerm (n i : ℕ) (t : ℝ) : ℝ :=
  (delta n * twoStepTime n i) * (1 - Real.exp (-t / twoStepTime n i)) +
    (80 * twoStepTime n i) * Sfun (t / twoStepTime n i)

/-- 截至时刻 `t` 的总累计放热。 -/
def cumulativeHeat (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, cumulativeTerm n i t

lemma cumulativeTerm_hasDerivAt (n i : ℕ) (t : ℝ)
    (hti : twoStepTime n i ≠ 0) :
    HasDerivAt (fun s : ℝ => cumulativeTerm n i s) (chainTerm n i t) t := by
  let ti : ℝ := twoStepTime n i
  have hti' : ti ≠ 0 := hti
  have hneg : HasDerivAt (fun s : ℝ => -s / ti) (-1 / ti) t := by
    have h := ((hasDerivAt_id t).neg).div_const ti
    simpa using h
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s / ti))
      (Real.exp (-t / ti) * (-1 / ti)) t := by
    have h := (Real.hasDerivAt_exp (-t / ti)).comp t hneg
    simpa [Function.comp_def] using h
  have h1base : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s / ti))
      (0 - Real.exp (-t / ti) * (-1 / ti)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hexp using 1
  have h1 := h1base.const_mul (delta n * ti)
  have h1' : HasDerivAt (fun s : ℝ => (delta n * ti) * (1 - Real.exp (-s / ti)))
      (delta n * Real.exp (-t / ti)) t := by
    refine h1.congr_deriv ?_
    field_simp [hti']
    ring
  have hlin : HasDerivAt (fun s : ℝ => s / ti) (1 / ti) t := by
    have h := (hasDerivAt_id t).div_const ti
    simpa using h
  have hS : HasDerivAt (fun s : ℝ => Sfun (s / ti))
      ((t / ti) * Real.exp (-(t / ti)) * (1 / ti)) t := by
    have h := (Sfun_hasDerivAt (t / ti)).comp t hlin
    simpa [Function.comp_def] using h
  have h2 := hS.const_mul (80 * ti)
  have h2' : HasDerivAt (fun s : ℝ => (80 * ti) * Sfun (s / ti))
      (80 * (t / ti) * Real.exp (-(t / ti))) t := by
    refine h2.congr_deriv ?_
    field_simp [hti']
  have hsum := h1'.add h2'
  have hfun : (fun s : ℝ => cumulativeTerm n i s) =
      fun s : ℝ => (delta n * ti) * (1 - Real.exp (-s / ti)) +
        (80 * ti) * Sfun (s / ti) := by
    funext s
    dsimp [cumulativeTerm, ti]
  rw [hfun]
  convert hsum using 1
  unfold chainTerm
  have hexp_eq : Real.exp (-t / ti) = Real.exp (-(t / ti)) := by
    congr 1
    ring
  rw [hexp_eq]
  ring

lemma cumulativeHeat_hasDerivAt (n : ℕ) (hn : 0 < n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cumulativeHeat n s) (gChain n t) t := by
  unfold cumulativeHeat gChain
  refine HasDerivAt.fun_sum ?_
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  exact cumulativeTerm_hasDerivAt n i t (twoStepTime_pos hn hi').ne'

lemma cumulativeHeat_zero (n : ℕ) : cumulativeHeat n 0 = 0 := by
  unfold cumulativeHeat cumulativeTerm
  simp [Sfun_zero]

/-- 基本定理：`∫₀ᵗ gChain = cumulativeHeat`。 -/
lemma integral_gChain_eq_cumulativeHeat (n : ℕ) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, gChain n s = cumulativeHeat n t := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ => cumulativeHeat n s) (gChain n x) x := by
    intro x _hx
    exact cumulativeHeat_hasDerivAt n hn x
  have hint : IntervalIntegrable (fun s : ℝ => gChain n s) volume (0 : ℝ) t :=
    (gChain_continuous n hn).intervalIntegrable 0 t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h, cumulativeHeat_zero]
  ring

lemma cumulativeTerm_nonneg (n i : ℕ) (hn : 0 < n) (hi : i < n) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ cumulativeTerm n i t := by
  unfold cumulativeTerm
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have hδ : 0 ≤ delta n := (delta_pos hn).le
  have hx0 : 0 ≤ t / twoStepTime n i := div_nonneg ht hti.le
  have hexp : Real.exp (-t / twoStepTime n i) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hneg : -t / twoStepTime n i = -(t / twoStepTime n i) := by ring
    rw [hneg]
    linarith
  have h1 : 0 ≤ 1 - Real.exp (-t / twoStepTime n i) := by linarith
  have hS : 0 ≤ Sfun (t / twoStepTime n i) := Sfun_nonneg hx0
  exact add_nonneg (mul_nonneg (mul_nonneg hδ hti.le) h1)
    (mul_nonneg (by positivity) hS)

lemma cumulativeHeat_ge_own (n : ℕ) (hn : 0 < n) {i : ℕ} (hi : i < n) {y : ℝ}
    (hy : 0 ≤ y) :
    (80 * twoStepTime n i) * Sfun y ≤ cumulativeHeat n (y * twoStepTime n i) := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  set t : ℝ := y * twoStepTime n i with htdef
  have ht0 : 0 ≤ t := mul_nonneg hy hti.le
  have hti_ne : twoStepTime n i ≠ 0 := hti.ne'
  have hsingle : (80 * twoStepTime n i) * Sfun y ≤ cumulativeTerm n i t := by
    unfold cumulativeTerm
    have hfactor : t / twoStepTime n i = y := by
      rw [htdef]
      field_simp [hti_ne]
    have hnegfactor : -t / twoStepTime n i = -y := by
      rw [htdef]
      field_simp [hti_ne]
    rw [hfactor, hnegfactor]
    have hfirst_nonneg : 0 ≤ (delta n * twoStepTime n i) *
        (1 - Real.exp (-y)) := by
      have hδ : 0 ≤ delta n := (delta_pos hn).le
      have hexp : Real.exp (-y) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      exact mul_nonneg (mul_nonneg hδ hti.le) (by linarith)
    linarith
  have htermnonneg : ∀ j ∈ Finset.range n, 0 ≤ cumulativeTerm n j t := by
    intro j hj
    exact cumulativeTerm_nonneg n j hn (Finset.mem_range.mp hj) ht0
  have hle := Finset.single_le_sum (s := Finset.range n)
    (f := fun j => cumulativeTerm n j t) htermnonneg (Finset.mem_range.mpr hi)
  change (80 * twoStepTime n i) * Sfun y ≤ ∑ j ∈ Finset.range n, cumulativeTerm n j t
  exact le_trans hsingle hle

lemma cumulativeTerm_le_firstBound (n j : ℕ) (hn : 0 < n) (hj : j < n) {t : ℝ}
    (ht : 0 ≤ t) :
    cumulativeTerm n j t ≤ delta n * t +
      (80 * twoStepTime n j) * Sfun (t / twoStepTime n j) := by
  unfold cumulativeTerm
  have htj : 0 < twoStepTime n j := twoStepTime_pos hn hj
  have hx0 : 0 ≤ t / twoStepTime n j := div_nonneg ht htj.le
  have hle := one_sub_exp_neg_le hx0
  have hexp : Real.exp (-t / twoStepTime n j) =
      Real.exp (-(t / twoStepTime n j)) := by
    congr 1
    ring
  rw [hexp]
  have hδ : 0 ≤ delta n := (delta_pos hn).le
  have hfirst : (delta n * twoStepTime n j) *
      (1 - Real.exp (-(t / twoStepTime n j))) ≤ delta n * t := by
    calc (delta n * twoStepTime n j) * (1 - Real.exp (-(t / twoStepTime n j)))
        ≤ (delta n * twoStepTime n j) * (t / twoStepTime n j) := by
          exact mul_le_mul_of_nonneg_left hle (mul_nonneg hδ htj.le)
      _ = delta n * t := by field_simp [htj.ne']
  linarith

lemma sum_twoStepTime_early_le {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    ∑ j ∈ Finset.range i, twoStepTime n j ≤ twoStepTime n i / 499 := by
  let r : ℝ := 1 / 500
  have hr0 : 0 ≤ r := by dsimp [r]; norm_num
  have hterm : ∀ j ∈ Finset.range i,
      twoStepTime n j = twoStepTime n i * r ^ (i - j) := by
    intro j hj
    have hji : j < i := Finset.mem_range.mp hj
    have hti : twoStepTime n i ≠ 0 := (twoStepTime_pos hn hi).ne'
    have htj : twoStepTime n j ≠ 0 := (twoStepTime_pos hn (lt_trans hji hi)).ne'
    have hratio := twoStepTime_ratio_le hn (n := n) (i := i) (j := j) (le_of_lt hji)
    have hpowpos : 0 < (500 : ℝ) ^ (i - j) := by positivity
    have hti_eq : twoStepTime n i = (500 : ℝ) ^ (i - j) * twoStepTime n j :=
      (div_eq_iff htj).mp hratio
    have htj_eq : twoStepTime n j = twoStepTime n i / (500 : ℝ) ^ (i - j) := by
      rw [eq_div_iff hpowpos.ne']
      linarith [hti_eq]
    have hpowinv : r ^ (i - j) = ((500 : ℝ) ^ (i - j))⁻¹ := by
      dsimp [r]
      rw [div_pow, one_pow, one_div]
    rw [htj_eq, hpowinv, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.mul_sum]
  have hrefl : ∑ j ∈ Finset.range i, r ^ (i - j) =
      ∑ j ∈ Finset.range i, r ^ (j + 1) := by
    have h := Finset.sum_range_reflect (fun m : ℕ => r ^ (m + 1)) i
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < i := Finset.mem_range.mp hj
    have hidx : i - 1 - j + 1 = i - j := by omega
    rw [hidx]
  rw [hrefl]
  have hgeom := geom_succ_sum_le r hr0 (by dsimp [r]; norm_num) i
  have hgeom' : ∑ j ∈ Finset.range i, r ^ (j + 1) ≤ (1 / 499 : ℝ) := by
    calc ∑ j ∈ Finset.range i, r ^ (j + 1) ≤ r / (1 - r) := hgeom
      _ = 1 / 499 := by dsimp [r]; norm_num
  have hti0 : 0 ≤ twoStepTime n i := (twoStepTime_pos hn hi).le
  calc twoStepTime n i * ∑ j ∈ Finset.range i, r ^ (j + 1)
      ≤ twoStepTime n i * (1 / 499) := mul_le_mul_of_nonneg_left hgeom' hti0
    _ = twoStepTime n i / 499 := by ring

lemma sum_late_ratio_le {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    ∑ k ∈ Finset.range (n - i - 1),
        twoStepTime n i / twoStepTime n (i + 1 + k) ≤ (1 / 499 : ℝ) := by
  let r : ℝ := 1 / 500
  have hr0 : 0 ≤ r := by dsimp [r]; norm_num
  have hterm : ∀ k ∈ Finset.range (n - i - 1),
      twoStepTime n i / twoStepTime n (i + 1 + k) = r ^ (k + 1) := by
    intro k hk
    have hk' : i + 1 + k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hratio := twoStepTime_ratio_ge hn hi hk' (by omega : i ≤ i + 1 + k)
    have hdiff : i + 1 + k - i = k + 1 := by omega
    rw [hdiff] at hratio
    dsimp [r]
    exact hratio
  rw [Finset.sum_congr rfl hterm]
  have hgeom := geom_succ_sum_le r hr0 (by dsimp [r]; norm_num) (n - i - 1)
  calc ∑ k ∈ Finset.range (n - i - 1), r ^ (k + 1) ≤ r / (1 - r) := hgeom
    _ = 1 / 499 := by dsimp [r]; norm_num

lemma cumulativeHeat_le {n i : ℕ} (hn : 0 < n) (hi : i < n) {y : ℝ}
    (hy : 0 ≤ y) :
    cumulativeHeat n (y * twoStepTime n i) ≤
      twoStepTime n i * ((1 / 10 : ℝ) * y + 80 * Sfun y +
        80 / 499 + 40 * y ^ 2 / 499) := by
  set ti : ℝ := twoStepTime n i with htidef
  set t : ℝ := y * ti with htdef
  have hti : 0 < ti := twoStepTime_pos hn hi
  have hti_ne : ti ≠ 0 := hti.ne'
  have ht0 : 0 ≤ t := mul_nonneg hy hti.le
  have hsum1 : cumulativeHeat n t ≤ (1 / 10 : ℝ) * t +
      ∑ j ∈ Finset.range n, (80 * twoStepTime n j) * Sfun (t / twoStepTime n j) := by
    calc cumulativeHeat n t
        ≤ ∑ j ∈ Finset.range n, (delta n * t +
            (80 * twoStepTime n j) * Sfun (t / twoStepTime n j)) := by
          unfold cumulativeHeat
          apply Finset.sum_le_sum
          intro j hj
          simpa [add_comm, add_left_comm, add_assoc] using
            cumulativeTerm_le_firstBound n j hn (Finset.mem_range.mp hj) ht0
      _ = (∑ j ∈ Finset.range n, delta n * t) +
            ∑ j ∈ Finset.range n, (80 * twoStepTime n j) * Sfun (t / twoStepTime n j) := by
          rw [Finset.sum_add_distrib]
      _ = (1 / 10 : ℝ) * t +
            ∑ j ∈ Finset.range n, (80 * twoStepTime n j) * Sfun (t / twoStepTime n j) := by
          congr 1
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hnd := n_mul_delta hn
          calc (n : ℝ) * (delta n * t) = ((n : ℝ) * delta n) * t := by ring
            _ = (1 / 10 : ℝ) * t := by rw [hnd]
  let sec : ℕ → ℝ := fun j => (80 * twoStepTime n j) * Sfun (t / twoStepTime n j)
  have hsplit := sum_range_split sec hi
  have hown : sec i = ti * (80 * Sfun y) := by
    dsimp [sec, t]
    have hratio : y * twoStepTime n i / twoStepTime n i = y := by
      rw [mul_comm y]
      exact mul_div_cancel_left₀ y (twoStepTime_pos hn hi).ne'
    rw [hratio]
    ring
  have hearly : ∑ j ∈ Finset.range i, sec j ≤ ti * (80 / 499) := by
    have hterm : ∀ j ∈ Finset.range i, sec j ≤ 80 * twoStepTime n j := by
      intro j hj
      have hji : j < i := Finset.mem_range.mp hj
      have htj : 0 < twoStepTime n j := twoStepTime_pos hn (lt_trans hji hi)
      have hx0 : 0 ≤ t / twoStepTime n j := div_nonneg ht0 htj.le
      have hSle : Sfun (t / twoStepTime n j) ≤ 1 := Sfun_le_one hx0
      have hcoef : 0 ≤ 80 * twoStepTime n j := by positivity
      calc sec j = (80 * twoStepTime n j) * Sfun (t / twoStepTime n j) := rfl
        _ ≤ (80 * twoStepTime n j) * 1 := mul_le_mul_of_nonneg_left hSle hcoef
        _ = 80 * twoStepTime n j := by ring
    calc ∑ j ∈ Finset.range i, sec j
        ≤ ∑ j ∈ Finset.range i, 80 * twoStepTime n j := Finset.sum_le_sum hterm
      _ = 80 * ∑ j ∈ Finset.range i, twoStepTime n j := by rw [Finset.mul_sum]
      _ ≤ 80 * (ti / 499) := by
          exact mul_le_mul_of_nonneg_left (sum_twoStepTime_early_le hn hi) (by norm_num)
      _ = ti * (80 / 499) := by ring
  have hlate : ∑ k ∈ Finset.range (n - i - 1), sec (i + 1 + k) ≤
      ti * (40 * y ^ 2 / 499) := by
    have hterm : ∀ k ∈ Finset.range (n - i - 1),
        sec (i + 1 + k) ≤
          (40 * y ^ 2 * ti) * (ti / twoStepTime n (i + 1 + k)) := by
      intro k hk
      have hk' : i + 1 + k < n := by
        have := Finset.mem_range.mp hk
        omega
      have htj : 0 < twoStepTime n (i + 1 + k) := twoStepTime_pos hn hk'
      have hx0 : 0 ≤ t / twoStepTime n (i + 1 + k) := div_nonneg ht0 htj.le
      have hSle := Sfun_le_sq_div_two hx0
      have hcoef : 0 ≤ 80 * twoStepTime n (i + 1 + k) := by positivity
      calc sec (i + 1 + k)
          = (80 * twoStepTime n (i + 1 + k)) *
              Sfun (t / twoStepTime n (i + 1 + k)) := rfl
        _ ≤ (80 * twoStepTime n (i + 1 + k)) *
              ((t / twoStepTime n (i + 1 + k)) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hSle hcoef
        _ = (40 * y ^ 2 * ti) * (ti / twoStepTime n (i + 1 + k)) := by
            dsimp [sec, t]
            field_simp [htj.ne']
            ring
    calc ∑ k ∈ Finset.range (n - i - 1), sec (i + 1 + k)
        ≤ ∑ k ∈ Finset.range (n - i - 1),
            (40 * y ^ 2 * ti) * (ti / twoStepTime n (i + 1 + k)) :=
          Finset.sum_le_sum hterm
      _ = (40 * y ^ 2 * ti) *
            ∑ k ∈ Finset.range (n - i - 1),
              ti / twoStepTime n (i + 1 + k) := by rw [Finset.mul_sum]
      _ ≤ (40 * y ^ 2 * ti) * (1 / 499) := by
          apply mul_le_mul_of_nonneg_left (sum_late_ratio_le hn hi)
          have : 0 ≤ y ^ 2 := sq_nonneg y
          positivity
      _ = ti * (40 * y ^ 2 / 499) := by ring
  have hsecond : ∑ j ∈ Finset.range n, sec j ≤
      ti * (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499) := by
    rw [hsplit, hown]
    nlinarith [hearly, hlate]
  have hfirstEq : (1 / 10 : ℝ) * t = ti * ((1 / 10 : ℝ) * y) := by
    dsimp [t]
    ring
  calc cumulativeHeat n t
      ≤ (1 / 10 : ℝ) * t + ∑ j ∈ Finset.range n, sec j := hsum1
    _ ≤ ti * ((1 / 10 : ℝ) * y) +
          ti * (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499) := by
        rw [hfirstEq]
        linarith [hsecond]
    _ = ti * ((1 / 10 : ℝ) * y + 80 * Sfun y +
          80 / 499 + 40 * y ^ 2 / 499) := by ring

/-! ## 压力差的积分表示与高度界 -/

lemma pressure_sub_eq_integral (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    Q.P u - Q.P 0 =
      ∫ s in (0 : ℝ)..u, Q.a s * (D.Gamma s - gChain n s) := by
  let f' : ℝ → ℝ := fun s => Q.a s * (D.Gamma s - gChain n s)
  have hsub : Icc (0 : ℝ) u ⊆ Icc (0 : ℝ) T :=
    fun x hx => ⟨hx.1, le_trans hx.2 huT⟩
  have hcontA : ContinuousOn Q.a (Icc (0 : ℝ) u) :=
    Q.a_continuous.mono hsub
  have hcontG : ContinuousOn (fun s : ℝ => D.Gamma s) (Icc (0 : ℝ) u) :=
    D.Gamma_continuous.continuousOn
  have hcontg : ContinuousOn (fun s : ℝ => gChain n s) (Icc (0 : ℝ) u) :=
    (gChain_continuous n D.hn).continuousOn
  have hcontF : ContinuousOn f' (Icc (0 : ℝ) u) :=
    hcontA.mul (hcontG.sub hcontg)
  have hint : IntervalIntegrable f' volume (0 : ℝ) u :=
    hcontF.intervalIntegrable_of_Icc hu0
  have hPcont : ContinuousOn Q.P (Icc (0 : ℝ) u) := by
    intro x hx
    exact (Q.P_deriv x (hsub hx)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) u, HasDerivAt Q.P (f' x) x := by
    intro x hx
    have hxmem : x ∈ Icc (0 : ℝ) T :=
      ⟨le_of_lt hx.1, le_of_lt (lt_of_lt_of_le hx.2 huT)⟩
    exact Q.P_deriv x hxmem
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0 hPcont hderiv hint
  exact h.symm

private lemma integral_const_sub_mul_eq (c d : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    {u : ℝ} (hu0 : 0 ≤ u) :
    ∫ s in (0 : ℝ)..u, (c - d * f s) =
      c * u - d * (∫ s in (0 : ℝ)..u, f s) := by
  have h1 : IntervalIntegrable (fun _ : ℝ => c) volume (0 : ℝ) u :=
    continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s : ℝ => d * f s) volume (0 : ℝ) u :=
    (continuous_const.mul hf).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, sub_zero]
  ring

lemma pressure_sub_lower (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    {i : ℕ} (hi : i < n) {y : ℝ} (hy0 : 0 ≤ y) (hy4 : y ≤ 4) :
    (((237 / 1000 : ℝ) * 10 * y) - (316 / 1000 : ℝ) *
        (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y)) *
        twoStepTime n i
      ≤ Q.P (y * twoStepTime n i) - Q.P 0 := by
  have hn : 0 < n := D.hn
  set ti : ℝ := twoStepTime n i with htidef
  set t : ℝ := y * ti with htdef
  have hti : 0 < ti := twoStepTime_pos hn hi
  have ht0 : 0 ≤ t := mul_nonneg hy0 hti.le
  have htiLe := twoStepTime_le_last hn hi
  have hlastpos : 0 < twoStepTime n (n - 1) := twoStepTime_pos hn (by omega)
  have ht_le_last : t ≤ 4 * twoStepTime n (n - 1) := by
    dsimp [t, ti]
    nlinarith [hy4, htiLe, hti]
  have htT : t ≤ T := le_of_lt (lt_of_le_of_lt ht_le_last Q.T_gt)
  have h4ti : 4 * ti < (1 / 50 : ℝ) := by
    simpa [ti] using four_mul_twoStepTime_lt_one_fifty hn hi
  have ht_le_four : t ≤ 4 * ti := by
    dsimp [t]
    nlinarith [hy4, hti]
  have ht_lt_short : t < (1 / 50 : ℝ) := lt_of_le_of_lt ht_le_four h4ti
  have hsubT : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    fun s hs => ⟨hs.1, le_trans hs.2 htT⟩
  have hsubShort : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) (1 / 50) :=
    fun s hs => ⟨hs.1, le_trans hs.2 ht_lt_short.le⟩
  have hPint := pressure_sub_eq_integral D Q ht0 htT
  have hpoint : ∀ s ∈ Icc (0 : ℝ) t,
      (((237 / 1000 : ℝ) * 10) - (316 / 1000 : ℝ) * gChain n s) ≤
        Q.a s * (D.Gamma s - gChain n s) := by
    intro s hs
    have hsShort : s ∈ Icc (0 : ℝ) (1 / 50) := hsubShort hs
    have hGgt := D.Gamma_short_gt s hsShort
    have hGpos : 0 < D.Gamma s := lt_of_lt_of_le (by norm_num) hGgt.le
    have hAlo := ha_lo s hsShort
    have hAhi := ha_hi s hsShort
    have hg0 := gChain_nonneg n hn hs.1
    have h1 : ((237 / 1000 : ℝ) * 10) < Q.a s * D.Gamma s := by
      calc ((237 / 1000 : ℝ) * 10)
          ≤ (237 / 1000 : ℝ) * D.Gamma s :=
            mul_le_mul_of_nonneg_left hGgt.le (by norm_num)
        _ < Q.a s * D.Gamma s := mul_lt_mul_of_pos_right hAlo hGpos
    have h2 : Q.a s * gChain n s ≤ (316 / 1000 : ℝ) * gChain n s :=
      mul_le_mul_of_nonneg_right hAhi.le hg0
    have hEq : Q.a s * (D.Gamma s - gChain n s) =
        Q.a s * D.Gamma s - Q.a s * gChain n s := by ring
    rw [hEq]
    linarith
  have hcontInt : ContinuousOn
      (fun s : ℝ => Q.a s * (D.Gamma s - gChain n s)) (Icc (0 : ℝ) t) := by
    have hA : ContinuousOn Q.a (Icc (0 : ℝ) t) := Q.a_continuous.mono hsubT
    have hG : ContinuousOn (fun s : ℝ => D.Gamma s) (Icc (0 : ℝ) t) :=
      D.Gamma_continuous.continuousOn
    have hg : ContinuousOn (fun s : ℝ => gChain n s) (Icc (0 : ℝ) t) :=
      (gChain_continuous n hn).continuousOn
    exact hA.mul (hG.sub hg)
  have hintInt : IntervalIntegrable
      (fun s : ℝ => Q.a s * (D.Gamma s - gChain n s)) volume (0 : ℝ) t :=
    hcontInt.intervalIntegrable_of_Icc ht0
  have hcontCmp : Continuous (fun s : ℝ =>
      ((237 / 1000 : ℝ) * 10) - (316 / 1000 : ℝ) * gChain n s) :=
    continuous_const.sub (continuous_const.mul (gChain_continuous n hn))
  have hintCmp : IntervalIntegrable
      (fun s : ℝ => ((237 / 1000 : ℝ) * 10) - (316 / 1000 : ℝ) * gChain n s)
      volume (0 : ℝ) t := hcontCmp.intervalIntegrable 0 t
  have hmono := intervalIntegral.integral_mono_on ht0 hintCmp hintInt hpoint
  have hIntg_eq : ∫ s in (0 : ℝ)..t, gChain n s = cumulativeHeat n t :=
    integral_gChain_eq_cumulativeHeat n hn ht0
  have hIntg_le : ∫ s in (0 : ℝ)..t, gChain n s ≤
      ti * (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y) := by
    rw [hIntg_eq]
    simpa [t, ti, add_comm, add_left_comm, add_assoc] using cumulativeHeat_le hn hi hy0
  have hIntf_eq := integral_const_sub_mul_eq (c := ((237 / 1000 : ℝ) * 10))
    (d := (316 / 1000 : ℝ)) (f := fun s : ℝ => gChain n s)
    (gChain_continuous n hn) ht0
  have hIntf_ge : ti * ((((237 / 1000 : ℝ) * 10) * y) - (316 / 1000 : ℝ) *
        (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y))
      ≤ ∫ s in (0 : ℝ)..t,
          ((((237 / 1000 : ℝ) * 10) - (316 / 1000 : ℝ) * gChain n s)) := by
    rw [hIntf_eq]
    have hd0 : 0 ≤ (316 / 1000 : ℝ) := by norm_num
    have hmul : (316 / 1000 : ℝ) * (∫ s in (0 : ℝ)..t, gChain n s) ≤
        (316 / 1000 : ℝ) * (ti * (80 * Sfun y + 80 / 499 +
          40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y)) :=
      mul_le_mul_of_nonneg_left hIntg_le hd0
    have hCt : ((237 / 1000 : ℝ) * 10) * t =
        ti * (((237 / 1000 : ℝ) * 10) * y) := by
      rw [htdef]
      ring
    nlinarith [hmul, hCt]
  have hmono_le : ∫ s in (0 : ℝ)..t,
        ((((237 / 1000 : ℝ) * 10) - (316 / 1000 : ℝ) * gChain n s)) ≤
      Q.P t - Q.P 0 := by
    calc ∫ s in (0 : ℝ)..t,
          ((((237 / 1000 : ℝ) * 10) - (316 / 1000 : ℝ) * gChain n s))
        ≤ ∫ s in (0 : ℝ)..t, Q.a s * (D.Gamma s - gChain n s) := hmono
      _ = Q.P t - Q.P 0 := hPint.symm
  have hgoal_t : ti * ((((237 / 1000 : ℝ) * 10) * y) - (316 / 1000 : ℝ) *
        (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y))
      ≤ Q.P t - Q.P 0 := le_trans hIntf_ge hmono_le
  rw [mul_comm] at hgoal_t
  simpa [t, ti] using hgoal_t

lemma pressure_sub_upper (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    {i : ℕ} (hi : i < n) {y : ℝ} (hy0 : 0 ≤ y) (hy4 : y ≤ 4) :
    Q.P (y * twoStepTime n i) - Q.P 0 ≤
      (((316 / 1000 : ℝ) * (153 / 10 : ℝ) * y) -
        (237 / 1000 : ℝ) * (80 * Sfun y)) * twoStepTime n i := by
  have hn : 0 < n := D.hn
  set ti : ℝ := twoStepTime n i with htidef
  set t : ℝ := y * ti with htdef
  have hti : 0 < ti := twoStepTime_pos hn hi
  have ht0 : 0 ≤ t := mul_nonneg hy0 hti.le
  have htiLe := twoStepTime_le_last hn hi
  have hlastpos : 0 < twoStepTime n (n - 1) := twoStepTime_pos hn (by omega)
  have ht_le_last : t ≤ 4 * twoStepTime n (n - 1) := by
    dsimp [t, ti]
    nlinarith [hy4, htiLe, hti]
  have htT : t ≤ T := le_of_lt (lt_of_le_of_lt ht_le_last Q.T_gt)
  have h4ti : 4 * ti < (1 / 50 : ℝ) := by
    simpa [ti] using four_mul_twoStepTime_lt_one_fifty hn hi
  have ht_le_four : t ≤ 4 * ti := by
    dsimp [t]
    nlinarith [hy4, hti]
  have ht_lt_short : t < (1 / 50 : ℝ) := lt_of_le_of_lt ht_le_four h4ti
  have hsubT : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    fun s hs => ⟨hs.1, le_trans hs.2 htT⟩
  have hsubShort : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) (1 / 50) :=
    fun s hs => ⟨hs.1, le_trans hs.2 ht_lt_short.le⟩
  have hPint := pressure_sub_eq_integral D Q ht0 htT
  have hpoint : ∀ s ∈ Icc (0 : ℝ) t,
      Q.a s * (D.Gamma s - gChain n s) ≤
        (((316 / 1000 : ℝ) * (153 / 10 : ℝ)) -
          (237 / 1000 : ℝ) * gChain n s) := by
    intro s hs
    have hsShort : s ∈ Icc (0 : ℝ) (1 / 50) := hsubShort hs
    have hGgt := D.Gamma_short_gt s hsShort
    have hGlt := D.Gamma_short_lt s hsShort
    have hGpos : 0 < D.Gamma s := lt_of_lt_of_le (by norm_num) hGgt.le
    have hAlo := ha_lo s hsShort
    have hAhi := ha_hi s hsShort
    have hg0 := gChain_nonneg n hn hs.1
    have h1 : Q.a s * D.Gamma s ≤
        ((316 / 1000 : ℝ) * (153 / 10 : ℝ)) := by
      calc Q.a s * D.Gamma s
          ≤ (316 / 1000 : ℝ) * D.Gamma s :=
            mul_le_mul_of_nonneg_right hAhi.le hGpos.le
        _ ≤ (316 / 1000 : ℝ) * (153 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hGlt.le (by norm_num)
    have h2 : (237 / 1000 : ℝ) * gChain n s ≤ Q.a s * gChain n s :=
      mul_le_mul_of_nonneg_right hAlo.le hg0
    have hEq : Q.a s * (D.Gamma s - gChain n s) =
        Q.a s * D.Gamma s - Q.a s * gChain n s := by ring
    rw [hEq]
    linarith
  have hcontInt : ContinuousOn
      (fun s : ℝ => Q.a s * (D.Gamma s - gChain n s)) (Icc (0 : ℝ) t) := by
    have hA : ContinuousOn Q.a (Icc (0 : ℝ) t) := Q.a_continuous.mono hsubT
    have hG : ContinuousOn (fun s : ℝ => D.Gamma s) (Icc (0 : ℝ) t) :=
      D.Gamma_continuous.continuousOn
    have hg : ContinuousOn (fun s : ℝ => gChain n s) (Icc (0 : ℝ) t) :=
      (gChain_continuous n hn).continuousOn
    exact hA.mul (hG.sub hg)
  have hintInt : IntervalIntegrable
      (fun s : ℝ => Q.a s * (D.Gamma s - gChain n s)) volume (0 : ℝ) t :=
    hcontInt.intervalIntegrable_of_Icc ht0
  have hcontCmp : Continuous (fun s : ℝ =>
      ((316 / 1000 : ℝ) * (153 / 10 : ℝ)) - (237 / 1000 : ℝ) * gChain n s) :=
    continuous_const.sub (continuous_const.mul (gChain_continuous n hn))
  have hintCmp : IntervalIntegrable
      (fun s : ℝ => ((316 / 1000 : ℝ) * (153 / 10 : ℝ)) -
        (237 / 1000 : ℝ) * gChain n s) volume (0 : ℝ) t :=
    hcontCmp.intervalIntegrable 0 t
  have hmono := intervalIntegral.integral_mono_on ht0 hintInt hintCmp hpoint
  have hIntg_eq : ∫ s in (0 : ℝ)..t, gChain n s = cumulativeHeat n t :=
    integral_gChain_eq_cumulativeHeat n hn ht0
  have hIntg_ge : (80 * ti) * Sfun y ≤ ∫ s in (0 : ℝ)..t, gChain n s := by
    rw [hIntg_eq]
    simpa [t, ti] using cumulativeHeat_ge_own n hn hi hy0
  have hIntf_eq := integral_const_sub_mul_eq
    (c := ((316 / 1000 : ℝ) * (153 / 10 : ℝ))) (d := (237 / 1000 : ℝ))
    (f := fun s : ℝ => gChain n s) (gChain_continuous n hn) ht0
  have hIntf_le : ∫ s in (0 : ℝ)..t,
        (((316 / 1000 : ℝ) * (153 / 10 : ℝ)) - (237 / 1000 : ℝ) * gChain n s)
      ≤ ti * ((((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * y) -
          (237 / 1000 : ℝ) * (80 * Sfun y)) := by
    rw [hIntf_eq]
    have hd0 : 0 ≤ (237 / 1000 : ℝ) := by norm_num
    have hmul : (237 / 1000 : ℝ) * ((80 * ti) * Sfun y) ≤
        (237 / 1000 : ℝ) * (∫ s in (0 : ℝ)..t, gChain n s) :=
      mul_le_mul_of_nonneg_left hIntg_ge hd0
    have hCt : ((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * t =
        ti * (((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * y) := by
      rw [htdef]
      ring
    nlinarith [hmul, hCt]
  have hmono_le : Q.P t - Q.P 0 ≤ ∫ s in (0 : ℝ)..t,
        (((316 / 1000 : ℝ) * (153 / 10 : ℝ)) - (237 / 1000 : ℝ) * gChain n s) := by
    calc Q.P t - Q.P 0
        = ∫ s in (0 : ℝ)..t, Q.a s * (D.Gamma s - gChain n s) := hPint
      _ ≤ ∫ s in (0 : ℝ)..t,
          (((316 / 1000 : ℝ) * (153 / 10 : ℝ)) - (237 / 1000 : ℝ) * gChain n s) :=
            hmono
  have hgoal_t : Q.P t - Q.P 0 ≤
      ti * ((((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * y) -
        (237 / 1000 : ℝ) * (80 * Sfun y)) := le_trans hmono_le hIntf_le
  rw [mul_comm] at hgoal_t
  simpa [t, ti] using hgoal_t

/-! ## `Sfun` 在两个求值点的数值界 -/

lemma exp_one_tenth_lt : Real.exp ((1 / 10 : ℝ)) < 1.105171 := by
  have h := Real.exp_bound (x := (1 / 10 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  have h2 := (abs_le.mp h).2
  linarith

lemma exp_neg_one_tenth_gt : (1 / 1.105171 : ℝ) < Real.exp (-(1 / 10 : ℝ)) := by
  have hpos : 0 < Real.exp ((1 / 10 : ℝ)) := Real.exp_pos _
  have hinv : (1 : ℝ) / 1.105171 < 1 / Real.exp ((1 / 10 : ℝ)) :=
    one_div_lt_one_div_of_lt hpos exp_one_tenth_lt
  have hneg : Real.exp (-(1 / 10 : ℝ)) = 1 / Real.exp ((1 / 10 : ℝ)) := by
    rw [Real.exp_neg]
    simp [one_div]
  rwa [hneg]

/-- 论文中 `S(0.1)<0.00468`。 -/
lemma Sfun_one_tenth_lt : Sfun ((1 / 10 : ℝ)) < (468 / 100000 : ℝ) := by
  have h1 := exp_neg_one_tenth_gt
  have h2 : (1.1 : ℝ) * (1 / 1.105171) <
      (1.1 : ℝ) * Real.exp (-(1 / 10 : ℝ)) :=
    mul_lt_mul_of_pos_left h1 (by norm_num)
  have h3 : (0.99532 : ℝ) < (1.1 : ℝ) * (1 / 1.105171) := by norm_num
  have h4 : (0.99532 : ℝ) < (1.1 : ℝ) * Real.exp (-(1 / 10 : ℝ)) :=
    lt_trans h3 h2
  unfold Sfun
  have hratio : (1 : ℝ) + (1 / 10 : ℝ) = 1.1 := by norm_num
  rw [hratio]
  norm_num at h4 ⊢
  linarith

/-- 论文中 `S(2)>0.59`。 -/
lemma Sfun_two_gt : (0.59 : ℝ) < Sfun 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) (n := 7)
  norm_num [Finset.sum_range_succ] at hsum
  have hExp : (300 / 41 : ℝ) < Real.exp 2 := by linarith
  have hpos : 0 < (300 / 41 : ℝ) := by norm_num
  have hinv : (Real.exp 2)⁻¹ < (300 / 41 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos 2) hpos).mpr hExp
  have hexpneg : Real.exp (-(2 : ℝ)) = (Real.exp 2)⁻¹ := by
    rw [Real.exp_neg]
  have hlt : Real.exp (-(2 : ℝ)) < 41 / 300 := by
    calc Real.exp (-(2 : ℝ)) = (Real.exp 2)⁻¹ := hexpneg
      _ < (300 / 41 : ℝ)⁻¹ := hinv
      _ = 41 / 300 := by norm_num
  unfold Sfun
  have h3 : (3 : ℝ) * Real.exp (-(2 : ℝ)) < 3 * (41 / 300) :=
    mul_lt_mul_of_pos_left hlt (by norm_num)
  norm_num at h3 ⊢
  linarith

/-! ## 由命题 3.1 提取的压力单调性 -/

lemma pressure_strictMonoOn_zero_upper (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    StrictMonoOn Q.P (Icc (0 : ℝ) (upperCritical D 0)) := by
  rcases proposition_3_1 D Q with ⟨_, _, _, _, _, _, h, _, _, _⟩
  exact h

lemma pressure_strictAntiOn_upper_lower (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {i : ℕ} (hi : i < n) :
    StrictAntiOn Q.P (Icc (upperCritical D i) (lowerCritical D i)) := by
  rcases proposition_3_1 D Q with ⟨_, _, _, _, _, _, _, h, _, _⟩
  exact h i hi

lemma pressure_strictMonoOn_lower_next (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {i : ℕ} (hi : i + 1 < n) :
    StrictMonoOn Q.P (Icc (lowerCritical D i) (upperCritical D (i + 1))) := by
  rcases proposition_3_1 D Q with ⟨_, _, _, _, _, _, _, _, h, _⟩
  exact h i hi

lemma pressure_strictMonoOn_lower_last (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    StrictMonoOn Q.P (Icc (lowerCritical D (n - 1)) T) := by
  rcases proposition_3_1 D Q with ⟨_, _, _, _, _, _, _, _, _, h⟩
  exact h

/-! ## 四个极值高度估计 -/

lemma pressure_one_tenth_lower (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    {i : ℕ} (hi : i < n) :
    (0.06 : ℝ) * twoStepTime n i <
      Q.P ((1 / 10 : ℝ) * twoStepTime n i) - Q.P 0 := by
  have hp := pressure_sub_lower D Q ha_lo ha_hi hi (y := (1 / 10 : ℝ))
    (by norm_num) (by norm_num)
  have hB : 80 * Sfun ((1 / 10 : ℝ)) + 80 / 499 +
      40 * ((1 / 10 : ℝ)) ^ 2 / 499 + (1 / 10 : ℝ) * (1 / 10 : ℝ) < 0.546 := by
    nlinarith [Sfun_one_tenth_lt]
  have hcoef : (0.06 : ℝ) <
      (((237 / 1000 : ℝ) * 10 * (1 / 10 : ℝ)) - (316 / 1000 : ℝ) *
        (80 * Sfun ((1 / 10 : ℝ)) + 80 / 499 +
          40 * ((1 / 10 : ℝ)) ^ 2 / 499 + (1 / 10 : ℝ) * (1 / 10 : ℝ))) := by
    nlinarith [hB]
  have hpos := twoStepTime_pos D.hn hi
  have hm := mul_lt_mul_of_pos_right hcoef hpos
  linarith

lemma pressure_two_upper (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    {i : ℕ} (hi : i < n) :
    Q.P (2 * twoStepTime n i) - Q.P 0 < -(1.5 : ℝ) * twoStepTime n i := by
  have hp := pressure_sub_upper D Q ha_lo ha_hi hi (y := (2 : ℝ))
    (by norm_num) (by norm_num)
  have hcoef : ((316 / 1000 : ℝ) * (153 / 10 : ℝ) * 2) -
      (237 / 1000 : ℝ) * (80 * Sfun 2) < -(1.5 : ℝ) := by
    nlinarith [Sfun_two_gt]
  have hpos := twoStepTime_pos D.hn hi
  have hm := mul_lt_mul_of_pos_right hcoef hpos
  linarith

lemma pressure_upperCritical_upper (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    {i : ℕ} (hi : i < n) :
    Q.P (upperCritical D i) - Q.P 0 < (1.46 : ℝ) * twoStepTime n i := by
  have hn : 0 < n := D.hn
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  let y : ℝ := upperCritical D i / twoStepTime n i
  have hu := (upperCritical_mem D hi).1
  have hy0 : 0 ≤ y := div_nonneg (le_of_lt (upperCritical_pos D hi)) hti.le
  have hy_lt : y < (3 / 10 : ℝ) := by
    rw [div_lt_iff₀ hti]
    nlinarith [hu.2]
  have hy4 : y ≤ 4 := by nlinarith [hy_lt]
  have hp := pressure_sub_upper D Q ha_lo ha_hi hi hy0 hy4
  have hymul : y * twoStepTime n i = upperCritical D i := by
    dsimp [y]
    field_simp [hti.ne']
  have hp' : Q.P (upperCritical D i) - Q.P 0 ≤
      (((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * y -
        (237 / 1000 : ℝ) * (80 * Sfun y)) * twoStepTime n i := by
    simpa [hymul] using hp
  have hSnonneg : 0 ≤ Sfun y := Sfun_nonneg hy0
  have hcoef : ((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * y -
      (237 / 1000 : ℝ) * (80 * Sfun y) < 1.46 := by
    have hCpos : 0 < (316 / 1000 : ℝ) * (153 / 10 : ℝ) := by norm_num
    have h1 : ((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * y <
        ((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * (3 / 10) :=
      mul_lt_mul_of_pos_left hy_lt hCpos
    have h2 : 0 ≤ (237 / 1000 : ℝ) * (80 * Sfun y) := by
      positivity
    have h3 : ((316 / 1000 : ℝ) * (153 / 10 : ℝ)) * (3 / 10) < 1.46 := by
      norm_num
    linarith
  have hm := mul_lt_mul_of_pos_right hcoef hti
  linarith

lemma pressure_lowerCritical_lower (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    {i : ℕ} (hi : i < n) :
    Q.P 0 - Q.P (lowerCritical D i) < 26 * twoStepTime n i := by
  have hn : 0 < n := D.hn
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  let y : ℝ := lowerCritical D i / twoStepTime n i
  have hl := (lowerCritical_mem D hi).1
  have hy0 : 0 ≤ y := div_nonneg (le_of_lt (lowerCritical_pos D hi)) hti.le
  have hy_lt : y < 4 := by
    rw [div_lt_iff₀ hti]
    nlinarith [hl.2]
  have hy4 : y ≤ 4 := le_of_lt hy_lt
  have hp := pressure_sub_lower D Q ha_lo ha_hi hi hy0 hy4
  have hymul : y * twoStepTime n i = lowerCritical D i := by
    dsimp [y]
    field_simp [hti.ne']
  have hp' : ((((237 / 1000 : ℝ) * 10 * y) - (316 / 1000 : ℝ) *
        (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y)) *
          twoStepTime n i) ≤ Q.P (lowerCritical D i) - Q.P 0 := by
    simpa [hymul] using hp
  have hCy_nonneg : 0 ≤ (((237 / 1000 : ℝ) * 10 * y) * twoStepTime n i) := by
    have : 0 ≤ (237 / 1000 : ℝ) * 10 * y := by positivity
    exact mul_nonneg this hti.le
  have hB : 80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y <
      80 + 720 / 499 + 0.4 := by
    have hSle := Sfun_le_one hy0
    have hy2 : y ^ 2 < 16 := by nlinarith [hy_lt, hy0]
    nlinarith [hSle, hy2, hy_lt, hy0]
  have hcoef : (316 / 1000 : ℝ) *
      (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y) < 26 := by
    nlinarith [hB]
  have hbound : Q.P 0 - Q.P (lowerCritical D i) ≤
      ((316 / 1000 : ℝ) *
        (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y)) *
        twoStepTime n i := by
    have hneg : -(((316 / 1000 : ℝ) *
          (80 * Sfun y + 80 / 499 + 40 * y ^ 2 / 499 + (1 / 10 : ℝ) * y)) *
          twoStepTime n i) ≤ Q.P (lowerCritical D i) - Q.P 0 := by
      nlinarith [hp', hCy_nonneg]
    linarith
  have hm := mul_lt_mul_of_pos_right hcoef hti
  linarith

lemma pressure_one_tenth_lt_upperCritical (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {i : ℕ} (hi : i < n) :
    Q.P ((1 / 10 : ℝ) * twoStepTime n i) < Q.P (upperCritical D i) := by
  have hn : 0 < n := D.hn
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have hu := (upperCritical_mem D hi).1
  by_cases hi0 : i = 0
  · subst i
    have hmono := pressure_strictMonoOn_zero_upper D Q
    refine hmono ?_ ?_ hu.1
    · exact ⟨by positivity, by linarith [hu.1]⟩
    · exact ⟨le_of_lt (upperCritical_pos D hi), le_rfl⟩
  · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
    have hi' : i - 1 + 1 < n := by omega
    have hmono := pressure_strictMonoOn_lower_next D Q (i := i - 1) hi'
    have him : i - 1 + 1 = i := by omega
    have hmono' : StrictMonoOn Q.P
        (Icc (lowerCritical D (i - 1)) (upperCritical D i)) := by
      simpa [him] using hmono
    have hsucc : twoStepTime n i = 500 * twoStepTime n (i - 1) := by
      have h := twoStepTime_succ hn hi'
      simpa [show i - 1 + 1 = i by omega] using h
    have hprepos : 0 < twoStepTime n (i - 1) := twoStepTime_pos hn (by omega)
    have hlx := (lowerCritical_mem D (show i - 1 < n by omega)).1.2
    have hmemX : (1 / 10 : ℝ) * twoStepTime n i ∈
        Icc (lowerCritical D (i - 1)) (upperCritical D i) := by
      constructor
      · have hlt : lowerCritical D (i - 1) < 4 * twoStepTime n (i - 1) := hlx
        have h4 : 4 * twoStepTime n (i - 1) < (1 / 10 : ℝ) * twoStepTime n i := by
          rw [hsucc]
          nlinarith [hprepos]
        exact le_of_lt (lt_trans hlt h4)
      · exact le_of_lt hu.1
    have hmemY : upperCritical D i ∈
        Icc (lowerCritical D (i - 1)) (upperCritical D i) := by
      constructor
      · exact le_of_lt (lowerCritical_lt_upperCritical_of_lt D (by omega : i - 1 < i) hi)
      · exact le_rfl
    exact hmono' hmemX hmemY hu.1

lemma pressure_lowerCritical_lt_two (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {i : ℕ} (hi : i < n) :
    Q.P (lowerCritical D i) < Q.P (2 * twoStepTime n i) := by
  have hn : 0 < n := D.hn
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have hu := (upperCritical_mem D hi).1
  have hl := (lowerCritical_mem D hi).1
  have hanti := pressure_strictAntiOn_upper_lower D Q hi
  have h2mem : (2 * twoStepTime n i) ∈
      Icc (upperCritical D i) (lowerCritical D i) := by
    constructor
    · exact le_of_lt (by nlinarith [hu.2, hti])
    · exact le_of_lt (by nlinarith [hl.1, hti])
  have hlmem : lowerCritical D i ∈
      Icc (upperCritical D i) (lowerCritical D i) :=
    ⟨le_of_lt (upperCritical_lt_lowerCritical D hi), le_rfl⟩
  have hlt : 2 * twoStepTime n i < lowerCritical D i := by
    nlinarith [hl.1, hti]
  exact hanti h2mem hlmem hlt

lemma height_upperCritical_lower (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    {i : ℕ} (hi : i < n) :
    (0.06 : ℝ) * twoStepTime n i <
      Q.P (upperCritical D i) - Q.P 0 := by
  have h1 := pressure_one_tenth_lower D Q ha_lo ha_hi hi
  have h2 := pressure_one_tenth_lt_upperCritical D Q hi
  linarith

lemma height_lowerCritical_upper (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    {i : ℕ} (hi : i < n) :
    (1.5 : ℝ) * twoStepTime n i <
      Q.P 0 - Q.P (lowerCritical D i) := by
  have h1 := pressure_two_upper D Q ha_lo ha_hi hi
  have h2 := pressure_lowerCritical_lt_two D Q hi
  linarith

/-- 引理 3.2：极值高度估计与严格嵌套次序。

这里 `Q.P 0` 即论文中的出口压力 `p_f`。各极值与 `p_f` 的四个估计
`0.06 t_i < A_i-p_f < 1.46 t_i`、`1.5 t_i < p_f-B_i < 26 t_i`
以及由相邻尺度比 `500` 推出的严格嵌套
`B_j < B_i < p_f < A_i < A_j`（`i<j`）均在此给出。
端点不等式 `0<B_n`、`A_n<p_in` 还需要 `p_f>0` 与 `P(t_*)` 的具体下界，
不属于本接口的结论；可由调用方作为额外前提衔接。 -/
theorem lemma_3_2 {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ)) :
    (∀ i, i < n →
      (0.06 : ℝ) * twoStepTime n i <
          Q.P (upperCritical D i) - Q.P 0 ∧
        Q.P (upperCritical D i) - Q.P 0 <
          (1.46 : ℝ) * twoStepTime n i ∧
        (1.5 : ℝ) * twoStepTime n i <
          Q.P 0 - Q.P (lowerCritical D i) ∧
        Q.P 0 - Q.P (lowerCritical D i) <
          26 * twoStepTime n i) ∧
    (∀ i, i < n →
      Q.P (lowerCritical D i) < Q.P 0 ∧
        Q.P 0 < Q.P (upperCritical D i)) ∧
    (∀ i j, i < j → j < n →
      Q.P (upperCritical D i) < Q.P (upperCritical D j) ∧
        Q.P (lowerCritical D j) < Q.P (lowerCritical D i)) := by
  have hheight : ∀ i, i < n →
      (0.06 : ℝ) * twoStepTime n i < Q.P (upperCritical D i) - Q.P 0 ∧
        Q.P (upperCritical D i) - Q.P 0 < (1.46 : ℝ) * twoStepTime n i ∧
        (1.5 : ℝ) * twoStepTime n i < Q.P 0 - Q.P (lowerCritical D i) ∧
        Q.P 0 - Q.P (lowerCritical D i) < 26 * twoStepTime n i := by
    intro i hi
    exact ⟨height_upperCritical_lower D Q ha_lo ha_hi hi,
      pressure_upperCritical_upper D Q ha_lo ha_hi hi,
      height_lowerCritical_upper D Q ha_lo ha_hi hi,
      pressure_lowerCritical_lower D Q ha_lo ha_hi hi⟩
  refine ⟨hheight, ?_, ?_⟩
  · intro i hi
    have h := hheight i hi
    constructor
    · linarith [h.2.2.1]
    · linarith [h.1]
  · intro i j hij hj
    have hi : i < n := lt_trans hij hj
    have hAi : Q.P (upperCritical D i) - Q.P 0 <
        (1.46 : ℝ) * twoStepTime n i := (hheight i hi).2.1
    have hAj : (0.06 : ℝ) * twoStepTime n j <
        Q.P (upperCritical D j) - Q.P 0 := (hheight j hj).1
    have hBi : Q.P 0 - Q.P (lowerCritical D i) <
        26 * twoStepTime n i := (hheight i hi).2.2.2
    have hBj : (1.5 : ℝ) * twoStepTime n j <
        Q.P 0 - Q.P (lowerCritical D j) := (hheight j hj).2.2.1
    have h500 := twoStepTime_ge_500_mul D.hn hi hij
    have htpi := twoStepTime_pos D.hn hi
    have htpj := twoStepTime_pos D.hn hj
    constructor
    · have hcoef : (1.46 : ℝ) * twoStepTime n i <
          (0.06 : ℝ) * twoStepTime n j := by
        nlinarith [h500, htpi, htpj]
      linarith
    · have hcoef : 26 * twoStepTime n i <
          (1.5 : ℝ) * twoStepTime n j := by
        nlinarith [h500, htpi, htpj]
      linarith

/-- 端点次序的衔接形式：若另有 `p_f>26t_{n-1}` 与 `A_{n-1}<P(T)`，
则由引理 3.2 得到论文式 (3.1.1) 两端的 `0<B_n` 与 `A_n<p_in`。 -/
theorem lemma_3_2_endpoint_order {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    (hPf_gt : 26 * twoStepTime n (n - 1) < Q.P 0)
    (hPT_gt : Q.P (upperCritical D (n - 1)) < Q.P T) :
    (0 : ℝ) < Q.P (lowerCritical D (n - 1)) ∧
      Q.P (upperCritical D (n - 1)) < Q.P T := by
  have hlast : n - 1 < n := by have := D.hn; omega
  have h := lemma_3_2 D Q ha_lo ha_hi
  have hBn : Q.P 0 - Q.P (lowerCritical D (n - 1)) <
      26 * twoStepTime n (n - 1) :=
    (h.1 (n - 1) hlast).2.2.2
  constructor
  · linarith
  · exact hPT_gt

/-! ## 临界点个数的显式基数形式 -/

/-- 在 `[0,T]` 内 `P'(t)=0` 的临界点恰有 `2n` 个。 -/
theorem criticalPoints_ncard {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    Set.ncard {t : ℝ | t ∈ Icc (0 : ℝ) T ∧ deriv Q.P t = 0} = 2 * n := by
  classical
  let Su : Finset ℝ := (Finset.range n).image (upperCritical D)
  let Sl : Finset ℝ := (Finset.range n).image (lowerCritical D)
  let S : Finset ℝ := Su ∪ Sl
  have hinjU : Set.InjOn (upperCritical D) (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < n := by simpa using hi
    have hj' : j < n := by simpa using hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := upperCritical_lt_upperCritical_of_lt D hlt hj'
      rw [hij] at h
      exact (lt_irrefl _ h).elim
    · have h := upperCritical_lt_upperCritical_of_lt D hgt hi'
      rw [hij] at h
      exact (lt_irrefl _ h).elim
  have hinjL : Set.InjOn (lowerCritical D) (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < n := by simpa using hi
    have hj' : j < n := by simpa using hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := lowerCritical_lt_lowerCritical_of_lt D hlt hj'
      rw [hij] at h
      exact (lt_irrefl _ h).elim
    · have h := lowerCritical_lt_lowerCritical_of_lt D hgt hi'
      rw [hij] at h
      exact (lt_irrefl _ h).elim
  have hdisj : Disjoint Su Sl := by
    rw [Finset.disjoint_left]
    intro x hxU hxL
    rcases Finset.mem_image.mp hxU with ⟨i, hiMem, rfl⟩
    rcases Finset.mem_image.mp hxL with ⟨j, hjMem, hxeq⟩
    have hi : i < n := Finset.mem_range.mp hiMem
    have hj : j < n := Finset.mem_range.mp hjMem
    rcases lt_trichotomy i j with hij | heq | hji
    · have h1 := upperCritical_lt_lowerCritical D hi
      have h2 := lowerCritical_lt_upperCritical_of_lt D hij hj
      have h3 := upperCritical_lt_lowerCritical D hj
      linarith [hxeq, h1, h2, h3]
    · subst j
      have h1 := upperCritical_lt_lowerCritical D hi
      linarith [hxeq, h1]
    · have h1 := lowerCritical_lt_upperCritical_of_lt D hji hi
      linarith [hxeq, h1]
  have hcardU : Su.card = n := by
    rw [Finset.card_image_of_injOn hinjU]
    simp [Su]
  have hcardL : Sl.card = n := by
    rw [Finset.card_image_of_injOn hinjL]
    simp [Sl]
  have hcardS : S.card = 2 * n := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj, hcardU, hcardL]
    omega
  have hset : {t : ℝ | t ∈ Icc (0 : ℝ) T ∧ deriv Q.P t = 0} = (S : Set ℝ) := by
    ext t
    constructor
    · intro ht
      have hcases := (criticalPoints_iff D Q ht.1).mp ht.2
      rw [Finset.mem_coe]
      dsimp [S]
      rcases hcases with ⟨i, hi, hti⟩ | ⟨i, hi, hti⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hti.symm⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hti.symm⟩
    · intro ht
      rw [Finset.mem_coe] at ht
      dsimp [S] at ht
      rcases Finset.mem_union.mp ht with hu | hl
      · rcases Finset.mem_image.mp hu with ⟨i, hiMem, rfl⟩
        have hi := Finset.mem_range.mp hiMem
        constructor
        · exact ⟨le_of_lt (upperCritical_pos D hi),
            le_of_lt (upperCritical_lt_T D Q hi)⟩
        · exact (pressure_deriv_eq_zero_iff D Q
            ⟨le_of_lt (upperCritical_pos D hi),
              le_of_lt (upperCritical_lt_T D Q hi)⟩).mpr (upperCritical_mem D hi).2
      · rcases Finset.mem_image.mp hl with ⟨i, hiMem, rfl⟩
        have hi := Finset.mem_range.mp hiMem
        constructor
        · exact ⟨le_of_lt (lowerCritical_pos D hi),
            le_of_lt (lowerCritical_lt_T D Q hi)⟩
        · exact (pressure_deriv_eq_zero_iff D Q
            ⟨le_of_lt (lowerCritical_pos D hi),
              le_of_lt (lowerCritical_lt_T D Q hi)⟩).mpr (lowerCritical_mem D hi).2
  rw [hset, Set.ncard_coe_finset]
  exact hcardS

end TransonicReaction

end
