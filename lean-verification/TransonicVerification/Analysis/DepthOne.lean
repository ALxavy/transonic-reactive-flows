import Mathlib

/-!
# 深度一网络的解数分类（抽象压力曲线）

本模块形式化论文 `sensitivity.tex` 第 148--158 行中“深度一网络的解数分类”的
纯分析内核，即定理 1.1 中 `M(1) = 2` 不依赖 ODE 全局构造的部分。

论文中深度一网络的放热率为
`g(t) = ∑ j, q_j * κ_j * exp(-κ_j t)`，由 `q_j ≥ 0` 与 `∑ q_j ≤ 2/5` 得：
`g` 连续、非负、非增，且 `t * g(t) ≤ (2/5) / exp 1`。在物理区域 `t ≥ 0` 上，
由阈值 `Γ > 15/2` 可知 `g = Γ` 的零点只能落在短时区间 `[0, 1/50)` 内。
在短时区间内还已知 `10 < Γ < 153/10`，且在交点处 `0 < Γ' < 90`。

本模块不构造 ODE 解，也不定义几何量 `r, J, H, η, B, β`；这些结论的接口由
`DepthOneData` 的字段显式列出，后续 ODE 层只需给出实例。压力曲线满足
`P'(t) = a(t) * (Γ(t) - g(t))`；这里要求 `a > 0` 在整个区间 `[0,T]` 上成立。
事实上论文中 `a = m b / (R^2 d) > 0` 在全段成立，而仅在短时区间给出 `a` 的
数值上下界。若只假设 `a > 0` 在短时区间内成立，则长时段 `P` 的单调性无法推出，
解数分类也不再成立，故这里把全段正性作为压力曲线的显式前提。

主要结果：

* `DepthOneData.zero_lt_short`：任何零点都满足 `t < 1/50`，因而在物理区域
  `t ≥ 0` 上零点位于 `[0, 1/50)`；
* `DepthOneData.zero_unique`：`g = Γ` 至多有一个零点；
* `DepthOneData.exists_unique_zero_of_gt`：若 `g(0) > Γ(0)`，则恰有一个零点，
  且位于 `(0, 1/50)` 内；
* `DepthOneData.zero_eq_zero_of_le`：若 `g(0) ≤ Γ(0)`，则在 `t ≥ 0` 上唯一的
  可能零点是 `0`；
* `depthOne_solutionCount_of_g0_le` 与 `depthOne_solutionCount_of_g0_gt`：
  压力曲线在开区间 `(0,T)` 内取给定值的次数（即论文的 `M(1)` 计数约定）的
  精确公式；
* `depthOne_solutionCount_classification_of_g0_gt`：当 `P(0) < P(T)` 时，
  0/1/2 解的完整分类；
* `depthOne_solutionCount_le_two`：对任意 `p` 至多两个解；
* `depthOne_exists_two_solutions`：在 `g(0) > Γ(0)` 时确有某个 `p` 恰好两个解；
* `exp16_bound`、`DepthOneData.g0_gt_of_exp16` 与
  `depthOne_example_two_solutions`：验证论文例子 `g(t) = 16 e^{-40t}` 满足放热率
  上界，并由 `Γ(0) < 153/10 < 16` 自动得到 `g(0) > Γ(0)` 与两解结论。
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace TransonicReaction

/-! ### 深度一数据的抽象接口 -/

/-- 深度一网络的放热率 `g` 与阈值 `Γ` 在论文第 2 章所需的抽象性质。

`g_bound` 采用论文中 `t * g(t) ≤ (2/5) / exp 1` 的除法形式；`t > 0` 时二者等价。
`Gamma_deriv` 同时记录了零点处的可微性与 `0 < Γ' < 90`；`Gamma_short_gt` 与
`Gamma_short_lt` 是引理 2.4 在短时区间上的 `10 < Γ < 153/10`。 -/
structure DepthOneData where
  g : ℝ → ℝ
  Gamma : ℝ → ℝ
  g_continuous : Continuous g
  g_nonneg : ∀ t, 0 ≤ g t
  g_antitone : Antitone g
  g_bound : ∀ t, 0 < t → g t ≤ (2 / 5 : ℝ) / (Real.exp 1 * t)
  Gamma_continuous : Continuous Gamma
  Gamma_gt : ∀ t, (15 / 2 : ℝ) < Gamma t
  Gamma_short_gt : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (10 : ℝ) < Gamma t
  Gamma_short_lt : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Gamma t < (153 / 10 : ℝ)
  Gamma_deriv : ∀ t, g t = Gamma t →
    HasDerivAt Gamma (deriv Gamma t) t ∧
      (0 : ℝ) < deriv Gamma t ∧ deriv Gamma t < 90

/-- 压力曲线 `P` 满足 `P' = a (Γ - g)`，并要求 `a > 0` 在整个区间 `[0,T]` 上成立。
`T` 对应论文中的 `t_*`；论文已证 `t_* > 0.28 > 1/50`。 -/
structure DepthOnePressure (D : DepthOneData) (T : ℝ) where
  P : ℝ → ℝ
  a : ℝ → ℝ
  T_pos : 0 < T
  short_le_T : (1 / 50 : ℝ) ≤ T
  a_pos : ∀ t ∈ Icc (0 : ℝ) T, 0 < a t
  P_deriv : ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivAt P (a t * (D.Gamma t - D.g t)) t

/-- 开区间 `(0,T)` 内压力曲线取给定值 `p` 的次数。这与论文的计数约定一致：
两个端点 `t=0` 与 `t=t_*` 均不计入，故 `p_e = p_f` 时只计右侧分支上的解，
`p_e = p_in` 时不计解。 -/
def depthOneSolutionCount (T : ℝ) (P : ℝ → ℝ) (p : ℝ) : ℕ :=
  Set.ncard {t : ℝ | t ∈ Ioo (0 : ℝ) T ∧ P t = p}

/-! ### 导数正性给出的局部符号 -/

/-- 若 `f'(x) > 0`，则在 `x` 右侧充分近处 `f(x) < f(t)`。 -/
lemma exists_right_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {x c : ℝ}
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

/-- 若 `f'(x) > 0`，则在 `x` 左侧充分近处 `f(t) < f(x)`。 -/
lemma exists_left_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {x c : ℝ}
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

/-! ### 零点定位与唯一性 -/

lemma DepthOneData.g_lt_Gamma_of_ge_short (D : DepthOneData) {t : ℝ}
    (ht : (1 / 50 : ℝ) ≤ t) : D.g t < D.Gamma t := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hbound := D.g_bound t htpos
  have hden_le : (2 / 5 : ℝ) / (Real.exp 1 * t) ≤
      (2 / 5 : ℝ) / (Real.exp 1 * (1 / 50)) := by
    refine div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (Real.exp_pos 1) (by norm_num)) ?_
    exact mul_le_mul_of_nonneg_left ht (Real.exp_pos 1).le
  have h20 : (2 / 5 : ℝ) / (Real.exp 1 * (1 / 50)) = 20 / Real.exp 1 := by
    field_simp
    norm_num
  have hlt : (20 : ℝ) / Real.exp 1 < 15 / 2 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have hGamma := D.Gamma_gt t
  linarith

/-- 任何 `g = Γ` 的零点都满足 `t < 1/50`；在物理区域 `t ≥ 0` 上即位于
`[0, 1/50)`。 -/
theorem DepthOneData.zero_lt_short (D : DepthOneData) {t : ℝ}
    (ht : D.g t = D.Gamma t) : t < 1 / 50 := by
  by_contra hnot
  have hge : (1 / 50 : ℝ) ≤ t := le_of_not_gt hnot
  exact (D.g_lt_Gamma_of_ge_short hge).ne ht

/-- 连续非增曲线与在每个交点处导数为正的连续曲线至多相交一次。 -/
theorem unique_crossing_of_antitone {g Γ : ℝ → ℝ}
    (hg : Continuous g) (hΓ : Continuous Γ) (hanti : Antitone g)
    (hderiv : ∀ x, g x = Γ x → HasDerivAt Γ (deriv Γ x) x ∧ 0 < deriv Γ x)
    {s t : ℝ} (hs : g s = Γ s) (ht : g t = Γ t) : s = t := by
  have hcont : Continuous (fun x : ℝ => g x - Γ x) := hg.sub hΓ
  have key : ∀ ⦃a b : ℝ⦄, a < b → g a = Γ a → g b = Γ b → False := by
    intro a b hab ha hb
    -- 在 `a` 右侧 `g - Γ < 0`。
    obtain ⟨δa, hδapos, hδa⟩ :=
      exists_right_lt_of_hasDerivAt_pos (hderiv a ha).1 (hderiv a ha).2
    let t₁ : ℝ := (a + min b (a + δa)) / 2
    have ht₁Ioo : t₁ ∈ Ioo a (min b (a + δa)) := by
      have hmin : a < min b (a + δa) := lt_min hab (by linarith)
      constructor <;> dsimp [t₁] <;> linarith
    have ht₁a : t₁ < a + δa := lt_of_lt_of_le ht₁Ioo.2 (min_le_right _ _)
    have ht₁b : t₁ < b := lt_of_lt_of_le ht₁Ioo.2 (min_le_left _ _)
    have h₁ : g t₁ - Γ t₁ < 0 := by
      have hΓ' : Γ a < Γ t₁ := hδa t₁ ⟨ht₁Ioo.1, ht₁a⟩
      have hg' : g t₁ ≤ g a := hanti ht₁Ioo.1.le
      linarith
    -- 取集合 `S = {t ≥ t₁ | g t - Γ t ≥ 0}` 的下确界。
    let S : Set ℝ := {x : ℝ | t₁ ≤ x ∧ 0 ≤ g x - Γ x}
    have hSne : S.Nonempty := ⟨b, ht₁b.le, by rw [hb]; simp⟩
    have hSbdd : BddBelow S := ⟨t₁, fun x hx => hx.1⟩
    have hSclosed : IsClosed S := by
      have h1 : IsClosed {x : ℝ | t₁ ≤ x} := isClosed_Ici
      have h2 : IsClosed {x : ℝ | (0 : ℝ) ≤ g x - Γ x} :=
        isClosed_le continuous_const hcont
      exact h1.inter h2
    let c : ℝ := sInf S
    have hcS : c ∈ S := hSclosed.csInf_mem hSne hSbdd
    have hcgt : t₁ < c := by
      rcases lt_or_eq_of_le hcS.1 with hlt | heq
      · exact hlt
      · exfalso
        have hge : 0 ≤ g t₁ - Γ t₁ := by simpa [c, ← heq] using hcS.2
        linarith
    have hcnonneg : 0 ≤ g c - Γ c := hcS.2
    have hneg_between : ∀ x ∈ Ioo t₁ c, g x - Γ x < 0 := by
      intro x hx
      by_contra hnot
      have hge : 0 ≤ g x - Γ x := le_of_not_gt hnot
      have hxS : x ∈ S := ⟨hx.1.le, hge⟩
      have hle : c ≤ x := csInf_le hSbdd hxS
      linarith [hx.2]
    have hc_le : g c - Γ c ≤ 0 := by
      have hlim : Tendsto (fun x : ℝ => g x - Γ x) (𝓝[<] c)
          (𝓝 (g c - Γ c)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hcgt] with x hx
      exact (hneg_between x hx).le
    have hc_zero : g c = Γ c := by
      have : g c - Γ c = 0 := le_antisymm hc_le hcnonneg
      exact sub_eq_zero.mp this
    -- 在零点 `c` 左侧 `g - Γ > 0`，与 `(t₁,c)` 上为负矛盾。
    obtain ⟨δc, hδcpos, hδc⟩ :=
      exists_left_lt_of_hasDerivAt_pos (hderiv c hc_zero).1
        (hderiv c hc_zero).2
    let δ : ℝ := min δc (c - t₁)
    have hδpos : 0 < δ := lt_min hδcpos (by linarith)
    let x : ℝ := c - δ / 2
    have hxleft : x ∈ Ioo (c - δc) c := by
      constructor
      · have hδle : δ ≤ δc := min_le_left _ _
        dsimp [x]
        linarith
      · dsimp [x]
        linarith
    have hxgt : t₁ < x := by
      have hδle : δ ≤ c - t₁ := min_le_right _ _
      dsimp [x]
      linarith
    have hxlt : x < c := by dsimp [x]; linarith
    have hΓx : Γ x < Γ c := hδc x hxleft
    have hgx : g c ≤ g x := hanti hxlt.le
    have hpos : 0 < g x - Γ x := by linarith
    linarith [hneg_between x ⟨hxgt, hxlt⟩, hpos]
  rcases lt_trichotomy s t with hst | heq | hts
  · exact (key hst hs ht).elim
  · exact heq
  · exact (key hts ht hs).elim

/-- **零点唯一性**：`g` 非增，且 `Γ` 在每个交点处严格递增，则 `g - Γ`
在全实轴至多有一个零点。这里不需要 `g` 可微，也不需要 `Γ` 在非零点可微。 -/
theorem DepthOneData.zero_unique (D : DepthOneData) {s t : ℝ}
    (hs : D.g s = D.Gamma s) (ht : D.g t = D.Gamma t) : s = t :=
  unique_crossing_of_antitone D.g_continuous D.Gamma_continuous D.g_antitone
    (fun x hx => ⟨(D.Gamma_deriv x hx).1, (D.Gamma_deriv x hx).2.1⟩) hs ht

/-- 若 `g(0) ≤ Γ(0)`，则在物理区域 `t ≥ 0` 上，`g = Γ` 的唯一可能零点是 `0`。 -/
theorem DepthOneData.zero_eq_zero_of_le (D : DepthOneData)
    (h0 : D.g 0 ≤ D.Gamma 0) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : D.g z = D.Gamma z) : z = 0 := by
  by_contra hne
  have hzpos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hne)
  have hzlt : z < 1 / 50 := D.zero_lt_short hz
  · 
    have h0neg : D.g 0 - D.Gamma 0 < 0 := by
      have hle : D.g 0 - D.Gamma 0 ≤ 0 := sub_nonpos.mpr h0
      refine lt_of_le_of_ne hle ?_
      intro hzero
      have h0eq : D.g 0 = D.Gamma 0 := sub_eq_zero.mp hzero
      exact hne (D.zero_unique hz h0eq)
    have hneg_between : ∀ x ∈ Ioo (0 : ℝ) z, D.g x - D.Gamma x < 0 := by
      intro x hx
      by_contra hnot
      have hge : 0 ≤ D.g x - D.Gamma x := le_of_not_gt hnot
      rcases eq_or_lt_of_le hge with hxeq | hxgt
      · have hzero : D.g x = D.Gamma x := sub_eq_zero.mp hxeq.symm
        have hxz : x = z := D.zero_unique hzero hz
        linarith [hx.2]
      · have hcont : Continuous (fun y : ℝ => D.g y - D.Gamma y) :=
          D.g_continuous.sub D.Gamma_continuous
        have hmem : (0 : ℝ) ∈ Icc (D.g 0 - D.Gamma 0) (D.g x - D.Gamma x) :=
          ⟨h0neg.le, hxgt.le⟩
        obtain ⟨c, hc, hcval⟩ :=
          intermediate_value_Icc hx.1.le hcont.continuousOn hmem
        have hceq : D.g c = D.Gamma c := by linarith [hcval]
        have hcz : c = z := D.zero_unique hceq hz
        have hcx : c < x := by
          have hcne : c ≠ x := by
            intro h; rw [h] at hcval; linarith [hxgt]
          exact lt_of_le_of_ne hc.2 hcne
        linarith [hx.2]
    obtain ⟨δ, hδpos, hδ⟩ :=
      exists_left_lt_of_hasDerivAt_pos (D.Gamma_deriv z hz).1 (D.Gamma_deriv z hz).2.1
    let δ' : ℝ := min δ (z / 2)
    have hδ'pos : 0 < δ' := lt_min hδpos (by linarith)
    let x : ℝ := z - δ' / 2
    have hxmem : x ∈ Ioo (z - δ) z := by
      constructor
      · have hδle : δ' ≤ δ := min_le_left _ _
        dsimp [x]
        linarith
      · dsimp [x]
        linarith
    have hxIoo : x ∈ Ioo (0 : ℝ) z := by
      constructor
      · have hδle : δ' ≤ z / 2 := min_le_right _ _
        dsimp [x]
        linarith
      · dsimp [x]
        linarith
    have hΓx : D.Gamma x < D.Gamma z := hδ x hxmem
    have hgx : D.g z ≤ D.g x := D.g_antitone hxIoo.2.le
    have hpos : 0 < D.g x - D.Gamma x := by linarith
    linarith [hneg_between x hxIoo, hpos]

/-- 若 `g(0) > Γ(0)`，则 `g = Γ` 恰有一个零点，且该零点位于 `(0, 1/50)`。 -/
theorem DepthOneData.exists_unique_zero_of_gt (D : DepthOneData)
    (h0 : D.Gamma 0 < D.g 0) :
    ∃! z : ℝ, z ∈ Ioo (0 : ℝ) (1 / 50) ∧ D.g z = D.Gamma z := by
  have hcont : Continuous (fun x : ℝ => D.g x - D.Gamma x) :=
    D.g_continuous.sub D.Gamma_continuous
  have h0pos : (0 : ℝ) < D.g 0 - D.Gamma 0 := sub_pos.mpr h0
  have hshort : D.g (1 / 50) - D.Gamma (1 / 50) < 0 :=
    sub_neg.mpr (D.g_lt_Gamma_of_ge_short le_rfl)
  have hmem : (0 : ℝ) ∈ Icc (D.g (1 / 50) - D.Gamma (1 / 50))
      (D.g 0 - D.Gamma 0) := ⟨hshort.le, h0pos.le⟩
  obtain ⟨z, hzIcc, hzval⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 50) hcont.continuousOn hmem
  have hz_eq : D.g z = D.Gamma z := by linarith [hzval]
  have hzIoo : z ∈ Ioo (0 : ℝ) (1 / 50) := by
    constructor
    · have hne : z ≠ 0 := by
        intro hz0; rw [hz0] at hzval; linarith [h0pos]
      exact lt_of_le_of_ne hzIcc.1 (Ne.symm hne)
    · have hne : z ≠ 1 / 50 := by
        intro hz1; rw [hz1] at hzval; linarith [hshort]
      exact lt_of_le_of_ne hzIcc.2 hne
  refine ⟨z, ⟨hzIoo, hz_eq⟩, ?_⟩
  intro y hy
  exact D.zero_unique hy.2 hz_eq

/-- 若 `g(0) ≤ Γ(0)`，则在物理区域 `t > 0` 上恒有 `g(t) < Γ(t)`。 -/
theorem DepthOneData.g_lt_Gamma_of_g0_le (D : DepthOneData)
    (h0 : D.g 0 ≤ D.Gamma 0) {t : ℝ} (ht : 0 < t) : D.g t < D.Gamma t := by
  by_contra hnot
  have hge : (0 : ℝ) ≤ D.g t - D.Gamma t := sub_nonneg.mpr (le_of_not_gt hnot)
  have hcont : Continuous (fun x : ℝ => D.g x - D.Gamma x) :=
    D.g_continuous.sub D.Gamma_continuous
  have hshort : D.g (1 / 50) - D.Gamma (1 / 50) < 0 :=
    sub_neg.mpr (D.g_lt_Gamma_of_ge_short le_rfl)
  rcases eq_or_lt_of_le hge with heq | hgt
  · have hzero : D.g t = D.Gamma t := sub_eq_zero.mp heq.symm
    have htzero : t = 0 := D.zero_eq_zero_of_le h0 ht.le hzero
    linarith
  · rcases lt_trichotomy t (1 / 50) with htlt | hteq | htgt
    · have hmem : (0 : ℝ) ∈ Icc (D.g (1 / 50) - D.Gamma (1 / 50))
          (D.g t - D.Gamma t) := ⟨hshort.le, hgt.le⟩
      obtain ⟨c, hc, hcval⟩ :=
        intermediate_value_Icc' htlt.le hcont.continuousOn hmem
      have hceq : D.g c = D.Gamma c := by linarith [hcval]
      have hcz : c = 0 := D.zero_eq_zero_of_le h0 (le_trans ht.le hc.1) hceq
      linarith [hc.1, hcz, ht]
    · rw [hteq] at hgt
      linarith
    · have hmem : (0 : ℝ) ∈ Icc (D.g (1 / 50) - D.Gamma (1 / 50))
          (D.g t - D.Gamma t) := ⟨hshort.le, hgt.le⟩
      obtain ⟨c, hc, hcval⟩ :=
        intermediate_value_Icc htgt.le hcont.continuousOn hmem
      have hceq : D.g c = D.Gamma c := by linarith [hcval]
      have hcz : c = 0 := D.zero_eq_zero_of_le h0 (le_trans (by norm_num) hc.1) hceq
      linarith [hc.1, hcz]

/-! ### 临界零点与压力单调性的符号接口 -/

/-- 深度一数据的临界时间：`g = Γ` 的零点集合的下确界。
在 `g(0) > Γ(0)` 的情形（`DepthOneData.depthOneZero_spec`）它就是唯一零点。 -/
noncomputable def depthOneZero (D : DepthOneData) : ℝ :=
  sInf {t : ℝ | D.g t = D.Gamma t}

/-- 当 `g(0) > Γ(0)` 时，`depthOneZero` 是位于 `(0, 1/50)` 的唯一零点，且一切零点
都等于它。 -/
theorem DepthOneData.depthOneZero_spec (D : DepthOneData)
    (h0 : D.Gamma 0 < D.g 0) :
    depthOneZero D ∈ Ioo (0 : ℝ) (1 / 50) ∧
      D.g (depthOneZero D) = D.Gamma (depthOneZero D) ∧
      ∀ t, D.g t = D.Gamma t → t = depthOneZero D := by
  obtain ⟨z, ⟨hzmem, hzEq⟩, _⟩ := D.exists_unique_zero_of_gt h0
  have hset : {t : ℝ | D.g t = D.Gamma t} = {z} := by
    ext t
    constructor
    · intro ht
      exact D.zero_unique ht hzEq
    · intro ht
      rw [Set.mem_singleton_iff.mp ht]
      exact hzEq
  have hzero : depthOneZero D = z := by
    rw [depthOneZero, hset, csInf_singleton]
  refine ⟨?_, ?_, ?_⟩
  · rw [hzero]; exact hzmem
  · rw [hzero]; exact hzEq
  · intro t ht
    rw [hzero]
    exact D.zero_unique ht hzEq

/-- 若 `g(0) > Γ(0)`，则在临界零点左侧（且 `t > 0`）有 `g > Γ`。 -/
theorem DepthOneData.g_gt_Gamma_between (D : DepthOneData)
    (h0 : D.Gamma 0 < D.g 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (depthOneZero D)) : D.Gamma t < D.g t := by
  obtain ⟨hzmem, hzEq, hzuniq⟩ := D.depthOneZero_spec h0
  by_contra hnot
  have hle : D.g t - D.Gamma t ≤ 0 := sub_nonpos.mpr (le_of_not_gt hnot)
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hcont : Continuous (fun x : ℝ => D.g x - D.Gamma x) :=
      D.g_continuous.sub D.Gamma_continuous
    have h0pos : (0 : ℝ) < D.g 0 - D.Gamma 0 := sub_pos.mpr h0
    have hmem : (0 : ℝ) ∈ Icc (D.g t - D.Gamma t) (D.g 0 - D.Gamma 0) :=
      ⟨hlt.le, h0pos.le⟩
    obtain ⟨c, hc, hcval⟩ :=
      intermediate_value_Icc' ht.1.le hcont.continuousOn hmem
    have hceq : D.g c = D.Gamma c := by linarith [hcval]
    have hcz : c = depthOneZero D := hzuniq c hceq
    have hclt : c < t := by
      have hcne : c ≠ t := by
        intro h; rw [h] at hcval; linarith [hlt]
      exact lt_of_le_of_ne hc.2 hcne
    linarith [ht.2, hclt, hcz]
  · have hzero : D.g t = D.Gamma t := sub_eq_zero.mp heq
    have htz : t = depthOneZero D := hzuniq t hzero
    linarith [ht.2]

/-- 若 `g(0) > Γ(0)`，则在临界零点右侧有 `g < Γ`。 -/
theorem DepthOneData.g_lt_Gamma_after (D : DepthOneData)
    (h0 : D.Gamma 0 < D.g 0) {t : ℝ}
    (ht : depthOneZero D < t) : D.g t < D.Gamma t := by
  obtain ⟨hzmem, hzEq, hzuniq⟩ := D.depthOneZero_spec h0
  by_cases htge : (1 / 50 : ℝ) ≤ t
  · exact D.g_lt_Gamma_of_ge_short htge
  · have htlt : t < 1 / 50 := lt_of_not_ge htge
    by_contra hnot
    have hge : D.Gamma t ≤ D.g t := le_of_not_gt hnot
    rcases lt_or_eq_of_le hge with hgt | heq
    · have hcont : Continuous (fun x : ℝ => D.g x - D.Gamma x) :=
        D.g_continuous.sub D.Gamma_continuous
      have hshort : D.g (1 / 50) - D.Gamma (1 / 50) < 0 :=
        sub_neg.mpr (D.g_lt_Gamma_of_ge_short le_rfl)
      have hpos : (0 : ℝ) < D.g t - D.Gamma t := sub_pos.mpr hgt
      have hmem : (0 : ℝ) ∈ Icc (D.g (1 / 50) - D.Gamma (1 / 50))
          (D.g t - D.Gamma t) := ⟨hshort.le, hpos.le⟩
      obtain ⟨c, hc, hcval⟩ :=
        intermediate_value_Icc' htlt.le hcont.continuousOn hmem
      have hceq : D.g c = D.Gamma c := by linarith [hcval]
      have hcz : c = depthOneZero D := hzuniq c hceq
      have hcgt : t < c := by
        have hcne : c ≠ t := by
          intro h; rw [h] at hcval; linarith [hpos]
        exact lt_of_le_of_ne hc.1 (Ne.symm hcne)
      linarith [ht, hcgt, hcz]
    · have hzero : D.g t = D.Gamma t := heq.symm
      have htz : t = depthOneZero D := hzuniq t hzero
      linarith

/-! ### 压力曲线的严格单调段 -/

/-- 在 `g < Γ` 的区间上，压力曲线严格递增。 -/
private lemma strictMonoOn_of_pressure_g_lt_Gamma
    {D : DepthOneData} {T : ℝ} (Q : DepthOnePressure D T) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc (0 : ℝ) T)
    (h : ∀ t ∈ Ioo a b, D.g t < D.Gamma t) :
    StrictMonoOn Q.P (Icc a b) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
  · intro t ht
    exact (Q.P_deriv t (hsub ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htmem : t ∈ Icc (0 : ℝ) T :=
      hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact (Q.P_deriv t htmem).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htmem : t ∈ Icc (0 : ℝ) T :=
      hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hsign : (0 : ℝ) < D.Gamma t - D.g t := sub_pos.mpr (h t ht)
    exact mul_pos (Q.a_pos t htmem) hsign

/-- 在 `g > Γ` 的区间上，压力曲线严格递减。 -/
private lemma strictAntiOn_of_pressure_g_gt_Gamma
    {D : DepthOneData} {T : ℝ} (Q : DepthOnePressure D T) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc (0 : ℝ) T)
    (h : ∀ t ∈ Ioo a b, D.Gamma t < D.g t) :
    StrictAntiOn Q.P (Icc a b) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
  · intro t ht
    exact (Q.P_deriv t (hsub ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htmem : t ∈ Icc (0 : ℝ) T :=
      hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact (Q.P_deriv t htmem).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htmem : t ∈ Icc (0 : ℝ) T :=
      hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hsign : D.Gamma t - D.g t < 0 := sub_neg.mpr (h t ht)
    exact mul_neg_of_pos_of_neg (Q.a_pos t htmem) hsign

private lemma strictMonoOn_pressure_of_g0_le
    {D : DepthOneData} {T : ℝ} (Q : DepthOnePressure D T)
    (h0 : D.g 0 ≤ D.Gamma 0) :
    StrictMonoOn Q.P (Icc (0 : ℝ) T) :=
  strictMonoOn_of_pressure_g_lt_Gamma (D := D) (T := T) (Q := Q)
    (a := 0) (b := T) subset_rfl (fun _ ht => D.g_lt_Gamma_of_g0_le h0 ht.1)

private lemma strictAntiOn_pressure_left
    {D : DepthOneData} {T : ℝ} (Q : DepthOnePressure D T)
    (h0 : D.Gamma 0 < D.g 0) :
    StrictAntiOn Q.P (Icc (0 : ℝ) (depthOneZero D)) := by
  have hzT : depthOneZero D < T :=
    lt_of_lt_of_le (D.depthOneZero_spec h0).1.2 Q.short_le_T
  refine strictAntiOn_of_pressure_g_gt_Gamma (D := D) (T := T) (Q := Q)
    (a := 0) (b := depthOneZero D) ?_ ?_
  · intro t ht
    exact ⟨ht.1, le_trans ht.2 hzT.le⟩
  · intro t ht
    exact D.g_gt_Gamma_between h0 ht

private lemma strictMonoOn_pressure_right
    {D : DepthOneData} {T : ℝ} (Q : DepthOnePressure D T)
    (h0 : D.Gamma 0 < D.g 0) :
    StrictMonoOn Q.P (Icc (depthOneZero D) T) := by
  have hz0 : 0 < depthOneZero D := (D.depthOneZero_spec h0).1.1
  refine strictMonoOn_of_pressure_g_lt_Gamma (D := D) (T := T) (Q := Q)
    (a := depthOneZero D) (b := T) ?_ ?_
  · intro t ht
    exact ⟨le_trans hz0.le ht.1, ht.2⟩
  · intro t ht
    exact D.g_lt_Gamma_after h0 ht.1

/-! ### 严格单调分支上的根数 -/

/-- 严格递增分支 `[a,b]` 在开区间 `(a,b)` 内至多一个根；其根数为
`f(a) < p < f(b)` 的示性函数。 -/
lemma finite_ncard_roots_strictMonoOn_Ioo
    {f : ℝ → ℝ} {a b p : ℝ} (hab : a < b)
    (hfcont : ContinuousOn f (Icc a b))
    (hfmono : StrictMonoOn f (Icc a b)) :
    ({x : ℝ | x ∈ Ioo a b ∧ f x = p}.Finite) ∧
      Set.ncard {x : ℝ | x ∈ Ioo a b ∧ f x = p} =
        (if f a < p ∧ p < f b then 1 else 0) := by
  by_cases hp : f a < p ∧ p < f b
  · obtain ⟨x, hxIcc, hxp⟩ :=
      intermediate_value_Icc hab.le hfcont ⟨hp.1.le, hp.2.le⟩
    have hxIoo : x ∈ Ioo a b := by
      have hneA : x ≠ a := by
        intro hxa
        have hfa : f a = p := by rw [← hxa]; exact hxp
        linarith [hp.1]
      have hneB : x ≠ b := by
        intro hxb
        have hfb : f b = p := by rw [← hxb]; exact hxp
        linarith [hp.2]
      exact ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hneA), lt_of_le_of_ne hxIcc.2 hneB⟩
    have hset : {x : ℝ | x ∈ Ioo a b ∧ f x = p} = {x} := by
      ext y
      constructor
      · rintro ⟨hyIoo, hyp⟩
        have hyMem : y ∈ Icc a b := ⟨le_of_lt hyIoo.1, le_of_lt hyIoo.2⟩
        have hxMem : x ∈ Icc a b := ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩
        exact hfmono.injOn hyMem hxMem (by rw [hyp, hxp])
      · rintro rfl
        exact ⟨hxIoo, hxp⟩
    refine ⟨?_, ?_⟩
    · rw [hset]
      exact Set.finite_singleton x
    · rw [hset]
      simp [hp]
  · have hempty : {x : ℝ | x ∈ Ioo a b ∧ f x = p} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hyIoo, hyp⟩
      apply hp
      have hyMem : y ∈ Icc a b := ⟨le_of_lt hyIoo.1, le_of_lt hyIoo.2⟩
      have haMem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
      have hbMem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
      rw [← hyp]
      exact ⟨hfmono haMem hyMem hyIoo.1, hfmono hyMem hbMem hyIoo.2⟩
    refine ⟨?_, ?_⟩
    · rw [hempty]
      exact Set.finite_empty
    · rw [hempty]
      simp [hp]

/-- 严格递减分支 `[a,b]` 的对应根数公式，条件为 `f(b) < p < f(a)`。 -/
lemma finite_ncard_roots_strictAntiOn_Ioo
    {f : ℝ → ℝ} {a b p : ℝ} (hab : a < b)
    (hfcont : ContinuousOn f (Icc a b))
    (hfanti : StrictAntiOn f (Icc a b)) :
    ({x : ℝ | x ∈ Ioo a b ∧ f x = p}.Finite) ∧
      Set.ncard {x : ℝ | x ∈ Ioo a b ∧ f x = p} =
        (if f b < p ∧ p < f a then 1 else 0) := by
  by_cases hp : f b < p ∧ p < f a
  · obtain ⟨x, hxIcc, hxp⟩ :=
      intermediate_value_Icc' hab.le hfcont ⟨hp.1.le, hp.2.le⟩
    have hxIoo : x ∈ Ioo a b := by
      have hneA : x ≠ a := by
        intro hxa
        have hfa : f a = p := by rw [← hxa]; exact hxp
        linarith [hp.2]
      have hneB : x ≠ b := by
        intro hxb
        have hfb : f b = p := by rw [← hxb]; exact hxp
        linarith [hp.1]
      exact ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hneA), lt_of_le_of_ne hxIcc.2 hneB⟩
    have hset : {x : ℝ | x ∈ Ioo a b ∧ f x = p} = {x} := by
      ext y
      constructor
      · rintro ⟨hyIoo, hyp⟩
        have hyMem : y ∈ Icc a b := ⟨le_of_lt hyIoo.1, le_of_lt hyIoo.2⟩
        have hxMem : x ∈ Icc a b := ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩
        exact hfanti.injOn hyMem hxMem (by rw [hyp, hxp])
      · rintro rfl
        exact ⟨hxIoo, hxp⟩
    refine ⟨?_, ?_⟩
    · rw [hset]
      exact Set.finite_singleton x
    · rw [hset]
      simp [hp]
  · have hempty : {x : ℝ | x ∈ Ioo a b ∧ f x = p} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hyIoo, hyp⟩
      apply hp
      have hyMem : y ∈ Icc a b := ⟨le_of_lt hyIoo.1, le_of_lt hyIoo.2⟩
      have haMem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
      have hbMem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
      rw [← hyp]
      exact ⟨hfanti hyMem hbMem hyIoo.2, hfanti haMem hyMem hyIoo.1⟩
    refine ⟨?_, ?_⟩
    · rw [hempty]
      exact Set.finite_empty
    · rw [hempty]
      simp [hp]

/-- 把 `(a,b)` 在内部点 `c` 处切开：左右开区间根与切点根互斥。 -/
lemma ncard_roots_Ioo_split_point
    (f : ℝ → ℝ) (a c b p : ℝ) (hac : a < c) (hcb : c < b)
    (hfinL : ({x : ℝ | x ∈ Ioo a c ∧ f x = p}).Finite)
    (hfinR : ({x : ℝ | x ∈ Ioo c b ∧ f x = p}).Finite) :
    ({x : ℝ | x ∈ Ioo a b ∧ f x = p}).Finite ∧
      Set.ncard {x : ℝ | x ∈ Ioo a b ∧ f x = p} =
        Set.ncard {x : ℝ | x ∈ Ioo a c ∧ f x = p} +
          (if f c = p then 1 else 0) +
          Set.ncard {x : ℝ | x ∈ Ioo c b ∧ f x = p} := by
  let L : Set ℝ := {x : ℝ | x ∈ Ioo a c ∧ f x = p}
  let M : Set ℝ := if f c = p then {c} else ∅
  let R : Set ℝ := {x : ℝ | x ∈ Ioo c b ∧ f x = p}
  have hfinL' : L.Finite := hfinL
  have hfinR' : R.Finite := hfinR
  have hMfin : M.Finite := by
    by_cases hfc : f c = p
    · simp [M, hfc]
    · simp [M, hfc]
  have hset : {x : ℝ | x ∈ Ioo a b ∧ f x = p} = L ∪ (M ∪ R) := by
    ext x
    constructor
    · rintro ⟨hxIoo, hxp⟩
      rcases lt_trichotomy x c with hxc | hxeq | hxc
      · exact Or.inl ⟨⟨hxIoo.1, hxc⟩, hxp⟩
      · refine Or.inr (Or.inl ?_)
        have hfc : f c = p := by rw [← hxeq]; exact hxp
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
  have hMcard : M.ncard = (if f c = p then 1 else 0) := by
    by_cases hfc : f c = p <;> simp [M, hfc]
  have hfinTotal : ({x : ℝ | x ∈ Ioo a b ∧ f x = p}).Finite := by
    rw [hset]
    exact hfinL'.union (hMfin.union hfinR')
  refine ⟨hfinTotal, ?_⟩
  rw [hset, Set.ncard_union_eq hdisjLMR hfinL' (hMfin.union hfinR'),
    Set.ncard_union_eq hdisjMR hMfin hfinR', hMcard]
  dsimp [L, R]
  omega

/-! ### 解数的精确公式 -/

/-- `g(0) ≤ Γ(0)` 时，压力严格递增，开区间 `(0,T)` 内解数为
`P(0) < p < P(T)` 的示性函数。 -/
theorem depthOne_solutionCount_of_g0_le (D : DepthOneData) {T : ℝ}
    (Q : DepthOnePressure D T) (h0 : D.g 0 ≤ D.Gamma 0) (p : ℝ) :
    depthOneSolutionCount T Q.P p =
      (if Q.P 0 < p ∧ p < Q.P T then 1 else 0) := by
  have hmono : StrictMonoOn Q.P (Icc (0 : ℝ) T) :=
    strictMonoOn_pressure_of_g0_le Q h0
  have hcont : ContinuousOn Q.P (Icc (0 : ℝ) T) := by
    intro t ht
    exact (Q.P_deriv t ht).continuousAt.continuousWithinAt
  have hb := finite_ncard_roots_strictMonoOn_Ioo (f := Q.P) (a := 0) (b := T) (p := p)
    Q.T_pos hcont hmono
  simpa [depthOneSolutionCount] using hb.2

/-- `g(0) > Γ(0)` 时，压力先严格递减后严格递增，开区间 `(0,T)` 内解数由
两个开值域分支与极小点 `t = depthOneZero D` 的贡献精确相加。 -/
theorem depthOne_solutionCount_of_g0_gt (D : DepthOneData) {T : ℝ}
    (Q : DepthOnePressure D T) (h0 : D.Gamma 0 < D.g 0) (p : ℝ) :
    depthOneSolutionCount T Q.P p =
      (if Q.P (depthOneZero D) < p ∧ p < Q.P 0 then 1 else 0) +
        (if Q.P (depthOneZero D) < p ∧ p < Q.P T then 1 else 0) +
        (if Q.P (depthOneZero D) = p then 1 else 0) := by
  have hzIoo := (D.depthOneZero_spec h0).1
  have hz0 : (0 : ℝ) < depthOneZero D := hzIoo.1
  have hzT : depthOneZero D < T := lt_of_lt_of_le hzIoo.2 Q.short_le_T
  have hanti := strictAntiOn_pressure_left Q h0
  have hmono := strictMonoOn_pressure_right Q h0
  have hcontL : ContinuousOn Q.P (Icc (0 : ℝ) (depthOneZero D)) := by
    intro t ht
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, le_trans ht.2 hzT.le⟩
    exact (Q.P_deriv t htT).continuousAt.continuousWithinAt
  have hcontR : ContinuousOn Q.P (Icc (depthOneZero D) T) := by
    intro t ht
    have htT : t ∈ Icc (0 : ℝ) T := ⟨le_trans hz0.le ht.1, ht.2⟩
    exact (Q.P_deriv t htT).continuousAt.continuousWithinAt
  have hbL := finite_ncard_roots_strictAntiOn_Ioo (f := Q.P) (a := 0)
    (b := depthOneZero D) (p := p) hz0 hcontL hanti
  have hbR := finite_ncard_roots_strictMonoOn_Ioo (f := Q.P) (a := depthOneZero D)
    (b := T) (p := p) hzT hcontR hmono
  have hsplit := ncard_roots_Ioo_split_point Q.P 0 (depthOneZero D) T p hz0 hzT hbL.1 hbR.1
  rw [depthOneSolutionCount, hsplit.2, hbL.2, hbR.2]
  omega

/-- `g(0) > Γ(0)` 且 `P(0) < P(T)`（论文中 `p_f < p_in`）时，0/1/2 解的
完整分类。注意计数约定为开区间 `(0,T)`，所以端点值 `P(0)`、`P(T)` 只通过
另一分支贡献解，而极小值 `P(depthOneZero D)` 本身计一个解。 -/
theorem depthOne_solutionCount_classification_of_g0_gt (D : DepthOneData) {T : ℝ}
    (Q : DepthOnePressure D T) (h0 : D.Gamma 0 < D.g 0)
    (hPT : Q.P 0 < Q.P T) (p : ℝ) :
    depthOneSolutionCount T Q.P p =
      (if p < Q.P (depthOneZero D) then 0
       else if p = Q.P (depthOneZero D) then 1
       else if p < Q.P 0 then 2
       else if p < Q.P T then 1
       else 0) := by
  have hzIoo := (D.depthOneZero_spec h0).1
  have hz0 : (0 : ℝ) < depthOneZero D := hzIoo.1
  have hzT : depthOneZero D < T := lt_of_lt_of_le hzIoo.2 Q.short_le_T
  have hPzP0 : Q.P (depthOneZero D) < Q.P 0 :=
    (strictAntiOn_pressure_left Q h0) ⟨le_rfl, hz0.le⟩ ⟨hz0.le, le_rfl⟩ hz0
  have hPzPT : Q.P (depthOneZero D) < Q.P T :=
    (strictMonoOn_pressure_right Q h0) ⟨le_rfl, hzT.le⟩ ⟨hzT.le, le_rfl⟩ hzT
  rw [depthOne_solutionCount_of_g0_gt D Q h0 p]
  by_cases h1 : p < Q.P (depthOneZero D)
  · have hlt : ¬ Q.P (depthOneZero D) < p := not_lt.mpr h1.le
    have hne : Q.P (depthOneZero D) ≠ p := ne_of_gt h1
    simp [h1, hlt, hne]
  · have hle : Q.P (depthOneZero D) ≤ p := le_of_not_gt h1
    by_cases h2 : p = Q.P (depthOneZero D)
    · rw [h2]
      simp
    · have hPzltp : Q.P (depthOneZero D) < p := lt_of_le_of_ne hle (Ne.symm h2)
      have hthird : ¬ (Q.P (depthOneZero D) = p) := Ne.symm h2
      have hRHS1 : ¬ p < Q.P (depthOneZero D) := not_lt.mpr hle
      have hneq : ¬ p = Q.P (depthOneZero D) := h2
      by_cases h3 : p < Q.P 0
      · have hA : Q.P (depthOneZero D) < p ∧ p < Q.P 0 := ⟨hPzltp, h3⟩
        have hB : Q.P (depthOneZero D) < p ∧ p < Q.P T :=
          ⟨hPzltp, lt_trans h3 hPT⟩
        simp [hA, hB, hthird, hRHS1, hneq]
      · have hAnot : ¬ (Q.P (depthOneZero D) < p ∧ p < Q.P 0) := fun h => h3 h.2
        by_cases h4 : p < Q.P T
        · have hB : Q.P (depthOneZero D) < p ∧ p < Q.P T := ⟨hPzltp, h4⟩
          simp [hB, hthird, hRHS1, hneq, h3]
        · have hBnot : ¬ (Q.P (depthOneZero D) < p ∧ p < Q.P T) := fun h => h4 h.2
          simp [hthird, hRHS1, hneq, h3, h4]

/-- 对任意背压 `p`，开区间 `(0,T)` 内至多有两个解。 -/
theorem depthOne_solutionCount_le_two (D : DepthOneData) {T : ℝ}
    (Q : DepthOnePressure D T) (p : ℝ) :
    depthOneSolutionCount T Q.P p ≤ 2 := by
  by_cases h0 : D.g 0 ≤ D.Gamma 0
  · rw [depthOne_solutionCount_of_g0_le D Q h0 p]
    split_ifs <;> omega
  · have hgt : D.Gamma 0 < D.g 0 := lt_of_not_ge h0
    rw [depthOne_solutionCount_of_g0_gt D Q hgt p]
    by_cases hp : p = Q.P (depthOneZero D)
    · rw [hp]
      simp
    · have hthird : (if Q.P (depthOneZero D) = p then (1 : ℕ) else 0) = 0 := by
        rw [ite_eq_right]
        exact Ne.symm hp
      rw [hthird, add_zero]
      split_ifs <;> omega

/-- `g(0) > Γ(0)` 时，确实存在背压 `p` 使压力曲线在 `(0,T)` 内恰有两个解。 -/
theorem depthOne_exists_two_solutions (D : DepthOneData) {T : ℝ}
    (Q : DepthOnePressure D T) (h0 : D.Gamma 0 < D.g 0) :
    ∃ p : ℝ, depthOneSolutionCount T Q.P p = 2 := by
  have hzIoo := (D.depthOneZero_spec h0).1
  have hz0 : (0 : ℝ) < depthOneZero D := hzIoo.1
  have hzT : depthOneZero D < T := lt_of_lt_of_le hzIoo.2 Q.short_le_T
  have hPzP0 : Q.P (depthOneZero D) < Q.P 0 :=
    (strictAntiOn_pressure_left Q h0) ⟨le_rfl, hz0.le⟩ ⟨hz0.le, le_rfl⟩ hz0
  have hPzPT : Q.P (depthOneZero D) < Q.P T :=
    (strictMonoOn_pressure_right Q h0) ⟨le_rfl, hzT.le⟩ ⟨hzT.le, le_rfl⟩ hzT
  let m : ℝ := min (Q.P 0) (Q.P T)
  have hPzm : Q.P (depthOneZero D) < m := lt_min hPzP0 hPzPT
  let p : ℝ := (Q.P (depthOneZero D) + m) / 2
  have hpgt : Q.P (depthOneZero D) < p := by dsimp [p]; linarith
  have hpltm : p < m := by dsimp [p]; linarith
  have hcond1 : Q.P (depthOneZero D) < p ∧ p < Q.P 0 :=
    ⟨hpgt, lt_of_lt_of_le hpltm (min_le_left _ _)⟩
  have hcond2 : Q.P (depthOneZero D) < p ∧ p < Q.P T :=
    ⟨hpgt, lt_of_lt_of_le hpltm (min_le_right _ _)⟩
  have hthird : ¬ (Q.P (depthOneZero D) = p) := by linarith
  refine ⟨p, ?_⟩
  rw [depthOne_solutionCount_of_g0_gt D Q h0 p,
    ite_eq_left hcond1, ite_eq_left hcond2, ite_eq_right hthird]

/-! ### 论文中的例子 `g(t) = 16 e^{-40t}` -/

lemma exp16_continuous : Continuous (fun t : ℝ => 16 * Real.exp (-40 * t)) := by
  fun_prop

lemma exp16_nonneg (t : ℝ) : 0 ≤ 16 * Real.exp (-40 * t) := by positivity

lemma exp16_antitone : Antitone (fun t : ℝ => 16 * Real.exp (-40 * t)) := by
  intro a b hab
  have h : Real.exp (-40 * b) ≤ Real.exp (-40 * a) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- `16 e^{-40t}` 满足论文中由 `q_j ≥ 0`、`∑ q_j ≤ 2/5` 得到的放热率上界
`g(t) ≤ (2/5)/(e t)`（`t > 0`），等号在 `t = 1/40` 取得。 -/
lemma exp16_bound (t : ℝ) (ht : 0 < t) :
    16 * Real.exp (-40 * t) ≤ (2 / 5 : ℝ) / (Real.exp 1 * t) := by
  have hmul : 16 * t * Real.exp (-40 * t) ≤ (2 / 5 : ℝ) * Real.exp (-1) := by
    have hbase := Real.mul_exp_neg_le_exp_neg_one (40 * t)
    have hbase' : (40 * t) * Real.exp (-40 * t) ≤ Real.exp (-1) := by
      simpa only [neg_mul] using hbase
    have hbase2 : (2 / 5 : ℝ) * ((40 * t) * Real.exp (-40 * t)) ≤
        (2 / 5) * Real.exp (-1) :=
      mul_le_mul_of_nonneg_left hbase' (by norm_num)
    have heq : (2 / 5 : ℝ) * ((40 * t) * Real.exp (-40 * t)) =
        16 * t * Real.exp (-40 * t) := by ring
    rwa [heq] at hbase2
  have h2 : Real.exp 1 * (16 * t * Real.exp (-40 * t)) ≤ (2 / 5 : ℝ) := by
    calc Real.exp 1 * (16 * t * Real.exp (-40 * t))
        ≤ Real.exp 1 * ((2 / 5) * Real.exp (-1)) :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos 1).le
      _ = (2 / 5 : ℝ) := by
          rw [Real.exp_neg]
          field_simp
  rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) ht)]
  have h3 : 16 * Real.exp (-40 * t) * (Real.exp 1 * t) =
      Real.exp 1 * (16 * t * Real.exp (-40 * t)) := by ring
  rw [h3]
  exact h2

/-- 对 `g(t) = 16 e^{-40t}`，由短时界 `Γ(0) < 153/10 < 16 = g(0)` 自动得到
`g(0) > Γ(0)`。 -/
lemma DepthOneData.g0_gt_of_exp16 (D : DepthOneData)
    (hg : D.g = fun t : ℝ => 16 * Real.exp (-40 * t)) : D.Gamma 0 < D.g 0 := by
  have hG := D.Gamma_short_lt 0 ⟨le_rfl, by norm_num⟩
  have hg0 : D.g 0 = 16 := by
    rw [hg]
    simp
  rw [hg0]
  linarith

/-- 论文第 158 行 `M(1) = 2` 的抽象形式：只要 ODE 层给出满足上述接口的
`D` 与压力曲线 `Q`，且 `g(t) = 16 e^{-40t}`，就存在背压使解数恰为 2。 -/
theorem depthOne_example_two_solutions {D : DepthOneData} {T : ℝ}
    (Q : DepthOnePressure D T)
    (hg : D.g = fun t : ℝ => 16 * Real.exp (-40 * t)) :
    ∃ p : ℝ, depthOneSolutionCount T Q.P p = 2 :=
  depthOne_exists_two_solutions D Q (D.g0_gt_of_exp16 hg)

end TransonicReaction
