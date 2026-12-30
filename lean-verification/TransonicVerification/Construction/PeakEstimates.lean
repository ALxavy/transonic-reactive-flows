import TransonicVerification.Kinetics

/-!
# 并联两步反应链的放热峰估计

本模块形式化论文第 3 章（并联 *n* 条两步链）中不依赖 ODE 解与 Γ 层的
放热率估计，为命题 3.1 准备可复用引理。

定义与主要结论：

* `gChain n t = ∑ i < n, (δ + 80 t / t_i) e^{-t/t_i}`：总放热率；
* `peakDeriv`：单个第二步放热峰 `peak t₀ t = 80 (t/t₀) e^{-t/t₀}` 的导数；
* `gChain_hasDerivAt`：`gChain` 的逐项求导；
* `early_sum_lt`、`late_peak_sum_le`、`late_deriv_abs_sum_le`、
  `firstStepDerivMag_mul_le`：早峰、晚峰以及第一步放热项的和估计；
* `gChain_deriv_first_interval`、`gChain_deriv_second_interval`：表 3.3 的两行导数界；
* `gChain_left_endpoint_lt`、`gChain_gt_at_three_tenths`、
  `gChain_gt_at_five_halves`、`gChain_right_endpoint_lt`：端点放热率界；
* `gChain_lt_ten_before_first`、`gChain_gt_between`、
  `gChain_lt_ten_between_next`、`gChain_lt_seven_point_five_after_last`：
  首峰前、峰间区间与尾段的放热率界；
* `twoStepTime_last_lt`、`four_mul_twoStepTime_last_lt`：`t_n<0.005` 与 `4t_n<0.02`。

本文件只包含不依赖 ODE 解析层的初等估计；所有声明均无 `sorry`。
命题 3.1 的剩余部分（Γ 层估计、`g-Γ` 零点的存在唯一性、压力极值计数）
不在本文件范围内。
-/

noncomputable section

open Real

namespace TransonicReaction

/-! ## 定义 -/

/-- 第 `i` 条链的第一步放热率 `δ e^{-t/t_i}`。 -/
def firstStep (n i : ℕ) (t : ℝ) : ℝ :=
  delta n * Real.exp (-t / twoStepTime n i)

/-- 第 `i` 条链的总放热率 `g_i(t)=(δ+80t/t_i)e^{-t/t_i}`。 -/
def chainTerm (n i : ℕ) (t : ℝ) : ℝ :=
  (delta n + 80 * (t / twoStepTime n i)) * Real.exp (-t / twoStepTime n i)

/-- 并联 `n` 条链的总放热率 `g(t)=∑_{i<n} g_i(t)`。 -/
def gChain (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, chainTerm n i t

/-- 单个第二步峰 `peak t₀ t = 80 (t/t₀) e^{-t/t₀}` 的导数。 -/
def peakDeriv (t0 t : ℝ) : ℝ :=
  80 / t0 * (1 - t / t0) * Real.exp (-t / t0)

/-- 总放热率中第 `i` 项的导数。 -/
def gTermDeriv (n i : ℕ) (t : ℝ) : ℝ :=
  (80 / twoStepTime n i * (1 - t / twoStepTime n i) - delta n / twoStepTime n i) *
    Real.exp (-t / twoStepTime n i)

/-! ## 基本恒等式与逐项导数 -/

lemma gChain_eq_sum (n : ℕ) (t : ℝ) :
    gChain n t =
      (∑ i ∈ Finset.range n, firstStep n i t) +
        ∑ i ∈ Finset.range n, peak (twoStepTime n i) t := by
  unfold gChain chainTerm firstStep peak
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma chainTerm_eq (n i : ℕ) (t : ℝ) :
    chainTerm n i t = firstStep n i t + peak (twoStepTime n i) t := by
  unfold chainTerm firstStep peak
  ring

/-- `chainTerm` 与 `Kinetics.lean` 中 `heatRate_chain` 的右端写法一致。 -/
lemma chainTerm_eq_heatRate (n i : ℕ) (t : ℝ) :
    chainTerm n i t =
      (delta n + 80 * t / twoStepTime n i) * Real.exp (-t / twoStepTime n i) := by
  unfold chainTerm
  ring

lemma firstStep_nonneg (n i : ℕ) (t : ℝ) : 0 ≤ firstStep n i t := by
  unfold firstStep
  have hδ : 0 ≤ delta n := by
    unfold delta
    positivity
  positivity

lemma peak_nonneg (t0 t : ℝ) (ht0 : 0 < t0) (ht : 0 ≤ t) : 0 ≤ peak t0 t := by
  unfold peak
  have h1 : 0 ≤ t / t0 := div_nonneg ht ht0.le
  positivity

lemma peak_pos (t0 t : ℝ) (ht0 : 0 < t0) (ht : 0 < t) : 0 < peak t0 t := by
  unfold peak
  have h1 : 0 < t / t0 := div_pos ht ht0
  positivity

/-- `peak t₀ t = 80 (t/t₀) e^{-t/t₀}` 的导数公式。 -/
lemma peak_hasDerivAt (t0 t : ℝ) (ht0 : t0 ≠ 0) :
    HasDerivAt (fun s : ℝ => peak t0 s) (peakDeriv t0 t) t := by
  unfold peak peakDeriv
  have hlin : HasDerivAt (fun s : ℝ => 80 * (s / t0)) (80 * (1 / t0)) t := by
    have h := ((hasDerivAt_id t).div_const t0).const_mul (80 : ℝ)
    simpa using h
  have hneg : HasDerivAt (fun s : ℝ => -s / t0) (-1 / t0) t := by
    have h := ((hasDerivAt_id t).neg).div_const t0
    simpa using h
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s / t0))
      (Real.exp (-t / t0) * (-1 / t0)) t := by
    have h := (Real.hasDerivAt_exp (-t / t0)).comp t hneg
    simpa [Function.comp_def] using h
  have hprod := hlin.mul hexp
  have hprod' : HasDerivAt
      (fun s : ℝ => 80 * (s / t0) * Real.exp (-s / t0))
      ((80 * (1 / t0)) * Real.exp (-t / t0) +
        (80 * (t / t0)) * (Real.exp (-t / t0) * (-1 / t0))) t := by
    have hfun : (fun s : ℝ => 80 * (s / t0)) * (fun s : ℝ => Real.exp (-s / t0)) =
        (fun s : ℝ => 80 * (s / t0) * Real.exp (-s / t0)) := by
      funext s
      rfl
    rw [hfun] at hprod
    simpa using hprod
  refine hprod'.congr_deriv ?_
  field_simp [ht0]
  ring

lemma firstStep_hasDerivAt (n i : ℕ) (t : ℝ) (hti : twoStepTime n i ≠ 0) :
    HasDerivAt (fun s : ℝ => firstStep n i s)
      (-(delta n / twoStepTime n i) * Real.exp (-t / twoStepTime n i)) t := by
  unfold firstStep
  have hneg : HasDerivAt (fun s : ℝ => -s / twoStepTime n i)
      (-1 / twoStepTime n i) t := by
    have h := ((hasDerivAt_id t).neg).div_const (twoStepTime n i)
    simpa using h
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s / twoStepTime n i))
      (Real.exp (-t / twoStepTime n i) * (-1 / twoStepTime n i)) t := by
    have h := (Real.hasDerivAt_exp (-t / twoStepTime n i)).comp t hneg
    simpa [Function.comp_def] using h
  have h := hexp.const_mul (delta n)
  refine h.congr_deriv ?_
  field_simp [hti]

/-- `gChain` 的导数等于各链导数之和。 -/
lemma gChain_hasDerivAt (n : ℕ) (hn : 0 < n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gChain n s)
      (∑ i ∈ Finset.range n, gTermDeriv n i t) t := by
  unfold gChain
  have hterm : ∀ i ∈ Finset.range n,
      HasDerivAt (fun s : ℝ => chainTerm n i s) (gTermDeriv n i t) t := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hti : twoStepTime n i ≠ 0 := (twoStepTime_pos hn hi').ne'
    unfold chainTerm gTermDeriv
    have hlin : HasDerivAt
        (fun s : ℝ => delta n + 80 * (s / twoStepTime n i))
        (80 * (1 / twoStepTime n i)) t := by
      have h0 : HasDerivAt (fun s : ℝ => 80 * (s / twoStepTime n i))
          (80 * (1 / twoStepTime n i)) t := by
        have h := ((hasDerivAt_id t).div_const (twoStepTime n i)).const_mul (80 : ℝ)
        simpa using h
      have h1 := (hasDerivAt_const t (delta n)).add h0
      convert h1 using 1
      ring
    have hneg : HasDerivAt (fun s : ℝ => -s / twoStepTime n i)
        (-1 / twoStepTime n i) t := by
      have h := ((hasDerivAt_id t).neg).div_const (twoStepTime n i)
      simpa using h
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s / twoStepTime n i))
        (Real.exp (-t / twoStepTime n i) * (-1 / twoStepTime n i)) t := by
      have h := (Real.hasDerivAt_exp (-t / twoStepTime n i)).comp t hneg
      simpa [Function.comp_def] using h
    have hprod := hlin.mul hexp
    have hprod' : HasDerivAt
        (fun s : ℝ => (delta n + 80 * (s / twoStepTime n i)) *
          Real.exp (-s / twoStepTime n i))
        ((80 * (1 / twoStepTime n i)) * Real.exp (-t / twoStepTime n i) +
          (delta n + 80 * (t / twoStepTime n i)) *
            (Real.exp (-t / twoStepTime n i) * (-1 / twoStepTime n i))) t := by
      have hfun : (fun s : ℝ => delta n + 80 * (s / twoStepTime n i)) *
          (fun s : ℝ => Real.exp (-s / twoStepTime n i)) =
          (fun s : ℝ => (delta n + 80 * (s / twoStepTime n i)) *
            Real.exp (-s / twoStepTime n i)) := by
        funext s
        rfl
      rw [hfun] at hprod
      simpa using hprod
    refine hprod'.congr_deriv ?_
    field_simp [hti]
    ring
  simpa using HasDerivAt.fun_sum hterm

lemma gChain_deriv_eq (n : ℕ) (hn : 0 < n) (t : ℝ) :
    deriv (fun s : ℝ => gChain n s) t = ∑ i ∈ Finset.range n, gTermDeriv n i t :=
  (gChain_hasDerivAt n hn t).deriv

/-! ## 指数常数与几何级数 -/

lemma exp_one_gt_two_point_seven : (2.7 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

lemma exp_one_lt_two_point_seven_two : Real.exp 1 < 2.72 := by
  linarith [Real.exp_one_lt_d9]

lemma exp_neg_35_lt : Real.exp (-35) < 1 / (2 * (10 : ℝ) ^ 12) := by
  have hpow : (2.7 : ℝ) ^ 35 < (Real.exp 1) ^ 35 :=
    pow_lt_pow_left₀ exp_one_gt_two_point_seven (by positivity) (by norm_num)
  have hEq : (Real.exp 1) ^ 35 = Real.exp 35 := by
    rw [← Real.exp_natCast_mul 35 1]
    norm_num
  have hnum : (2 * (10 : ℝ) ^ 12) < (2.7 : ℝ) ^ 35 := by norm_num
  have h35 : (2 * (10 : ℝ) ^ 12) < Real.exp 35 := by linarith
  rw [Real.exp_neg]
  simpa [one_div] using one_div_lt_one_div_of_lt (by norm_num) h35

lemma exp_fifteen_gt : (2044000 : ℝ) < Real.exp 15 := by
  have hpow : (2.7 : ℝ) ^ 15 < (Real.exp 1) ^ 15 :=
    pow_lt_pow_left₀ exp_one_gt_two_point_seven (by positivity) (by norm_num)
  have hEq : (Real.exp 1) ^ 15 = Real.exp 15 := by
    rw [← Real.exp_natCast_mul 15 1]
    norm_num
  have hnum : (2044000 : ℝ) < (2.7 : ℝ) ^ 15 := by norm_num
  linarith

lemma exp_four_gt : (54 : ℝ) < Real.exp 4 := by
  have hpow : (2.7182818283 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by positivity) (by norm_num)
  have hEq : (Real.exp 1) ^ 4 = Real.exp 4 := by
    rw [← Real.exp_natCast_mul 4 1]
    norm_num
  have hnum : (54 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
  linarith

lemma exp_four_lt : Real.exp 4 < 55 := by
  have hpow : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (by positivity) (by norm_num)
  have hEq : (Real.exp 1) ^ 4 = Real.exp 4 := by
    rw [← Real.exp_natCast_mul 4 1]
    norm_num
  have hnum : (2.7182818286 : ℝ) ^ 4 < 55 := by norm_num
  linarith

lemma exp_ten_gt : (1000 : ℝ) < Real.exp 10 := by
  have hpow : (2.7 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
    pow_lt_pow_left₀ exp_one_gt_two_point_seven (by positivity) (by norm_num)
  have hEq : (Real.exp 1) ^ 10 = Real.exp 10 := by
    rw [← Real.exp_natCast_mul 10 1]
    norm_num
  have hnum : (1000 : ℝ) < (2.7 : ℝ) ^ 10 := by norm_num
  linarith

lemma exp_two_lt : Real.exp 2 < 7.4 := by
  have hpow : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ exp_one_lt_two_point_seven_two (by positivity) (by norm_num)
  have hEq : (Real.exp 1) ^ 2 = Real.exp 2 := by
    rw [← Real.exp_natCast_mul 2 1]
    norm_num
  have hnum : (2.72 : ℝ) ^ 2 < 7.4 := by norm_num
  linarith

lemma exp_half_lt : Real.exp (1 / 2) < 1.66 := by
  have h := Real.exp_bound' (x := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_five_halves_lt : Real.exp (5 / 2) < 13 := by
  have hadd : Real.exp (5 / 2) = Real.exp 2 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  rw [hadd]
  nlinarith [exp_two_lt, exp_half_lt, Real.exp_pos (2 : ℝ), Real.exp_pos ((1 : ℝ) / 2)]

lemma exp_neg_five_halves_gt : (1 / 13 : ℝ) < Real.exp (-(5 / 2)) := by
  rw [Real.exp_neg]
  simpa [one_div] using
    one_div_lt_one_div_of_lt (Real.exp_pos (5 / 2)) exp_five_halves_lt

lemma exp_three_tenths_le : Real.exp (3 / 10) ≤ 1.351 := by
  have h := Real.exp_bound' (x := (3 : ℝ) / 10) (by norm_num) (by norm_num)
    (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma exp_neg_three_tenths_gt : (0.74 : ℝ) < Real.exp (-(3 / 10)) := by
  have hp : 0 < Real.exp (3 / 10) := Real.exp_pos _
  rw [Real.exp_neg]
  have hlt : (0.74 : ℝ) < 1 / Real.exp (3 / 10) := by
    rw [lt_div_iff₀ hp]
    nlinarith [exp_three_tenths_le, hp]
  simpa [one_div] using hlt

lemma exp_neg_four_gt : (1 / 55 : ℝ) < Real.exp (-4) := by
  rw [Real.exp_neg]
  simpa [one_div] using
    one_div_lt_one_div_of_lt (Real.exp_pos (4 : ℝ)) exp_four_lt

lemma exp_neg_four_lt : Real.exp (-4) < 1 / 54 := by
  rw [Real.exp_neg]
  simpa [one_div] using
    one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 54) exp_four_gt

lemma geom_sum_range_le_one_div (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hg := geom_sum_mul_neg r m
  have hrpow : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hle : (∑ k ∈ Finset.range m, r ^ k) * (1 - r) ≤ 1 := by
    nlinarith [hg, hrpow]
  rw [le_div_iff₀ h1r]
  exact hle

lemma geom_succ_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ (k + 1) ≤ r / (1 - r) := by
  have h1 : ∑ k ∈ Finset.range m, r ^ (k + 1) = r * ∑ k ∈ Finset.range m, r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ']
  rw [h1]
  have hbase := geom_sum_range_le_one_div r hr0 hr1 m
  calc r * ∑ k ∈ Finset.range m, r ^ k ≤ r * (1 / (1 - r)) := by gcongr
    _ = r / (1 - r) := by ring

lemma le_pow500_pred (k : ℕ) : k ≤ 500 ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have h1 : 500 * (k + 1) ≤ 500 * 500 ^ k :=
        Nat.mul_le_mul_left 500 ih
      have h2 : k + 2 ≤ 500 * (k + 1) := by omega
      calc k + 2 ≤ 500 * (k + 1) := h2
        _ ≤ 500 * 500 ^ k := h1
        _ = 500 ^ (k + 1) := by rw [pow_succ']

/-! ## 时间尺度比、求和拆分与峰分离 -/

lemma twoStepTime_ratio_le {n i j : ℕ} (hn : 0 < n) (hij : j ≤ i) :
    twoStepTime n i / twoStepTime n j = (500 : ℝ) ^ (i - j) := by
  have hD : timeDenom n ≠ 0 := (timeDenom_pos hn).ne'
  have hδ : 0 < delta n := delta_pos hn
  have h80 : 80 + delta n ≠ 0 := by positivity
  have h500 : (500 : ℝ) ≠ 0 := by norm_num
  have h2 : (2 / 5 : ℝ) ≠ 0 := by norm_num
  calc
    twoStepTime n i / twoStepTime n j = (500 : ℝ) ^ i / (500 : ℝ) ^ j := by
      unfold twoStepTime
      field_simp [hD, h80, h2]
    _ = (500 : ℝ) ^ (i - j) := by
      rw [pow_sub₀ _ h500 hij]
      ring

lemma twoStepTime_ratio_ge {n i j : ℕ} (hn : 0 < n) (hi : i < n) (hj : j < n)
    (hij : i ≤ j) :
    twoStepTime n i / twoStepTime n j = (1 / (500 : ℝ)) ^ (j - i) := by
  have h := twoStepTime_ratio_le hn hij
  have hti : twoStepTime n i ≠ 0 := (twoStepTime_pos hn hi).ne'
  have htj : twoStepTime n j ≠ 0 := (twoStepTime_pos hn hj).ne'
  calc
    twoStepTime n i / twoStepTime n j = (twoStepTime n j / twoStepTime n i)⁻¹ := by
      field_simp [hti, htj]
    _ = ((500 : ℝ) ^ (j - i))⁻¹ := by rw [h]
    _ = (1 / (500 : ℝ)) ^ (j - i) := by rw [one_div, inv_pow]

lemma sum_range_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n i : ℕ} (hi : i < n) :
    ∑ j ∈ Finset.range n, f j =
      (∑ j ∈ Finset.range i, f j + f i) +
        ∑ k ∈ Finset.range (n - i - 1), f (i + 1 + k) := by
  have hn : n = (i + 1) + (n - i - 1) := by omega
  calc
    ∑ j ∈ Finset.range n, f j
        = ∑ j ∈ Finset.range ((i + 1) + (n - i - 1)), f j := by
        conv_lhs => rw [hn]
    _ = (∑ j ∈ Finset.range (i + 1), f j) +
          ∑ k ∈ Finset.range (n - i - 1), f (i + 1 + k) := by
        rw [Finset.sum_range_add]
    _ = (∑ j ∈ Finset.range i, f j + f i) +
          ∑ k ∈ Finset.range (n - i - 1), f (i + 1 + k) := by
        rw [Finset.sum_range_succ]

/-- 第 `i` 条链之前（更早）的峰之和。 -/
def earlyPeakSum (n i : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range i, peak (twoStepTime n j) t

/-- 更早各峰对 `t_i g'` 的绝对贡献之和。 -/
def earlyDerivAbsSum (n i : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range i, twoStepTime n i * |peakDeriv (twoStepTime n j) t|

/-- 第 `i` 条链之后（更晚）的峰之和。 -/
def latePeakSum (n i : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n - i - 1), peak (twoStepTime n (i + 1 + k)) t

/-- 更晚各峰对 `t_i g'` 的绝对贡献之和。 -/
def lateDerivAbsSum (n i : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n - i - 1),
    twoStepTime n i * |peakDeriv (twoStepTime n (i + 1 + k)) t|

/-- 全部第二步峰导数之和。 -/
def peakDerivSum (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, peakDeriv (twoStepTime n j) t

/-- 全部第一步放热率导数的绝对值之和。 -/
def firstStepDerivMag (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, delta n / twoStepTime n j * Real.exp (-t / twoStepTime n j)

/-- 早峰估计所用的包络函数。 -/
def earlyEnvelope (x : ℝ) : ℝ :=
  80 * (x + 10 * x * (1 + x)) * Real.exp (-x)

lemma div_twoStepTime_eq_mul {n i j : ℕ} (hn : 0 < n) (hi : i < n) (hij : j ≤ i)
    (t : ℝ) :
    t / twoStepTime n j = (t / twoStepTime n i) * (500 : ℝ) ^ (i - j) := by
  have hti : twoStepTime n i ≠ 0 := (twoStepTime_pos hn hi).ne'
  have htj : twoStepTime n j ≠ 0 :=
    (twoStepTime_pos hn (lt_of_le_of_lt hij hi)).ne'
  calc
    t / twoStepTime n j =
        (t / twoStepTime n i) * (twoStepTime n i / twoStepTime n j) := by
      field_simp [hti, htj]
    _ = (t / twoStepTime n i) * (500 : ℝ) ^ (i - j) := by
      rw [twoStepTime_ratio_le hn hij]

lemma div_twoStepTime_eq_mul_ge {n i j : ℕ} (hn : 0 < n) (hi : i < n) (hj : j < n)
    (hij : i ≤ j) (t : ℝ) :
    t / twoStepTime n j = (t / twoStepTime n i) * (1 / (500 : ℝ)) ^ (j - i) := by
  have hti : twoStepTime n i ≠ 0 := (twoStepTime_pos hn hi).ne'
  have htj : twoStepTime n j ≠ 0 := (twoStepTime_pos hn hj).ne'
  calc
    t / twoStepTime n j =
        (t / twoStepTime n i) * (twoStepTime n i / twoStepTime n j) := by
      field_simp [hti, htj]
    _ = (t / twoStepTime n i) * (1 / (500 : ℝ)) ^ (j - i) := by
      rw [twoStepTime_ratio_ge hn hi hj hij]

lemma early_peak_bound {n i j : ℕ} (hn : 0 < n) (hji : j < i) (hi : i < n)
    {t : ℝ} (ht : 0 ≤ t) (hy : (1 : ℝ) / 10 ≤ t / twoStepTime n i) :
    peak (twoStepTime n j) t + twoStepTime n i * |peakDeriv (twoStepTime n j) t|
      ≤ earlyEnvelope (t / twoStepTime n j) := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have htj : 0 < twoStepTime n j := twoStepTime_pos hn (lt_trans hji hi)
  set y := t / twoStepTime n i with hydef
  set x := t / twoStepTime n j with hxdef
  have hratio : twoStepTime n i / twoStepTime n j = (500 : ℝ) ^ (i - j) :=
    twoStepTime_ratio_le hn (le_of_lt hji)
  have hx_eq : x = y * (500 : ℝ) ^ (i - j) := by
    rw [hxdef, hydef]
    exact div_twoStepTime_eq_mul hn hi (le_of_lt hji) t
  have hx0 : 0 ≤ x := by
    rw [hxdef]
    exact div_nonneg ht htj.le
  have hxrw : t / twoStepTime n j = x := hxdef.symm
  have hxneg : -t / twoStepTime n j = -x := by
    rw [show -t / twoStepTime n j = -(t / twoStepTime n j) by ring, hxrw]
  have hratio_le : (500 : ℝ) ^ (i - j) ≤ 10 * x := by
    rw [hx_eq]
    have hR0 : 0 ≤ (500 : ℝ) ^ (i - j) := by positivity
    have h10 : (0 : ℝ) ≤ 10 * y - 1 := by linarith [hy]
    nlinarith [mul_nonneg hR0 h10]
  have habs : |1 - x| ≤ 1 + x := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpeak : peak (twoStepTime n j) t = 80 * x * Real.exp (-x) := by
    unfold peak
    rw [hxrw, hxneg]
  have hderiv : twoStepTime n i * |peakDeriv (twoStepTime n j) t| =
      80 * (twoStepTime n i / twoStepTime n j) * |1 - x| * Real.exp (-x) := by
    unfold peakDeriv
    rw [hxrw, hxneg]
    have h80p : 0 < 80 / twoStepTime n j := by positivity
    have hexpp : 0 < Real.exp (-x) := Real.exp_pos _
    rw [show 80 / twoStepTime n j * (1 - x) * Real.exp (-x)
        = (80 / twoStepTime n j) * ((1 - x) * Real.exp (-x)) by ring]
    rw [abs_mul, abs_mul, abs_of_pos h80p, abs_of_pos hexpp]
    field_simp [htj.ne']
  have hterm : 80 * (twoStepTime n i / twoStepTime n j) * |1 - x| * Real.exp (-x)
      ≤ 80 * (10 * x) * (1 + x) * Real.exp (-x) := by
    gcongr
    · rwa [hratio]
  calc
    peak (twoStepTime n j) t + twoStepTime n i * |peakDeriv (twoStepTime n j) t|
        = 80 * x * Real.exp (-x) +
            80 * (twoStepTime n i / twoStepTime n j) * |1 - x| * Real.exp (-x) := by
          rw [hpeak, hderiv]
    _ ≤ 80 * x * Real.exp (-x) + 80 * (10 * x) * (1 + x) * Real.exp (-x) := by
          gcongr
    _ = earlyEnvelope x := by unfold earlyEnvelope; ring

lemma seven_tenths_abs_le_lt (x : ℝ) (hx : 50 ≤ x) :
    earlyEnvelope x < Real.exp (-(7 / 10) * x) := by
  have hquadpos : 0 < 1 + (3 / 10) * (x - 50) + ((3 / 10) * (x - 50)) ^ 2 / 2 := by
    have hsq : 0 ≤ ((3 / 10) * (x - 50)) ^ 2 := sq_nonneg _
    nlinarith [hx, hsq]
  have harg : 0 ≤ (3 / 10) * (x - 50) := by nlinarith [hx]
  have hquad : 1 + (3 / 10) * (x - 50) + ((3 / 10) * (x - 50)) ^ 2 / 2 ≤
      Real.exp ((3 / 10) * (x - 50)) :=
    Real.quadratic_le_exp_of_nonneg harg
  have hq : 80 * (x + 10 * x * (1 + x)) ≤
      2044000 * (1 + (3 / 10) * (x - 50) + ((3 / 10) * (x - 50)) ^ 2 / 2) := by
    nlinarith [hx]
  have hxeq : (3 / 10) * x = 15 + (3 / 10) * (x - 50) := by ring
  have h1 : 80 * (x + 10 * x * (1 + x)) < Real.exp ((3 / 10) * x) := by
    rw [hxeq, Real.exp_add]
    calc 80 * (x + 10 * x * (1 + x))
        ≤ 2044000 * (1 + (3 / 10) * (x - 50) + ((3 / 10) * (x - 50)) ^ 2 / 2) := hq
      _ < Real.exp 15 * (1 + (3 / 10) * (x - 50) + ((3 / 10) * (x - 50)) ^ 2 / 2) :=
          mul_lt_mul_of_pos_right exp_fifteen_gt hquadpos
      _ ≤ Real.exp 15 * Real.exp ((3 / 10) * (x - 50)) := by gcongr
  have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-x))
  unfold earlyEnvelope
  calc 80 * (x + 10 * x * (1 + x)) * Real.exp (-x)
      < Real.exp ((3 / 10) * x) * Real.exp (-x) := hmul
    _ = Real.exp (-(7 / 10) * x) := by
        rw [← Real.exp_add]
        congr 1
        ring

lemma early_term_lt_exp {n i j : ℕ} (hn : 0 < n) (hji : j < i) (hi : i < n)
    {t : ℝ} (ht : 0 ≤ t) (hy : (1 : ℝ) / 10 ≤ t / twoStepTime n i) :
    peak (twoStepTime n j) t + twoStepTime n i * |peakDeriv (twoStepTime n j) t|
      < Real.exp (-(7 / 10) * (t / twoStepTime n j)) := by
  have hbound := early_peak_bound hn hji hi ht hy
  have hy0 : 0 ≤ t / twoStepTime n i :=
    div_nonneg ht (twoStepTime_pos hn hi).le
  have hk : 1 ≤ i - j := by omega
  have hR : (500 : ℝ) ≤ (500 : ℝ) ^ (i - j) := by
    calc (500 : ℝ) = (500 : ℝ) ^ 1 := by norm_num
      _ ≤ (500 : ℝ) ^ (i - j) := pow_le_pow_right₀ (by norm_num) hk
  have hxeq := div_twoStepTime_eq_mul hn hi (le_of_lt hji) t
  have hx50 : (50 : ℝ) ≤ t / twoStepTime n j := by
    calc (50 : ℝ) = (1 / 10) * (500 : ℝ) := by norm_num
      _ ≤ (t / twoStepTime n i) * (500 : ℝ) := by gcongr
      _ ≤ (t / twoStepTime n i) * (500 : ℝ) ^ (i - j) := by gcongr
      _ = t / twoStepTime n j := hxeq.symm
  have hstrict := seven_tenths_abs_le_lt (t / twoStepTime n j) hx50
  exact lt_of_le_of_lt hbound hstrict

lemma early_sum_lt {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ} (ht : 0 ≤ t)
    (hy : (1 : ℝ) / 10 ≤ t / twoStepTime n i) :
    ∑ j ∈ Finset.range i,
      (peak (twoStepTime n j) t + twoStepTime n i * |peakDeriv (twoStepTime n j) t|)
      < 1 / (10 : ℝ) ^ 12 := by
  set r := Real.exp (-35) with hrdef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hrhalf : r ≤ 1 / 2 := by
    have hle : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
    exact hle.trans Real.exp_neg_one_lt_half.le
  have hr1 : r < 1 := by linarith
  have hterm : ∀ j ∈ Finset.range i,
      peak (twoStepTime n j) t + twoStepTime n i * |peakDeriv (twoStepTime n j) t|
        < r ^ (i - j) := by
    intro j hj
    have hji : j < i := Finset.mem_range.mp hj
    have hlt := early_term_lt_exp hn hji hi ht hy
    have hk : 1 ≤ i - j := by omega
    have hR : (500 : ℝ) ≤ (500 : ℝ) ^ (i - j) := by
      calc (500 : ℝ) = (500 : ℝ) ^ 1 := by norm_num
        _ ≤ (500 : ℝ) ^ (i - j) := pow_le_pow_right₀ (by norm_num) hk
    have hxeq := div_twoStepTime_eq_mul hn hi (le_of_lt hji) t
    have hx_ge : (1 / 10) * (500 : ℝ) ^ (i - j) ≤ t / twoStepTime n j := by
      rw [hxeq]
      have hR0 : 0 ≤ (500 : ℝ) ^ (i - j) := by positivity
      exact mul_le_mul_of_nonneg_right hy hR0
    have hRk : (500 : ℝ) * (i - j) ≤ (500 : ℝ) ^ (i - j) := by
      have hpred := le_pow500_pred (i - j)
      have hpredR : ((i - j : ℕ) : ℝ) ≤ (500 : ℝ) ^ (i - j - 1) := by
        exact_mod_cast hpred
      have hcast : (i : ℝ) - (j : ℝ) = ((i - j : ℕ) : ℝ) :=
        (Nat.cast_sub (le_of_lt hji)).symm
      have hpredR' : (i : ℝ) - (j : ℝ) ≤ (500 : ℝ) ^ (i - j - 1) := by
        rw [hcast]
        exact hpredR
      calc (500 : ℝ) * (i - j) ≤ 500 * (500 : ℝ) ^ (i - j - 1) := by
            exact mul_le_mul_of_nonneg_left hpredR' (by norm_num)
        _ = (500 : ℝ) ^ (i - j) := by
            conv_rhs => rw [show i - j = (i - j - 1) + 1 by omega]
            rw [pow_succ]
            ring
    have hexp_le : -(7 / 10) * (t / twoStepTime n j) ≤ -(35 : ℝ) * (i - j) := by
      have h1 : (35 : ℝ) * (i - j) ≤
          (7 / 10) * ((1 / 10) * (500 : ℝ) ^ (i - j)) := by
        nlinarith [hRk]
      have h2 : (7 / 10) * ((1 / 10) * (500 : ℝ) ^ (i - j)) ≤
          (7 / 10) * (t / twoStepTime n j) := by
        nlinarith [hx_ge]
      linarith
    have hrpow : Real.exp (-(35 : ℝ) * (i - j)) = r ^ (i - j) := by
      have hcast : (i : ℝ) - (j : ℝ) = ((i - j : ℕ) : ℝ) :=
        (Nat.cast_sub (le_of_lt hji)).symm
      have h1 : -(35 : ℝ) * (i - j) = ((i - j : ℕ) : ℝ) * (-35) := by
        rw [hcast]
        ring
      rw [h1, Real.exp_natCast_mul, hrdef]
    calc
      peak (twoStepTime n j) t + twoStepTime n i * |peakDeriv (twoStepTime n j) t|
          < Real.exp (-(7 / 10) * (t / twoStepTime n j)) := hlt
      _ ≤ Real.exp (-(35 : ℝ) * (i - j)) := Real.exp_le_exp.mpr hexp_le
      _ = r ^ (i - j) := hrpow
  have hsum_le : ∑ j ∈ Finset.range i,
        (peak (twoStepTime n j) t + twoStepTime n i * |peakDeriv (twoStepTime n j) t|)
      ≤ ∑ j ∈ Finset.range i, r ^ (i - j) :=
    Finset.sum_le_sum (fun j hj => (hterm j hj).le)
  have hrefl : ∑ j ∈ Finset.range i, r ^ (i - j) = ∑ j ∈ Finset.range i, r ^ (j + 1) := by
    have h := Finset.sum_range_reflect (fun m : ℕ => r ^ (m + 1)) i
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < i := Finset.mem_range.mp hj
    have hidx : i - 1 - j + 1 = i - j := by omega
    rw [hidx]
  have hgeom := geom_succ_sum_le r hr0 hr1 i
  have h2r : r / (1 - r) ≤ 2 * r := by
    have h1r : 0 < 1 - r := by linarith
    rw [div_le_iff₀ h1r]
    nlinarith [hrhalf]
  have hrbound : 2 * r < 1 / (10 : ℝ) ^ 12 := by
    have h := exp_neg_35_lt
    calc 2 * r < 2 * (1 / (2 * (10 : ℝ) ^ 12)) := by linarith
      _ = 1 / (10 : ℝ) ^ 12 := by ring
  calc
    ∑ j ∈ Finset.range i,
        (peak (twoStepTime n j) t + twoStepTime n i * |peakDeriv (twoStepTime n j) t|)
        ≤ ∑ j ∈ Finset.range i, r ^ (i - j) := hsum_le
    _ = ∑ j ∈ Finset.range i, r ^ (j + 1) := hrefl
    _ ≤ r / (1 - r) := hgeom
    _ ≤ 2 * r := h2r
    _ < 1 / (10 : ℝ) ^ 12 := hrbound

lemma early_peak_sum_lt {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ} (ht : 0 ≤ t)
    (hy : (1 : ℝ) / 10 ≤ t / twoStepTime n i) :
    earlyPeakSum n i t < 1 / (10 : ℝ) ^ 12 := by
  have h := early_sum_lt hn hi ht hy
  unfold earlyPeakSum
  refine lt_of_le_of_lt ?_ h
  apply Finset.sum_le_sum
  intro j hj
  have hd : 0 ≤ twoStepTime n i * |peakDeriv (twoStepTime n j) t| :=
    mul_nonneg (twoStepTime_pos hn hi).le (abs_nonneg _)
  linarith

lemma early_deriv_abs_sum_lt {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ} (ht : 0 ≤ t)
    (hy : (1 : ℝ) / 10 ≤ t / twoStepTime n i) :
    earlyDerivAbsSum n i t < 1 / (10 : ℝ) ^ 12 := by
  have h := early_sum_lt hn hi ht hy
  unfold earlyDerivAbsSum
  refine lt_of_le_of_lt ?_ h
  apply Finset.sum_le_sum
  intro j hj
  have hji : j < i := Finset.mem_range.mp hj
  have hp : 0 ≤ peak (twoStepTime n j) t :=
    peak_nonneg _ _ (twoStepTime_pos hn (lt_trans hji hi)) ht
  linarith

lemma abs_one_sub_mul_exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) :
    |(1 - x) * Real.exp (-x)| ≤ 1 := by
  have hexpp : 0 < Real.exp (-x) := Real.exp_pos _
  have hax : |1 - x| ≤ Real.exp x := by
    rw [abs_le]
    constructor
    · nlinarith [Real.add_one_le_exp x, Real.exp_pos x]
    · nlinarith [Real.add_one_le_exp x, Real.exp_pos x, hx]
  calc |(1 - x) * Real.exp (-x)| = |1 - x| * Real.exp (-x) := by
        rw [abs_mul, abs_of_pos hexpp]
    _ ≤ Real.exp x * Real.exp (-x) := by gcongr
    _ = 1 := by
        rw [← Real.exp_add]
        norm_num

lemma ti_mul_abs_peakDeriv_le {n i j : ℕ} (hn : 0 < n) (hi : i < n) (hj : j < n)
    {t : ℝ} (ht : 0 ≤ t) :
    twoStepTime n i * |peakDeriv (twoStepTime n j) t|
      ≤ 80 * (twoStepTime n i / twoStepTime n j) := by
  have htj : 0 < twoStepTime n j := twoStepTime_pos hn hj
  have hx0 : 0 ≤ t / twoStepTime n j := div_nonneg ht htj.le
  have hneg : -t / twoStepTime n j = -(t / twoStepTime n j) := by ring
  unfold peakDeriv
  rw [hneg]
  have h80p : 0 < 80 / twoStepTime n j := by positivity
  rw [show 80 / twoStepTime n j * (1 - t / twoStepTime n j) *
        Real.exp (-(t / twoStepTime n j))
      = (80 / twoStepTime n j) *
        ((1 - t / twoStepTime n j) * Real.exp (-(t / twoStepTime n j))) by ring]
  rw [abs_mul, abs_of_pos h80p]
  have hb := abs_one_sub_mul_exp_neg_le_one hx0
  calc twoStepTime n i * ((80 / twoStepTime n j) *
        |(1 - t / twoStepTime n j) * Real.exp (-(t / twoStepTime n j))|)
      = 80 * (twoStepTime n i / twoStepTime n j) *
        |(1 - t / twoStepTime n j) * Real.exp (-(t / twoStepTime n j))| := by
          field_simp [htj.ne']
    _ ≤ 80 * (twoStepTime n i / twoStepTime n j) * 1 := by
          have hcoef : 0 ≤ 80 * (twoStepTime n i / twoStepTime n j) := by
            have hti := twoStepTime_pos hn hi
            positivity
          exact mul_le_mul_of_nonneg_left hb hcoef
    _ = 80 * (twoStepTime n i / twoStepTime n j) := by ring

lemma late_peak_sum_le {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ} (ht : 0 ≤ t) :
    latePeakSum n i t ≤ 80 * (t / twoStepTime n i) / 499 := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  set y := t / twoStepTime n i with hydef
  have hy0 : 0 ≤ y := by
    rw [hydef]
    exact div_nonneg ht hti.le
  unfold latePeakSum
  have hterm : ∀ k ∈ Finset.range (n - i - 1),
      peak (twoStepTime n (i + 1 + k)) t ≤ 80 * y * (1 / (500 : ℝ)) ^ (k + 1) := by
    intro k hk
    have hk' : i + 1 + k < n := by
      have := Finset.mem_range.mp hk
      omega
    have htj : 0 < twoStepTime n (i + 1 + k) := twoStepTime_pos hn hk'
    have hdiff : i + 1 + k - i = k + 1 := by omega
    have hxeq := div_twoStepTime_eq_mul_ge hn hi hk' (by omega : i ≤ i + 1 + k) t
    rw [hdiff] at hxeq
    have hxeq' : t / twoStepTime n (i + 1 + k) = y * (1 / (500 : ℝ)) ^ (k + 1) := by
      rw [hydef]
      exact hxeq
    have hneg : -t / twoStepTime n (i + 1 + k) =
        -(y * (1 / (500 : ℝ)) ^ (k + 1)) := by
      rw [show -t / twoStepTime n (i + 1 + k) =
        -(t / twoStepTime n (i + 1 + k)) by ring, hxeq']
    have hv0 : 0 ≤ y * (1 / (500 : ℝ)) ^ (k + 1) := by
      have : 0 ≤ (1 / (500 : ℝ)) ^ (k + 1) := by positivity
      exact mul_nonneg hy0 this
    have hpeak_eq : peak (twoStepTime n (i + 1 + k)) t =
        80 * (y * (1 / (500 : ℝ)) ^ (k + 1)) *
          Real.exp (-(y * (1 / (500 : ℝ)) ^ (k + 1))) := by
      unfold peak
      rw [hxeq', hneg]
    have hexp_le : Real.exp (-(y * (1 / (500 : ℝ)) ^ (k + 1))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    calc peak (twoStepTime n (i + 1 + k)) t
        = 80 * (y * (1 / (500 : ℝ)) ^ (k + 1)) *
            Real.exp (-(y * (1 / (500 : ℝ)) ^ (k + 1))) := hpeak_eq
      _ ≤ 80 * (y * (1 / (500 : ℝ)) ^ (k + 1)) * 1 := by gcongr
      _ = 80 * y * (1 / (500 : ℝ)) ^ (k + 1) := by ring
  calc latePeakSum n i t
      ≤ ∑ k ∈ Finset.range (n - i - 1), 80 * y * (1 / (500 : ℝ)) ^ (k + 1) :=
        Finset.sum_le_sum hterm
    _ = 80 * y * ∑ k ∈ Finset.range (n - i - 1), (1 / (500 : ℝ)) ^ (k + 1) := by
        rw [Finset.mul_sum]
    _ ≤ 80 * y * (1 / (500 : ℝ) / (1 - 1 / (500 : ℝ))) := by
        have hgeom := geom_succ_sum_le (1 / (500 : ℝ)) (by norm_num) (by norm_num)
          (n - i - 1)
        exact mul_le_mul_of_nonneg_left hgeom (by nlinarith [hy0])
    _ = 80 * y / 499 := by ring

lemma late_deriv_abs_sum_le {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ} (ht : 0 ≤ t) :
    lateDerivAbsSum n i t ≤ 80 / 499 := by
  unfold lateDerivAbsSum
  have hterm : ∀ k ∈ Finset.range (n - i - 1),
      twoStepTime n i * |peakDeriv (twoStepTime n (i + 1 + k)) t|
        ≤ 80 * (1 / (500 : ℝ)) ^ (k + 1) := by
    intro k hk
    have hk' : i + 1 + k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hbase := ti_mul_abs_peakDeriv_le hn hi hk' ht
    have hratio := twoStepTime_ratio_ge hn hi hk' (by omega : i ≤ i + 1 + k)
    have hdiff : i + 1 + k - i = k + 1 := by omega
    rw [hdiff] at hratio
    calc twoStepTime n i * |peakDeriv (twoStepTime n (i + 1 + k)) t|
        ≤ 80 * (twoStepTime n i / twoStepTime n (i + 1 + k)) := hbase
      _ = 80 * (1 / (500 : ℝ)) ^ (k + 1) := by rw [hratio]
  calc ∑ k ∈ Finset.range (n - i - 1),
        twoStepTime n i * |peakDeriv (twoStepTime n (i + 1 + k)) t|
      ≤ ∑ k ∈ Finset.range (n - i - 1), 80 * (1 / (500 : ℝ)) ^ (k + 1) :=
        Finset.sum_le_sum hterm
    _ = 80 * ∑ k ∈ Finset.range (n - i - 1), (1 / (500 : ℝ)) ^ (k + 1) := by
        rw [Finset.mul_sum]
    _ ≤ 80 * (1 / (500 : ℝ) / (1 - 1 / (500 : ℝ))) := by
        have hgeom := geom_succ_sum_le (1 / (500 : ℝ)) (by norm_num) (by norm_num)
          (n - i - 1)
        exact mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ = 80 / 499 := by norm_num

/-! ## 第一步放热项的估计 -/

lemma n_mul_delta {n : ℕ} (hn : 0 < n) : (n : ℝ) * delta n = 1 / 10 := by
  unfold delta
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp [hnR]

lemma sum_firstStep_le {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i ∈ Finset.range n, firstStep n i t ≤ 1 / 10 := by
  have hterm : ∀ i ∈ Finset.range n, firstStep n i t ≤ delta n := by
    intro i hi
    have hti : 0 < twoStepTime n i := twoStepTime_pos hn (Finset.mem_range.mp hi)
    have hx0 : 0 ≤ t / twoStepTime n i := div_nonneg ht hti.le
    have he : Real.exp (-t / twoStepTime n i) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hneg : -t / twoStepTime n i = -(t / twoStepTime n i) := by ring
      rw [hneg]
      linarith
    have hδ0 : 0 ≤ delta n := (delta_pos hn).le
    unfold firstStep
    calc delta n * Real.exp (-t / twoStepTime n i) ≤ delta n * 1 := by gcongr
      _ = delta n := by ring
  calc ∑ i ∈ Finset.range n, firstStep n i t ≤ ∑ i ∈ Finset.range n, delta n :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) * delta n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 1 / 10 := n_mul_delta hn

lemma mul_exp_neg_le_one {u : ℝ} (hu : 500 ≤ u) :
    u * Real.exp (-(1 / 10) * u) ≤ 1 := by
  have harg : 0 ≤ (1 / 10) * u := by nlinarith [hu]
  have hq := Real.quadratic_le_exp_of_nonneg harg
  have hle : u ≤ Real.exp ((1 / 10) * u) := by nlinarith [hq, hu]
  have hp : 0 < Real.exp (-(1 / 10) * u) := Real.exp_pos _
  calc u * Real.exp (-(1 / 10) * u)
      ≤ Real.exp ((1 / 10) * u) * Real.exp (-(1 / 10) * u) :=
        mul_le_mul_of_nonneg_right hle hp.le
    _ = 1 := by
        rw [← Real.exp_add]
        norm_num

lemma firstStepDerivMag_mul_le {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ} (ht : 0 ≤ t)
    (hy : (1 : ℝ) / 10 ≤ t / twoStepTime n i) :
    twoStepTime n i * firstStepDerivMag n t ≤ 1 / 10 + 1 / 5000 := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have htiN : twoStepTime n i ≠ 0 := hti.ne'
  set y := t / twoStepTime n i with hydef
  have hsum_eq : twoStepTime n i * firstStepDerivMag n t =
      ∑ j ∈ Finset.range n, delta n * (twoStepTime n i / twoStepTime n j) *
        Real.exp (-t / twoStepTime n j) := by
    unfold firstStepDerivMag
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have htj : twoStepTime n j ≠ 0 :=
      (twoStepTime_pos hn (Finset.mem_range.mp hj)).ne'
    field_simp [htj]
  rw [hsum_eq]
  let f : ℕ → ℝ := fun j => delta n * (twoStepTime n i / twoStepTime n j) *
        Real.exp (-t / twoStepTime n j)
  have hsplit := sum_range_split f hi
  rw [hsplit]
  dsimp only [f]
  have hearly : ∑ j ∈ Finset.range i,
        delta n * (twoStepTime n i / twoStepTime n j) *
          Real.exp (-t / twoStepTime n j) ≤ (i : ℝ) * delta n := by
    calc ∑ j ∈ Finset.range i,
          delta n * (twoStepTime n i / twoStepTime n j) *
            Real.exp (-t / twoStepTime n j)
        ≤ ∑ j ∈ Finset.range i, delta n := by
          apply Finset.sum_le_sum
          intro j hj
          have hji : j < i := Finset.mem_range.mp hj
          have htj : 0 < twoStepTime n j := twoStepTime_pos hn (lt_trans hji hi)
          have hratio : twoStepTime n i / twoStepTime n j = (500 : ℝ) ^ (i - j) :=
            twoStepTime_ratio_le hn (le_of_lt hji)
          have hk : 1 ≤ i - j := by omega
          have hR : (500 : ℝ) ≤ twoStepTime n i / twoStepTime n j := by
            rw [hratio]
            calc (500 : ℝ) = (500 : ℝ) ^ 1 := by norm_num
              _ ≤ (500 : ℝ) ^ (i - j) := pow_le_pow_right₀ (by norm_num) hk
          have hR0 : 0 ≤ twoStepTime n i / twoStepTime n j := by positivity
          have hx_eq : t / twoStepTime n j = y * (twoStepTime n i / twoStepTime n j) := by
            rw [hydef]
            field_simp [htiN, htj.ne']
          have hyR : (1 / 10) * (twoStepTime n i / twoStepTime n j) ≤
              t / twoStepTime n j := by
            rw [hx_eq]
            exact mul_le_mul_of_nonneg_right hy hR0
          have hexp : Real.exp (-t / twoStepTime n j) ≤
              Real.exp (-(1 / 10) * (twoStepTime n i / twoStepTime n j)) := by
            apply Real.exp_le_exp.mpr
            have hneg : -t / twoStepTime n j = -(t / twoStepTime n j) := by ring
            rw [hneg]
            linarith
          have hprod : (twoStepTime n i / twoStepTime n j) *
                Real.exp (-t / twoStepTime n j)
              ≤ (twoStepTime n i / twoStepTime n j) *
                Real.exp (-(1 / 10) * (twoStepTime n i / twoStepTime n j)) :=
            mul_le_mul_of_nonneg_left hexp hR0
          have hstep : (twoStepTime n i / twoStepTime n j) *
              Real.exp (-t / twoStepTime n j) ≤ 1 :=
            le_trans hprod (mul_exp_neg_le_one hR)
          have hδ0 : 0 ≤ delta n := (delta_pos hn).le
          calc delta n * (twoStepTime n i / twoStepTime n j) *
                Real.exp (-t / twoStepTime n j)
              = delta n * ((twoStepTime n i / twoStepTime n j) *
                  Real.exp (-t / twoStepTime n j)) := by ring
            _ ≤ delta n * 1 := mul_le_mul_of_nonneg_left hstep hδ0
            _ = delta n := by ring
      _ = (i : ℝ) * delta n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hown : delta n * (twoStepTime n i / twoStepTime n i) *
        Real.exp (-t / twoStepTime n i) ≤ delta n := by
    have hratio1 : twoStepTime n i / twoStepTime n i = 1 := div_self htiN
    have hx0 : 0 ≤ t / twoStepTime n i := div_nonneg ht hti.le
    have he : Real.exp (-t / twoStepTime n i) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hneg : -t / twoStepTime n i = -(t / twoStepTime n i) := by ring
      rw [hneg]
      linarith
    have hδ0 : 0 ≤ delta n := (delta_pos hn).le
    rw [hratio1]
    calc delta n * 1 * Real.exp (-t / twoStepTime n i)
        = delta n * Real.exp (-t / twoStepTime n i) := by ring
      _ ≤ delta n * 1 := mul_le_mul_of_nonneg_left he hδ0
      _ = delta n := by ring
  have hlate : ∑ k ∈ Finset.range (n - i - 1),
        delta n * (twoStepTime n i / twoStepTime n (i + 1 + k)) *
          Real.exp (-t / twoStepTime n (i + 1 + k)) ≤
        ((n - i - 1 : ℕ) : ℝ) * (delta n / 500) := by
    calc ∑ k ∈ Finset.range (n - i - 1),
          delta n * (twoStepTime n i / twoStepTime n (i + 1 + k)) *
            Real.exp (-t / twoStepTime n (i + 1 + k))
        ≤ ∑ k ∈ Finset.range (n - i - 1), delta n / 500 := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : i + 1 + k < n := by
            have := Finset.mem_range.mp hk
            omega
          have htj : 0 < twoStepTime n (i + 1 + k) := twoStepTime_pos hn hk'
          have hdiff : i + 1 + k - i = k + 1 := by omega
          have hratio := twoStepTime_ratio_ge hn hi hk' (by omega : i ≤ i + 1 + k)
          rw [hdiff] at hratio
          have hv_le : twoStepTime n i / twoStepTime n (i + 1 + k) ≤ 1 / 500 := by
            rw [hratio, pow_succ']
            have hpow1 : (1 / (500 : ℝ)) ^ k ≤ 1 :=
              pow_le_one₀ (by norm_num) (by norm_num)
            have hpow0 : 0 ≤ (1 / (500 : ℝ)) ^ k := by positivity
            nlinarith
          have hx0 : 0 ≤ t / twoStepTime n (i + 1 + k) := div_nonneg ht htj.le
          have hexp : Real.exp (-t / twoStepTime n (i + 1 + k)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hneg : -t / twoStepTime n (i + 1 + k) =
                -(t / twoStepTime n (i + 1 + k)) := by ring
            rw [hneg]
            linarith
          have hδ0 : 0 ≤ delta n := (delta_pos hn).le
          have hratio0 : 0 ≤ twoStepTime n i / twoStepTime n (i + 1 + k) :=
            div_nonneg hti.le htj.le
          calc delta n * (twoStepTime n i / twoStepTime n (i + 1 + k)) *
                Real.exp (-t / twoStepTime n (i + 1 + k))
              ≤ delta n * (1 / 500) * 1 := by gcongr
            _ = delta n / 500 := by ring
      _ = ((n - i - 1 : ℕ) : ℝ) * (delta n / 500) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hearly_le : (i : ℝ) * delta n + delta n ≤ 1 / 10 := by
    have hsucc : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    have hδ0 : 0 ≤ delta n := (delta_pos hn).le
    have hmul : ((i : ℝ) + 1) * delta n ≤ (n : ℝ) * delta n :=
      mul_le_mul_of_nonneg_right hsucc hδ0
    have hEq := n_mul_delta hn
    nlinarith
  have hlate_le : ((n - i - 1 : ℕ) : ℝ) * (delta n / 500) ≤ 1 / 5000 := by
    have hcount : ((n - i - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show n - i - 1 ≤ n by omega)
    have hδ0 : 0 ≤ delta n := (delta_pos hn).le
    calc ((n - i - 1 : ℕ) : ℝ) * (delta n / 500) ≤ (n : ℝ) * (delta n / 500) := by
          gcongr
      _ = ((n : ℝ) * delta n) / 500 := by ring
      _ = 1 / 5000 := by rw [n_mul_delta hn]; norm_num
  calc (∑ j ∈ Finset.range i,
          delta n * (twoStepTime n i / twoStepTime n j) *
            Real.exp (-t / twoStepTime n j) +
        delta n * (twoStepTime n i / twoStepTime n i) *
          Real.exp (-t / twoStepTime n i)) +
        ∑ k ∈ Finset.range (n - i - 1),
          delta n * (twoStepTime n i / twoStepTime n (i + 1 + k)) *
            Real.exp (-t / twoStepTime n (i + 1 + k))
      ≤ ((i : ℝ) * delta n + delta n) + ((n - i - 1 : ℕ) : ℝ) * (delta n / 500) := by
        gcongr
    _ ≤ 1 / 10 + 1 / 5000 := by linarith

/-! ## 导数和估计 -/

lemma gTermDeriv_eq (n i : ℕ) (t : ℝ) :
    gTermDeriv n i t = peakDeriv (twoStepTime n i) t -
      (delta n / twoStepTime n i) * Real.exp (-t / twoStepTime n i) := by
  unfold gTermDeriv peakDeriv
  ring

lemma sum_gTermDeriv_eq (n : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range n, gTermDeriv n i t =
      peakDerivSum n t - firstStepDerivMag n t := by
  unfold peakDerivSum firstStepDerivMag
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [gTermDeriv_eq]

lemma peakDerivSum_split {n i : ℕ} (hi : i < n) (t : ℝ) :
    peakDerivSum n t =
      (∑ j ∈ Finset.range i, peakDeriv (twoStepTime n j) t +
        peakDeriv (twoStepTime n i) t) +
        ∑ k ∈ Finset.range (n - i - 1),
          peakDeriv (twoStepTime n (i + 1 + k)) t := by
  unfold peakDerivSum
  exact sum_range_split (fun j => peakDeriv (twoStepTime n j) t) hi

lemma abs_mul_sum_peakDeriv_le_early {n i : ℕ} (hn : 0 < n) (hi : i < n) (t : ℝ) :
    |twoStepTime n i * ∑ j ∈ Finset.range i, peakDeriv (twoStepTime n j) t|
      ≤ earlyDerivAbsSum n i t := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  unfold earlyDerivAbsSum
  rw [Finset.mul_sum]
  calc |∑ j ∈ Finset.range i, twoStepTime n i * peakDeriv (twoStepTime n j) t|
      ≤ ∑ j ∈ Finset.range i,
          |twoStepTime n i * peakDeriv (twoStepTime n j) t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range i,
          twoStepTime n i * |peakDeriv (twoStepTime n j) t| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_pos hti]

lemma abs_mul_sum_peakDeriv_le_late {n i : ℕ} (hn : 0 < n) (hi : i < n) (t : ℝ) :
    |twoStepTime n i * ∑ k ∈ Finset.range (n - i - 1),
        peakDeriv (twoStepTime n (i + 1 + k)) t| ≤ lateDerivAbsSum n i t := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  unfold lateDerivAbsSum
  rw [Finset.mul_sum]
  calc |∑ k ∈ Finset.range (n - i - 1),
        twoStepTime n i * peakDeriv (twoStepTime n (i + 1 + k)) t|
      ≤ ∑ k ∈ Finset.range (n - i - 1),
          |twoStepTime n i * peakDeriv (twoStepTime n (i + 1 + k)) t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (n - i - 1),
          twoStepTime n i * |peakDeriv (twoStepTime n (i + 1 + k)) t| := by
        apply Finset.sum_congr rfl
        intro k _
        rw [abs_mul, abs_of_pos hti]

lemma peakDerivSum_mul_bounds {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ} :
    80 * (1 - t / twoStepTime n i) * Real.exp (-(t / twoStepTime n i)) -
        earlyDerivAbsSum n i t - lateDerivAbsSum n i t
      ≤ twoStepTime n i * peakDerivSum n t ∧
    twoStepTime n i * peakDerivSum n t ≤
      80 * (1 - t / twoStepTime n i) * Real.exp (-(t / twoStepTime n i)) +
        earlyDerivAbsSum n i t + lateDerivAbsSum n i t := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have htiN : twoStepTime n i ≠ 0 := hti.ne'
  have hown0 : twoStepTime n i * peakDeriv (twoStepTime n i) t =
      80 * (1 - t / twoStepTime n i) * Real.exp (-t / twoStepTime n i) := by
    unfold peakDeriv
    field_simp [htiN]
  have hexp : Real.exp (-t / twoStepTime n i) =
      Real.exp (-(t / twoStepTime n i)) := by
    congr 1
    ring
  have hown : twoStepTime n i * peakDeriv (twoStepTime n i) t =
      80 * (1 - t / twoStepTime n i) * Real.exp (-(t / twoStepTime n i)) := by
    rw [hown0, hexp]
  have hS := abs_mul_sum_peakDeriv_le_early hn hi t
  have hL := abs_mul_sum_peakDeriv_le_late hn hi t
  have hSlo := (abs_le.mp hS).1
  have hShi := (abs_le.mp hS).2
  have hLlo := (abs_le.mp hL).1
  have hLhi := (abs_le.mp hL).2
  have hsplit := peakDerivSum_split (n := n) (i := i) hi t
  constructor
  · calc 80 * (1 - t / twoStepTime n i) * Real.exp (-(t / twoStepTime n i)) -
          earlyDerivAbsSum n i t - lateDerivAbsSum n i t
        = twoStepTime n i * peakDeriv (twoStepTime n i) t -
            earlyDerivAbsSum n i t - lateDerivAbsSum n i t := by rw [hown]
      _ ≤ twoStepTime n i * (∑ j ∈ Finset.range i, peakDeriv (twoStepTime n j) t) +
            twoStepTime n i * peakDeriv (twoStepTime n i) t +
            twoStepTime n i * (∑ k ∈ Finset.range (n - i - 1),
              peakDeriv (twoStepTime n (i + 1 + k)) t) := by
          nlinarith [hSlo, hLlo]
      _ = twoStepTime n i * peakDerivSum n t := by
          rw [hsplit]
          ring
  · calc twoStepTime n i * peakDerivSum n t
        = twoStepTime n i * (∑ j ∈ Finset.range i, peakDeriv (twoStepTime n j) t) +
            twoStepTime n i * peakDeriv (twoStepTime n i) t +
            twoStepTime n i * (∑ k ∈ Finset.range (n - i - 1),
              peakDeriv (twoStepTime n (i + 1 + k)) t) := by
          rw [hsplit]
          ring
      _ ≤ earlyDerivAbsSum n i t +
            twoStepTime n i * peakDeriv (twoStepTime n i) t +
            lateDerivAbsSum n i t := by nlinarith [hShi, hLhi]
      _ = 80 * (1 - t / twoStepTime n i) * Real.exp (-(t / twoStepTime n i)) +
            earlyDerivAbsSum n i t + lateDerivAbsSum n i t := by
          rw [hown]
          ring

lemma firstStepDerivMag_nonneg (n : ℕ) (hn : 0 < n) (t : ℝ) :
    0 ≤ firstStepDerivMag n t := by
  unfold firstStepDerivMag
  apply Finset.sum_nonneg
  intro j hj
  have htj : 0 < twoStepTime n j := twoStepTime_pos hn (Finset.mem_range.mp hj)
  have hδ0 : 0 ≤ delta n := (delta_pos hn).le
  have h1 : 0 ≤ delta n / twoStepTime n j := div_nonneg hδ0 htj.le
  exact mul_nonneg h1 (Real.exp_pos _).le

lemma three_exp_neg_four_le {y : ℝ} (hy1 : (5 : ℝ) / 2 ≤ y) (hy2 : y ≤ 4) :
    (3 : ℝ) * Real.exp (-4) ≤ (y - 1) * Real.exp (-y) := by
  set s := 4 - y with hs
  have hs0 : 0 ≤ s := by linarith
  have hs15 : s ≤ 3 / 2 := by linarith
  have hExp := Real.add_one_le_exp s
  have hprod : (3 : ℝ) ≤ (3 - s) * (1 + s) := by nlinarith [hs0, hs15]
  have h3s : 0 ≤ 3 - s := by linarith
  have hExp2 : (3 : ℝ) ≤ (3 - s) * Real.exp s := by
    calc (3 : ℝ) ≤ (3 - s) * (1 + s) := hprod
      _ ≤ (3 - s) * Real.exp s :=
        mul_le_mul_of_nonneg_left (by linarith [hExp] : (1 + s) ≤ Real.exp s) h3s
  have h4 : 0 < Real.exp (-4) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hExp2 h4.le
  have hexp : Real.exp s * Real.exp (-4) = Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
    have : s = 4 - y := hs
    rw [this]
    ring
  calc (3 : ℝ) * Real.exp (-4)
      ≤ ((3 - s) * Real.exp s) * Real.exp (-4) := hmul
    _ = (3 - s) * (Real.exp s * Real.exp (-4)) := by ring
    _ = (3 - s) * Real.exp (-y) := by rw [hexp]
    _ = (y - 1) * Real.exp (-y) := by
        have : 3 - s = y - 1 := by rw [hs]; ring
        rw [this]

lemma first_interval_main_lower {y : ℝ} (_hy1 : (1 : ℝ) / 10 ≤ y) (hy2 : y ≤ 3 / 10) :
    (56 : ℝ) * Real.exp (-(3 / 10)) ≤ 80 * (1 - y) * Real.exp (-y) := by
  have h7 : (7 : ℝ) / 10 ≤ 1 - y := by linarith
  have hexp : Real.exp (-(3 / 10)) ≤ Real.exp (-y) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc (56 : ℝ) * Real.exp (-(3 / 10))
      = 80 * ((7 : ℝ) / 10) * Real.exp (-(3 / 10)) := by norm_num
    _ ≤ 80 * (1 - y) * Real.exp (-y) := by gcongr

lemma second_interval_main_upper {y : ℝ} (hy1 : (5 : ℝ) / 2 ≤ y) (hy2 : y ≤ 4) :
    80 * (1 - y) * Real.exp (-y) ≤ -(240 : ℝ) * Real.exp (-4) := by
  have h := three_exp_neg_four_le hy1 hy2
  have heq : 80 * (1 - y) * Real.exp (-y) =
      -80 * ((y - 1) * Real.exp (-y)) := by ring
  rw [heq]
  nlinarith [h]

/-- 表 3.3 第一行：在 `[0.1 t_i, 0.3 t_i]` 上 `t_i g' > 40`。 -/
theorem gChain_deriv_first_interval {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ}
    (h1 : (1 / 10) * twoStepTime n i ≤ t)
    (h2 : t ≤ (3 / 10) * twoStepTime n i) :
    (40 : ℝ) < twoStepTime n i * deriv (fun s : ℝ => gChain n s) t := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have ht0 : 0 ≤ t := by nlinarith [h1, hti]
  have hy1 : (1 : ℝ) / 10 ≤ t / twoStepTime n i := by
    rw [le_div_iff₀ hti]
    nlinarith [h1]
  have hy2 : t / twoStepTime n i ≤ 3 / 10 := by
    rw [div_le_iff₀ hti]
    nlinarith [h2]
  have hmain := first_interval_main_lower hy1 hy2
  have hmain74 : (56 : ℝ) * (0.74 : ℝ) ≤
      80 * (1 - t / twoStepTime n i) * Real.exp (-(t / twoStepTime n i)) := by
    calc (56 : ℝ) * (0.74 : ℝ) ≤ 56 * Real.exp (-(3 / 10)) := by
          nlinarith [exp_neg_three_tenths_gt]
      _ ≤ 80 * (1 - t / twoStepTime n i) * Real.exp (-(t / twoStepTime n i)) := hmain
  have hbounds := (peakDerivSum_mul_bounds hn hi (t := t)).1
  have hfirst := firstStepDerivMag_mul_le hn hi ht0 hy1
  have hearly := (early_deriv_abs_sum_lt hn hi ht0 hy1).le
  have hlate := late_deriv_abs_sum_le hn hi ht0
  have hderivEq : twoStepTime n i * deriv (fun s : ℝ => gChain n s) t =
      twoStepTime n i * peakDerivSum n t -
        twoStepTime n i * firstStepDerivMag n t := by
    rw [gChain_deriv_eq n hn t, sum_gTermDeriv_eq]
    ring
  calc
    (40 : ℝ) < 56 * (0.74 : ℝ) - 1 / (10 : ℝ) ^ 12 - 80 / 499 - (1 / 10 + 1 / 5000) := by
      norm_num
    _ ≤ 80 * (1 - t / twoStepTime n i) * Real.exp (-(t / twoStepTime n i)) -
          earlyDerivAbsSum n i t - lateDerivAbsSum n i t -
          twoStepTime n i * firstStepDerivMag n t := by
        nlinarith [hmain74, hearly, hlate, hfirst]
    _ ≤ twoStepTime n i * peakDerivSum n t -
          twoStepTime n i * firstStepDerivMag n t := by
        nlinarith [hbounds]
    _ = twoStepTime n i * deriv (fun s : ℝ => gChain n s) t := by rw [hderivEq]

/-- 表 3.3 第二行：在 `[2.5 t_i, 4 t_i]` 上 `t_i g' < -4`。 -/
theorem gChain_deriv_second_interval {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ}
    (h1 : (5 / 2) * twoStepTime n i ≤ t)
    (h2 : t ≤ 4 * twoStepTime n i) :
    twoStepTime n i * deriv (fun s : ℝ => gChain n s) t < -4 := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have ht0 : 0 ≤ t := by nlinarith [h1, hti]
  have hy1 : (5 : ℝ) / 2 ≤ t / twoStepTime n i := by
    rw [le_div_iff₀ hti]
    nlinarith [h1]
  have hy2 : t / twoStepTime n i ≤ 4 := by
    rw [div_le_iff₀ hti]
    nlinarith [h2]
  have hy1' : (1 : ℝ) / 10 ≤ t / twoStepTime n i := by linarith
  have hmain := second_interval_main_upper hy1 hy2
  have hbounds := (peakDerivSum_mul_bounds hn hi (t := t)).2
  have hearly := (early_deriv_abs_sum_lt hn hi ht0 hy1').le
  have hlate := late_deriv_abs_sum_le hn hi ht0
  have hnonneg : 0 ≤ twoStepTime n i * firstStepDerivMag n t :=
    mul_nonneg hti.le (firstStepDerivMag_nonneg n hn t)
  have hderivEq : twoStepTime n i * deriv (fun s : ℝ => gChain n s) t =
      twoStepTime n i * peakDerivSum n t -
        twoStepTime n i * firstStepDerivMag n t := by
    rw [gChain_deriv_eq n hn t, sum_gTermDeriv_eq]
    ring
  calc
    twoStepTime n i * deriv (fun s : ℝ => gChain n s) t
        = twoStepTime n i * peakDerivSum n t -
            twoStepTime n i * firstStepDerivMag n t := hderivEq
    _ ≤ twoStepTime n i * peakDerivSum n t := by linarith
    _ ≤ (80 * (1 - t / twoStepTime n i) * Real.exp (-(t / twoStepTime n i)) +
            earlyDerivAbsSum n i t + lateDerivAbsSum n i t) := hbounds
    _ ≤ -(240 : ℝ) * Real.exp (-4) + 1 / (10 : ℝ) ^ 12 + 80 / 499 := by
        nlinarith [hmain, hearly, hlate]
    _ < -4 := by
        have h := exp_neg_four_gt
        nlinarith [h]

lemma gChain_deriv_pos_first_interval {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ}
    (h1 : (1 / 10) * twoStepTime n i ≤ t)
    (h2 : t ≤ (3 / 10) * twoStepTime n i) :
    0 < deriv (fun s : ℝ => gChain n s) t := by
  have h := gChain_deriv_first_interval hn hi h1 h2
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  nlinarith

lemma gChain_deriv_neg_second_interval {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ}
    (h1 : (5 / 2) * twoStepTime n i ≤ t)
    (h2 : t ≤ 4 * twoStepTime n i) :
    deriv (fun s : ℝ => gChain n s) t < 0 := by
  have h := gChain_deriv_second_interval hn hi h1 h2
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  nlinarith

/-! ## 端点放热率估计 -/

lemma peak_mul_self (t0 y : ℝ) (ht0 : t0 ≠ 0) :
    peak t0 (y * t0) = 80 * y * Real.exp (-y) := by
  unfold peak
  have h1 : y * t0 / t0 = y := by field_simp [ht0]
  have h2 : -(y * t0) / t0 = -y := by field_simp [ht0]
  rw [h1, h2]

lemma peakSum_eq {n i : ℕ} (hi : i < n) (t : ℝ) :
    ∑ j ∈ Finset.range n, peak (twoStepTime n j) t =
      earlyPeakSum n i t + peak (twoStepTime n i) t + latePeakSum n i t := by
  unfold earlyPeakSum latePeakSum
  have h := sum_range_split (fun j => peak (twoStepTime n j) t) hi
  rw [h]

lemma chainTerm_le_gChain {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ} (ht : 0 ≤ t) :
    chainTerm n i t ≤ gChain n t := by
  unfold gChain
  exact Finset.single_le_sum (f := fun j => chainTerm n j t)
    (fun j hj => by
    have hj' : j < n := Finset.mem_range.mp hj
    rw [chainTerm_eq]
    exact add_nonneg (firstStep_nonneg n j t)
      (peak_nonneg (twoStepTime n j) t (twoStepTime_pos hn hj') ht))
    (Finset.mem_range.mpr hi)

lemma peak_le_gChain {n i : ℕ} (hn : 0 < n) (hi : i < n) {y : ℝ} (hy : 0 ≤ y) :
    peak (twoStepTime n i) (y * twoStepTime n i) ≤
      gChain n (y * twoStepTime n i) := by
  have ht0 : 0 ≤ y * twoStepTime n i :=
    mul_nonneg hy (twoStepTime_pos hn hi).le
  have hle : peak (twoStepTime n i) (y * twoStepTime n i) ≤
      chainTerm n i (y * twoStepTime n i) := by
    rw [chainTerm_eq]
    have hfs := firstStep_nonneg n i (y * twoStepTime n i)
    linarith
  exact le_trans hle (chainTerm_le_gChain hn hi ht0)

/-- 端点的第一步放热率上界：`gChain (0.1 t_i) < 10`。 -/
theorem gChain_left_endpoint_lt {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    gChain n ((1 / 10) * twoStepTime n i) < 10 := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  set t := (1 / 10) * twoStepTime n i with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have hy_eq : t / twoStepTime n i = 1 / 10 := by
    rw [htdef]
    field_simp [hti.ne']
  have hy : (1 : ℝ) / 10 ≤ t / twoStepTime n i := by rw [hy_eq]
  have hfirst := sum_firstStep_le hn ht0
  have hearly := early_peak_sum_lt hn hi ht0 hy
  have hlate := late_peak_sum_le hn hi ht0
  have hlate' : latePeakSum n i t ≤ 8 / 499 := by
    calc latePeakSum n i t ≤ 80 * (t / twoStepTime n i) / 499 := hlate
      _ = 8 / 499 := by rw [hy_eq]; norm_num
  have hown : peak (twoStepTime n i) t ≤ 8 := by
    have hp : peak (twoStepTime n i) t = 8 * Real.exp (-(1 / 10)) := by
      rw [htdef, peak_mul_self (twoStepTime n i) (1 / 10) hti.ne']
      norm_num
    rw [hp]
    have hexp : Real.exp (-(1 / 10)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      norm_num
    nlinarith
  have hpeakSplit := peakSum_eq (n := n) (i := i) hi t
  have hpeakSum : ∑ j ∈ Finset.range n, peak (twoStepTime n j) t ≤
      1 / (10 : ℝ) ^ 12 + 8 + 8 / 499 := by
    rw [hpeakSplit]
    nlinarith [hearly, hown, hlate']
  calc gChain n t = (∑ j ∈ Finset.range n, firstStep n j t) +
        ∑ j ∈ Finset.range n, peak (twoStepTime n j) t := gChain_eq_sum n t
    _ ≤ 1 / 10 + (1 / (10 : ℝ) ^ 12 + 8 + 8 / 499) := by
        linarith [hfirst, hpeakSum]
    _ < 10 := by norm_num

theorem gChain_gt_at_three_tenths {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    (15.3 : ℝ) < gChain n ((3 / 10) * twoStepTime n i) := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have hge := peak_le_gChain hn hi (y := (3 / 10)) (by norm_num)
  have hpeak : peak (twoStepTime n i) ((3 / 10) * twoStepTime n i) =
      24 * Real.exp (-(3 / 10)) := by
    rw [peak_mul_self (twoStepTime n i) (3 / 10) hti.ne']
    norm_num
  rw [hpeak] at hge
  nlinarith [hge, exp_neg_three_tenths_gt]

theorem gChain_gt_at_five_halves {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    (15.3 : ℝ) < gChain n ((5 / 2) * twoStepTime n i) := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have hge := peak_le_gChain hn hi (y := (5 / 2)) (by norm_num)
  have hpeak : peak (twoStepTime n i) ((5 / 2) * twoStepTime n i) =
      200 * Real.exp (-(5 / 2)) := by
    rw [peak_mul_self (twoStepTime n i) (5 / 2) hti.ne']
    norm_num
  rw [hpeak] at hge
  nlinarith [hge, exp_neg_five_halves_gt]

theorem gChain_right_endpoint_lt {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    gChain n (4 * twoStepTime n i) < 10 := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  set t := 4 * twoStepTime n i with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have hy_eq : t / twoStepTime n i = 4 := by
    rw [htdef]
    field_simp [hti.ne']
  have hy : (1 : ℝ) / 10 ≤ t / twoStepTime n i := by rw [hy_eq]; norm_num
  have hfirst := sum_firstStep_le hn ht0
  have hearly := early_peak_sum_lt hn hi ht0 hy
  have hlate := late_peak_sum_le hn hi ht0
  have hlate' : latePeakSum n i t ≤ 320 / 499 := by
    calc latePeakSum n i t ≤ 80 * (t / twoStepTime n i) / 499 := hlate
      _ = 320 / 499 := by rw [hy_eq]; norm_num
  have hown : peak (twoStepTime n i) t ≤ 320 / 54 := by
    have hp : peak (twoStepTime n i) t = 320 * Real.exp (-4) := by
      rw [htdef, peak_mul_self (twoStepTime n i) 4 hti.ne']
      norm_num
    rw [hp]
    have h := exp_neg_four_lt
    nlinarith
  have hpeakSplit := peakSum_eq (n := n) (i := i) hi t
  have hpeakSum : ∑ j ∈ Finset.range n, peak (twoStepTime n j) t ≤
      1 / (10 : ℝ) ^ 12 + 320 / 54 + 320 / 499 := by
    rw [hpeakSplit]
    nlinarith [hearly, hown, hlate']
  calc gChain n t = (∑ j ∈ Finset.range n, firstStep n j t) +
        ∑ j ∈ Finset.range n, peak (twoStepTime n j) t := gChain_eq_sum n t
    _ ≤ 1 / 10 + (1 / (10 : ℝ) ^ 12 + 320 / 54 + 320 / 499) := by
        linarith [hfirst, hpeakSum]
    _ < 10 := by norm_num

/-! ## 最大时间尺度 `t_n` 的估计 -/

lemma twoStepTime_last_lt {n : ℕ} (hn : 0 < n) :
    twoStepTime n (n - 1) < 0.005 := by
  unfold twoStepTime
  have hD : 0 < timeDenom n := timeDenom_pos hn
  have hδ : 0 < delta n := delta_pos hn
  have h80 : 0 < 80 + delta n := by linarith
  have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hpowle : (500 : ℝ) ^ (n - 1) ≤ timeDenom n := by
    unfold timeDenom
    exact Finset.single_le_sum (fun j _ => by positivity) hmem
  have hpowpos : 0 < (500 : ℝ) ^ (n - 1) := by positivity
  have hdenlt : (80 : ℝ) * (500 : ℝ) ^ (n - 1) <
      (80 + delta n) * timeDenom n := by
    have h1 : (80 : ℝ) < 80 + delta n := by linarith
    calc (80 : ℝ) * (500 : ℝ) ^ (n - 1)
        < (80 + delta n) * (500 : ℝ) ^ (n - 1) := by gcongr
      _ ≤ (80 + delta n) * timeDenom n := by gcongr
  have hnumpos : 0 < (2 / 5 : ℝ) * (500 : ℝ) ^ (n - 1) := by positivity
  calc ((2 / 5 : ℝ) * (500 : ℝ) ^ (n - 1)) / ((80 + delta n) * timeDenom n)
      < ((2 / 5 : ℝ) * (500 : ℝ) ^ (n - 1)) /
          ((80 : ℝ) * (500 : ℝ) ^ (n - 1)) :=
        div_lt_div_of_pos_left hnumpos (by positivity) hdenlt
    _ = 0.005 := by
        have hpowne : (500 : ℝ) ^ (n - 1) ≠ 0 := hpowpos.ne'
        field_simp [hpowne]
        norm_num

lemma four_mul_twoStepTime_last_lt {n : ℕ} (hn : 0 < n) :
    4 * twoStepTime n (n - 1) < 0.02 := by
  have h := twoStepTime_last_lt hn
  linarith

/-! ## 峰间区间的放热率界 -/

lemma peak_ge_three_tenths {y : ℝ} (hy1 : (3 : ℝ) / 10 ≤ y) (hy2 : y ≤ 1) :
    (24 : ℝ) * Real.exp (-(3 / 10)) ≤ 80 * y * Real.exp (-y) := by
  set s := y - 3 / 10 with hs
  have hs0 : 0 ≤ s := by linarith
  have hs7 : s ≤ 7 / 10 := by linarith
  have hy_eq : y = s + 3 / 10 := by rw [hs]; ring
  have hprod : (3 : ℝ) / 10 ≤ (s + 3 / 10) * (1 - s) := by nlinarith [hs0, hs7]
  have hstep : (s + 3 / 10) * (1 - s) ≤ (s + 3 / 10) * Real.exp (-s) := by
    apply mul_le_mul_of_nonneg_left
    · exact Real.one_sub_le_exp_neg s
    · linarith
  have hmain : (3 : ℝ) / 10 ≤ (s + 3 / 10) * Real.exp (-s) := le_trans hprod hstep
  have hexp_eq : Real.exp (-s) * Real.exp (-(3 / 10)) = Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
    rw [hy_eq]
    ring
  calc (24 : ℝ) * Real.exp (-(3 / 10))
      = 80 * ((3 : ℝ) / 10) * Real.exp (-(3 / 10)) := by norm_num
    _ ≤ 80 * ((s + 3 / 10) * Real.exp (-s)) * Real.exp (-(3 / 10)) := by
        nlinarith [hmain, Real.exp_pos (-(3 / 10))]
    _ = 80 * y * Real.exp (-y) := by
        have h1 : 80 * ((s + 3 / 10) * Real.exp (-s)) * Real.exp (-(3 / 10)) =
            80 * (s + 3 / 10) * (Real.exp (-s) * Real.exp (-(3 / 10))) := by ring
        rw [h1, hexp_eq, hy_eq]

lemma peak_ge_five_halves {y : ℝ} (hy1 : (1 : ℝ) ≤ y) (hy2 : y ≤ 5 / 2) :
    (200 : ℝ) * Real.exp (-(5 / 2)) ≤ 80 * y * Real.exp (-y) := by
  set s := 5 / 2 - y with hs
  have hs0 : 0 ≤ s := by linarith
  have hs15 : s ≤ 3 / 2 := by linarith
  have hy_eq : y = 5 / 2 - s := by rw [hs]; ring
  have hExp : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hprod : (5 : ℝ) / 2 ≤ (5 / 2 - s) * (1 + s) := by nlinarith [hs0, hs15]
  have hstep : (5 / 2 - s) * (1 + s) ≤ (5 / 2 - s) * Real.exp s := by
    apply mul_le_mul_of_nonneg_left hExp
    linarith
  have hmain : (5 : ℝ) / 2 ≤ (5 / 2 - s) * Real.exp s := le_trans hprod hstep
  have hexp_eq : Real.exp s * Real.exp (-(5 / 2)) = Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
    rw [hy_eq]
    ring
  calc (200 : ℝ) * Real.exp (-(5 / 2))
      = 80 * ((5 : ℝ) / 2) * Real.exp (-(5 / 2)) := by norm_num
    _ ≤ 80 * ((5 / 2 - s) * Real.exp s) * Real.exp (-(5 / 2)) := by
        nlinarith [hmain, Real.exp_pos (-(5 / 2))]
    _ = 80 * y * Real.exp (-y) := by
        have h1 : 80 * ((5 / 2 - s) * Real.exp s) * Real.exp (-(5 / 2)) =
            80 * (5 / 2 - s) * (Real.exp s * Real.exp (-(5 / 2))) := by ring
        rw [h1, hexp_eq, hy_eq]

lemma peak_le_after_four {y : ℝ} (hy : 4 ≤ y) :
    80 * y * Real.exp (-y) ≤ 320 * Real.exp (-4) := by
  have hExp : 1 + (y - 4) ≤ Real.exp (y - 4) := by
    linarith [Real.add_one_le_exp (y - 4)]
  have hpos3 : 0 < y - 3 := by linarith
  have hyl : y - 3 ≤ Real.exp (y - 4) := by linarith [hExp]
  have hle : Real.exp (-(y - 4)) ≤ 1 / (y - 3) := by
    have h := one_div_le_one_div_of_le hpos3 hyl
    have hEq : Real.exp (-(y - 4)) = (Real.exp (y - 4))⁻¹ := Real.exp_neg (y - 4)
    rw [hEq]
    simpa [one_div] using h
  have hfac : y * Real.exp (-(y - 4)) ≤ 4 := by
    calc y * Real.exp (-(y - 4)) ≤ y * (1 / (y - 3)) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
      _ = y / (y - 3) := by ring
      _ ≤ 4 := by
          rw [div_le_iff₀ hpos3]
          nlinarith [hy]
  have hexp : Real.exp (-y) = Real.exp (-4) * Real.exp (-(y - 4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc 80 * y * Real.exp (-y)
      = 80 * y * (Real.exp (-4) * Real.exp (-(y - 4))) := by rw [hexp]
    _ = 80 * Real.exp (-4) * (y * Real.exp (-(y - 4))) := by ring
    _ ≤ 80 * Real.exp (-4) * 4 := by
        exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 320 * Real.exp (-4) := by ring

lemma peak_le_after_ten {y : ℝ} (hy : 10 ≤ y) :
    80 * y * Real.exp (-y) ≤ 800 * Real.exp (-10) := by
  have hExp : 1 + (y - 10) ≤ Real.exp (y - 10) := by
    linarith [Real.add_one_le_exp (y - 10)]
  have hpos9 : 0 < y - 9 := by linarith
  have hyl : y - 9 ≤ Real.exp (y - 10) := by linarith [hExp]
  have hle : Real.exp (-(y - 10)) ≤ 1 / (y - 9) := by
    have h := one_div_le_one_div_of_le hpos9 hyl
    have hEq : Real.exp (-(y - 10)) = (Real.exp (y - 10))⁻¹ := Real.exp_neg (y - 10)
    rw [hEq]
    simpa [one_div] using h
  have hfac : y * Real.exp (-(y - 10)) ≤ 10 := by
    calc y * Real.exp (-(y - 10)) ≤ y * (1 / (y - 9)) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
      _ = y / (y - 9) := by ring
      _ ≤ 10 := by
          rw [div_le_iff₀ hpos9]
          nlinarith [hy]
  have hexp : Real.exp (-y) = Real.exp (-10) * Real.exp (-(y - 10)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc 80 * y * Real.exp (-y)
      = 80 * y * (Real.exp (-10) * Real.exp (-(y - 10))) := by rw [hexp]
    _ = 80 * Real.exp (-10) * (y * Real.exp (-(y - 10))) := by ring
    _ ≤ 80 * Real.exp (-10) * 10 := by
        exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 800 * Real.exp (-10) := by ring

lemma exp_neg_ten_lt : Real.exp (-10) < 1 / 1000 := by
  rw [Real.exp_neg]
  simpa [one_div] using
    one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1000) exp_ten_gt

theorem gChain_lt_ten_between {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ}
    (h1 : 4 * twoStepTime n i ≤ t)
    (h2 : t ≤ 50 * twoStepTime n i) :
    gChain n t < 10 := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have ht0 : 0 ≤ t := by nlinarith [h1, hti]
  have hy1 : (4 : ℝ) ≤ t / twoStepTime n i := by
    rw [le_div_iff₀ hti]
    nlinarith [h1]
  have hy2 : t / twoStepTime n i ≤ 50 := by
    rw [div_le_iff₀ hti]
    nlinarith [h2]
  have hy01 : (1 : ℝ) / 10 ≤ t / twoStepTime n i := by linarith
  have hfirst := sum_firstStep_le hn ht0
  have hearly := (early_peak_sum_lt hn hi ht0 hy01).le
  have hlate := late_peak_sum_le hn hi ht0
  have hownExpr : peak (twoStepTime n i) t =
      80 * (t / twoStepTime n i) * Real.exp (-(t / twoStepTime n i)) := by
    unfold peak
    have hneg : -t / twoStepTime n i = -(t / twoStepTime n i) := by ring
    rw [hneg]
  have hpeakSplit := peakSum_eq (n := n) (i := i) hi t
  by_cases hy10 : t / twoStepTime n i ≤ 10
  · have hown : peak (twoStepTime n i) t ≤ 320 * Real.exp (-4) := by
      rw [hownExpr]
      exact peak_le_after_four hy1
    have hown' : peak (twoStepTime n i) t ≤ 320 / 54 := by
      have h := exp_neg_four_lt
      calc peak (twoStepTime n i) t ≤ 320 * Real.exp (-4) := hown
        _ ≤ 320 / 54 := by nlinarith [h]
    have hlate' : latePeakSum n i t ≤ 800 / 499 := by
      calc latePeakSum n i t ≤ 80 * (t / twoStepTime n i) / 499 := hlate
        _ ≤ 80 * 10 / 499 := by gcongr
        _ = 800 / 499 := by norm_num
    have hpeakSum : ∑ j ∈ Finset.range n, peak (twoStepTime n j) t ≤
        1 / (10 : ℝ) ^ 12 + 320 / 54 + 800 / 499 := by
      rw [hpeakSplit]
      nlinarith [hearly, hown', hlate']
    calc gChain n t = (∑ j ∈ Finset.range n, firstStep n j t) +
          ∑ j ∈ Finset.range n, peak (twoStepTime n j) t := gChain_eq_sum n t
      _ ≤ 1 / 10 + (1 / (10 : ℝ) ^ 12 + 320 / 54 + 800 / 499) := by
          linarith [hfirst, hpeakSum]
      _ < 10 := by norm_num
  · have hy10' : (10 : ℝ) ≤ t / twoStepTime n i := by linarith
    have hown : peak (twoStepTime n i) t ≤ 800 * Real.exp (-10) := by
      rw [hownExpr]
      exact peak_le_after_ten hy10'
    have hown' : peak (twoStepTime n i) t ≤ 0.8 := by
      have h := exp_neg_ten_lt
      calc peak (twoStepTime n i) t ≤ 800 * Real.exp (-10) := hown
        _ ≤ 800 * (1 / 1000) := by nlinarith [h]
        _ = 0.8 := by norm_num
    have hlate' : latePeakSum n i t ≤ 4000 / 499 := by
      calc latePeakSum n i t ≤ 80 * (t / twoStepTime n i) / 499 := hlate
        _ ≤ 80 * 50 / 499 := by gcongr
        _ = 4000 / 499 := by norm_num
    have hpeakSum : ∑ j ∈ Finset.range n, peak (twoStepTime n j) t ≤
        1 / (10 : ℝ) ^ 12 + 0.8 + 4000 / 499 := by
      rw [hpeakSplit]
      nlinarith [hearly, hown', hlate']
    calc gChain n t = (∑ j ∈ Finset.range n, firstStep n j t) +
          ∑ j ∈ Finset.range n, peak (twoStepTime n j) t := gChain_eq_sum n t
      _ ≤ 1 / 10 + (1 / (10 : ℝ) ^ 12 + 0.8 + 4000 / 499) := by
          linarith [hfirst, hpeakSum]
      _ < 10 := by norm_num

lemma twoStepTime_succ {n i : ℕ} (hn : 0 < n) (hi : i + 1 < n) :
    twoStepTime n (i + 1) = 500 * twoStepTime n i := by
  have h := twoStepTime_ratio_ge hn (by omega : i < n) hi (by omega : i ≤ i + 1)
  have hdiff : i + 1 - i = 1 := by omega
  rw [hdiff, pow_one] at h
  have hne : twoStepTime n i ≠ 0 := (twoStepTime_pos hn (by omega : i < n)).ne'
  have htj : twoStepTime n (i + 1) ≠ 0 := (twoStepTime_pos hn hi).ne'
  field_simp [hne, htj] at h
  linarith [h]

/-- 相邻两峰之间 `[4 t_i, 0.1 t_{i+1}] = [4 t_i, 50 t_i]` 上的放热率上界。 -/
theorem gChain_lt_ten_between_next {n i : ℕ} (hn : 0 < n) (hi : i + 1 < n) {t : ℝ}
    (h1 : 4 * twoStepTime n i ≤ t)
    (h2 : t ≤ (1 / 10) * twoStepTime n (i + 1)) :
    gChain n t < 10 := by
  have hsucc := twoStepTime_succ hn hi
  apply gChain_lt_ten_between hn (by omega : i < n) h1
  rw [hsucc] at h2
  linarith

theorem gChain_lt_ten_before_first {n : ℕ} (hn : 0 < n) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ (1 / 10) * twoStepTime n 0) :
    gChain n t < 10 := by
  have h0 : 0 < n := hn
  have hti : 0 < twoStepTime n 0 := twoStepTime_pos hn h0
  have hx0 : 0 ≤ t / twoStepTime n 0 := div_nonneg ht0 hti.le
  have hxle : t / twoStepTime n 0 ≤ 1 / 10 := by
    rw [div_le_iff₀ hti]
    nlinarith [ht1]
  have hfirst := sum_firstStep_le hn ht0
  have hlate := late_peak_sum_le hn h0 ht0
  have hlate' : latePeakSum n 0 t ≤ 8 / 499 := by
    calc latePeakSum n 0 t ≤ 80 * (t / twoStepTime n 0) / 499 := hlate
      _ ≤ 80 * (1 / 10) / 499 := by gcongr
      _ = 8 / 499 := by norm_num
  have hown : peak (twoStepTime n 0) t ≤ 8 := by
    unfold peak
    have hexp : Real.exp (-t / twoStepTime n 0) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hneg : -t / twoStepTime n 0 = -(t / twoStepTime n 0) := by ring
      rw [hneg]
      linarith
    have hprod : 80 * (t / twoStepTime n 0) ≤ 8 := by nlinarith [hxle, hx0]
    calc 80 * (t / twoStepTime n 0) * Real.exp (-t / twoStepTime n 0)
        ≤ 80 * (t / twoStepTime n 0) * 1 := by
          have hcoef : 0 ≤ 80 * (t / twoStepTime n 0) := by positivity
          exact mul_le_mul_of_nonneg_left hexp hcoef
      _ ≤ 8 := by nlinarith [hprod]
  have hearly0 : earlyPeakSum n 0 t = 0 := by simp [earlyPeakSum]
  have hpeakSplit := peakSum_eq (n := n) (i := 0) h0 t
  have hpeakSum : ∑ j ∈ Finset.range n, peak (twoStepTime n j) t ≤ 8 + 8 / 499 := by
    rw [hpeakSplit, hearly0]
    nlinarith [hown, hlate']
  calc gChain n t = (∑ j ∈ Finset.range n, firstStep n j t) +
        ∑ j ∈ Finset.range n, peak (twoStepTime n j) t := gChain_eq_sum n t
    _ ≤ 1 / 10 + (8 + 8 / 499) := by linarith [hfirst, hpeakSum]
    _ < 10 := by norm_num

theorem gChain_gt_between {n i : ℕ} (hn : 0 < n) (hi : i < n) {t : ℝ}
    (h1 : (3 / 10) * twoStepTime n i ≤ t)
    (h2 : t ≤ (5 / 2) * twoStepTime n i) :
    (15.3 : ℝ) < gChain n t := by
  have hti : 0 < twoStepTime n i := twoStepTime_pos hn hi
  have ht0 : 0 ≤ t := by nlinarith [h1, hti]
  have hy1 : (3 : ℝ) / 10 ≤ t / twoStepTime n i := by
    rw [le_div_iff₀ hti]
    nlinarith [h1]
  have hy2 : t / twoStepTime n i ≤ 5 / 2 := by
    rw [div_le_iff₀ hti]
    nlinarith [h2]
  have hpeak_le : peak (twoStepTime n i) t ≤ gChain n t := by
    have hle : peak (twoStepTime n i) t ≤ chainTerm n i t := by
      rw [chainTerm_eq]
      have hfs := firstStep_nonneg n i t
      linarith
    exact le_trans hle (chainTerm_le_gChain hn hi ht0)
  have hneg : -t / twoStepTime n i = -(t / twoStepTime n i) := by ring
  unfold peak at hpeak_le
  rw [hneg] at hpeak_le
  by_cases hy : t / twoStepTime n i ≤ 1
  · have hp := peak_ge_three_tenths hy1 hy
    have hconst : (15.3 : ℝ) < 24 * Real.exp (-(3 / 10)) := by
      nlinarith [exp_neg_three_tenths_gt]
    nlinarith [hp, hpeak_le, hconst]
  · have hy_ge : (1 : ℝ) ≤ t / twoStepTime n i := by linarith
    have hp := peak_ge_five_halves hy_ge hy2
    have hconst : (15.3 : ℝ) < 200 * Real.exp (-(5 / 2)) := by
      nlinarith [exp_neg_five_halves_gt]
    nlinarith [hp, hpeak_le, hconst]

theorem gChain_lt_seven_point_five_after_last {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : 4 * twoStepTime n (n - 1) ≤ t) :
    gChain n t < 7.5 := by
  have hi : n - 1 < n := by omega
  have hti : 0 < twoStepTime n (n - 1) := twoStepTime_pos hn hi
  have ht0 : 0 ≤ t := by nlinarith [ht, hti]
  have hy_ge : (4 : ℝ) ≤ t / twoStepTime n (n - 1) := by
    rw [le_div_iff₀ hti]
    nlinarith [ht]
  have hy : (1 : ℝ) / 10 ≤ t / twoStepTime n (n - 1) := by linarith
  have hfirst := sum_firstStep_le hn ht0
  have hearly := early_peak_sum_lt hn hi ht0 hy
  have hown : peak (twoStepTime n (n - 1)) t ≤ 320 * Real.exp (-4) := by
    have hpeq : peak (twoStepTime n (n - 1)) t =
        80 * (t / twoStepTime n (n - 1)) *
          Real.exp (-(t / twoStepTime n (n - 1))) := by
      unfold peak
      have hneg : -t / twoStepTime n (n - 1) =
          -(t / twoStepTime n (n - 1)) := by ring
      rw [hneg]
    rw [hpeq]
    exact peak_le_after_four hy_ge
  have hpeakSplit := peakSum_eq (n := n) (i := n - 1) hi t
  have hlate0 : latePeakSum n (n - 1) t = 0 := by
    have hzero : n - (n - 1) - 1 = 0 := by omega
    unfold latePeakSum
    rw [hzero]
    simp
  have hpeakSum : ∑ j ∈ Finset.range n, peak (twoStepTime n j) t ≤
      1 / (10 : ℝ) ^ 12 + 320 * Real.exp (-4) := by
    rw [hpeakSplit, hlate0]
    nlinarith [hearly, hown]
  calc gChain n t = (∑ j ∈ Finset.range n, firstStep n j t) +
        ∑ j ∈ Finset.range n, peak (twoStepTime n j) t := gChain_eq_sum n t
    _ ≤ 1 / 10 + (1 / (10 : ℝ) ^ 12 + 320 * Real.exp (-4)) := by
        linarith [hfirst, hpeakSum]
    _ < 7.5 := by
        have h := exp_neg_four_lt
        nlinarith [h]

end TransonicReaction
