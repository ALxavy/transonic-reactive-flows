import TransonicVerification.Model.Network
import TransonicVerification.Construction.Extrema
import TransonicVerification.Construction.PeakEstimates
import TransonicVerification.Analysis.Counting
import TransonicVerification.Analysis.DepthOne
import TransonicVerification.Model.ExitCurve
import TransonicVerification.Model.SecondVariationInstance

set_option maxHeartbeats 1600000
set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# 定理 3.3 与定理 1.1 的构造部分

本模块在已有接口上组装论文第 3 章的主干结论：

* `chainNetwork n hn`：论文中 `n` 条并联两步链 `A_i → B_i → C` 的实际
  `LinearNetwork (2*n+1)` 实例。其放热率满足
  `networkG (chainNetwork n hn) = gChain n`，
  且该网络的入口、能量与速率参数逐项对应论文式 (3.1.1)；
* `theorem_3_3`：对满足 `ExtremumData` 与 `PressureCurve` 的抽象压力曲线，
  由命题 3.1、引理 3.2 给出解数示性公式（论文定理 3.3）；
* `rootCounts_realized_on_open_intervals`：每个解数 `0, …, 2n+1` 都在非空开
  背压区间上实现；
* `ActualExtremumInstantiation` 把真实 ODE 层尚未提供的输入显式隔离；
  `main_theorem_1_1_construction` 只在该接口下断言构造部分。这里**没有**
  声称已从真实流证明该接口，也没有证明固定网络的解数有限上界。

`ExtremumData` 与 `PressureCurve` 中尚未由真实 ODE 实例化的字段（短时
`10<Γ<153/10`、交点处 `0<Γ̇<90`、`P'=a(Γ-g)` 及 `a` 的数值界等）在
`Construction/Extrema.lean` 与 `Model/ShortTimeBounds.lean`、
`Model/SecondVariation.lean` 中被条件化处理；本文件不改变这一状态。
-/

noncomputable section

open scoped BigOperators Classical
open Set Filter

namespace TransonicReaction

/-! ## `n` 条并联两步链的线性网络 -/

/-- 第 `i` 条链的第一个组分 `A_i` 在 `Fin (2*n+1)` 中的位置。 -/
def chainIndexA {n : ℕ} (i : Fin n) : Fin (2*n+1) := ⟨i.val, by omega⟩

/-- 第 `i` 条链的中间组分 `B_i` 在 `Fin (2*n+1)` 中的位置。 -/
def chainIndexB {n : ℕ} (i : Fin n) : Fin (2*n+1) := ⟨n + i.val, by omega⟩

/-- 所有链共享的最终产物 `C` 在 `Fin (2*n+1)` 中的位置。 -/
def chainIndexC (n : ℕ) : Fin (2*n+1) := ⟨2*n, by omega⟩

/-- 速率矩阵：`A_i → B_i` 与 `B_i → C` 的速率常数均为 `k_i=1/t_i`。 -/
def chainRate (n : ℕ) : Fin (2*n+1) → Fin (2*n+1) → ℝ :=
  fun k l =>
    if hk : k.val < n then
      if l.val = n + k.val then 1 / twoStepTime n k.val else 0
    else if hk2 : k.val < 2*n then
      if l.val = 2*n then 1 / twoStepTime n (k.val - n) else 0
    else 0

/-- 化学能：`e_{A_i}=e_A`，`e_{B_i}=e_B(n)`，`e_C=0`。 -/
def chainEnergy (n : ℕ) : Fin (2*n+1) → ℝ :=
  fun k => if k.val < n then eA else if k.val < 2*n then eB n else 0

/-- 入口质量分数：只在 `A_i` 上取 `w_i=t_i/∑_j t_j`。 -/
def chainInlet (n : ℕ) : Fin (2*n+1) → ℝ :=
  fun k => if hk : k.val < n then weight n k.val else 0

/-- 把 `Fin (2*n+1)` 上的和拆成 `A_i`、`B_i`、`C` 三段。 -/
lemma sum_fin_two_n_add_one (n : ℕ) {α : Type*} [AddCommMonoid α]
    (f : Fin (2*n+1) → α) :
    (∑ k : Fin (2*n+1), f k) =
      (∑ i : Fin n, f (chainIndexA i)) +
      (∑ i : Fin n, f (chainIndexB i)) +
      f (chainIndexC n) := by
  classical
  let g : ℕ → α := fun k => if h : k < 2*n+1 then f ⟨k, h⟩ else 0
  have hfun : (∑ k : Fin (2*n+1), f k) = ∑ k : Fin (2*n+1), g k.val := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [g]
    rw [dif_pos k.isLt]
  rw [hfun, Fin.sum_univ_eq_sum_range g (2*n+1)]
  have h1 : (∑ x ∈ Finset.range (2*n+1), g x) =
      (∑ x ∈ Finset.range n, g x) +
      (∑ x ∈ Finset.range (n+1), g (n + x)) := by
    rw [show 2*n+1 = n + (n+1) by omega, Finset.sum_range_add]
  rw [h1, Finset.sum_range_succ]
  have hA : (∑ x ∈ Finset.range n, g x) = ∑ i : Fin n, f (chainIndexA i) := by
    have h2 : (∑ x ∈ Finset.range n, g x) = ∑ x : Fin n, g x.val := by
      rw [Fin.sum_univ_eq_sum_range g n]
    rw [h2]
    apply Finset.sum_congr rfl
    intro i _
    simp only [g]
    rw [dif_pos (show i.val < 2*n+1 by omega)]
    rfl
  have hB : (∑ x ∈ Finset.range n, g (n + x)) = ∑ i : Fin n, f (chainIndexB i) := by
    have h2 : (∑ x ∈ Finset.range n, g (n + x)) = ∑ x : Fin n, g (n + x.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun x => g (n + x)) n]
    rw [h2]
    apply Finset.sum_congr rfl
    intro i _
    simp only [g]
    rw [dif_pos (show n + i.val < 2*n+1 by omega)]
    rfl
  have hC : g (n + n) = f (chainIndexC n) := by
    simp only [g]
    rw [dif_pos (by omega)]
    congr 1
    ext
    simp [chainIndexC]
    omega
  rw [hA, hB, hC]
  simp [add_assoc]

/-- 入口质量分数之和为一。 -/
lemma chainInlet_sum (n : ℕ) (hn : 0 < n) :
    (∑ k : Fin (2*n+1), chainInlet n k) = 1 := by
  classical
  let g : ℕ → ℝ := fun k =>
    if h : k < 2*n+1 then chainInlet n ⟨k, h⟩ else 0
  have hfun : (∑ k : Fin (2*n+1), chainInlet n k) = ∑ k : Fin (2*n+1), g k.val := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [g]
    rw [dif_pos k.isLt]
  rw [hfun, Fin.sum_univ_eq_sum_range g (2*n+1)]
  have hsplit : (∑ k ∈ Finset.range (2*n+1), g k) =
      ∑ k ∈ Finset.range n, g k := by
    rw [show 2*n+1 = n + (n+1) by omega, Finset.sum_range_add]
    have hzero : (∑ x ∈ Finset.range (n+1), g (n + x)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hxlt : x < n + 1 := Finset.mem_range.mp hx
      have hlt1 : n + x < 2*n+1 := by omega
      simp only [g]
      rw [dif_pos hlt1]
      unfold chainInlet
      have hnot : ¬ (n + x < n) := by omega
      simp [hnot]
    rw [hzero, add_zero]
  rw [hsplit]
  have hweight : (∑ k ∈ Finset.range n, g k) = ∑ k ∈ Finset.range n, weight n k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hlt : k < 2*n+1 := by omega
    simp only [g]
    rw [dif_pos hlt]
    unfold chainInlet
    simp [hklt]
  rw [hweight]
  simpa using (sum_weights hn)

/-- 所有速率非负。 -/
lemma chainRate_nonneg (n : ℕ) (hn : 0 < n) (k l : Fin (2*n+1)) :
    0 ≤ chainRate n k l := by
  unfold chainRate
  by_cases hk : k.val < n
  · rw [dif_pos hk]
    by_cases h1 : l.val = n + k.val
    · rw [if_pos h1]
      exact div_nonneg zero_le_one (le_of_lt (twoStepTime_pos hn hk))
    · rw [if_neg h1]
  · rw [dif_neg hk]
    by_cases hk2 : k.val < 2*n
    · rw [dif_pos hk2]
      by_cases h2 : l.val = 2*n
      · rw [if_pos h2]
        have hi : k.val - n < n := by omega
        exact div_nonneg zero_le_one (le_of_lt (twoStepTime_pos hn hi))
      · rw [if_neg h2]
    · rw [dif_neg hk2]

/-- 速率矩阵对角元为零。 -/
lemma chainRate_self (n : ℕ) (hn : 0 < n) (k : Fin (2*n+1)) :
    chainRate n k k = 0 := by
  unfold chainRate
  by_cases hk : k.val < n
  · rw [dif_pos hk]
    have h : ¬ (k.val = n + k.val) := by omega
    rw [if_neg h]
  · rw [dif_neg hk]
    by_cases hk2 : k.val < 2*n
    · rw [dif_pos hk2]
      have h : ¬ (k.val = 2*n) := by omega
      rw [if_neg h]
    · rw [dif_neg hk2]

/-- 每步都放热：`rate i j * (energy i - energy j) ≥ 0`。 -/
lemma chainEnergy_heat_nonneg (n : ℕ) (hn : 0 < n) (k l : Fin (2*n+1)) :
    0 ≤ chainRate n k l * (chainEnergy n k - chainEnergy n l) := by
  unfold chainRate chainEnergy
  by_cases hk : k.val < n
  · rw [dif_pos hk]
    by_cases h1 : l.val = n + k.val
    · rw [if_pos h1]
      have hln : ¬ l.val < n := by omega
      have hlt : l.val < 2*n := by omega
      have hkE : (if k.val < n then eA else if k.val < 2*n then eB n else 0) = eA := by
        simp [hk]
      have hlE : (if l.val < n then eA else if l.val < 2*n then eB n else 0) = eB n := by
        simp [hln, hlt]
      rw [hkE, hlE]
      have hδ : 0 < delta n := delta_pos hn
      have h80 : 0 < 80 + delta n := by positivity
      have hsub : 0 ≤ eA - eB n := by
        rw [eA_sub_eB hn]
        exact div_nonneg (mul_nonneg (by norm_num) (le_of_lt hδ)) (le_of_lt h80)
      apply mul_nonneg _ hsub
      exact div_nonneg zero_le_one (le_of_lt (twoStepTime_pos hn hk))
    · rw [if_neg h1]
      simp
  · rw [dif_neg hk]
    by_cases hk2 : k.val < 2*n
    · rw [dif_pos hk2]
      by_cases h2 : l.val = 2*n
      · rw [if_pos h2]
        have hkE : (if k.val < n then eA else if k.val < 2*n then eB n else 0) = eB n := by
          simp [hk, hk2]
        have hlE : (if l.val < n then eA else if l.val < 2*n then eB n else 0) = 0 := by
          have hn1 : ¬ (l.val < n) := by omega
          have hn2 : ¬ (l.val < 2*n) := by omega
          simp [hn1, hn2]
        rw [hkE, hlE, sub_zero]
        apply mul_nonneg _ (eB_nonneg n)
        apply div_nonneg zero_le_one
        exact le_of_lt (twoStepTime_pos hn (by omega))
      · rw [if_neg h2]
        simp
    · rw [dif_neg hk2]
      simp

/-- 论文 `n` 条并联两步链对应的有限线性网络实例。 -/
def chainNetwork (n : ℕ) (hn : 0 < n) : LinearNetwork (2*n+1) where
  rate := chainRate n
  rate_nonneg := chainRate_nonneg n hn
  rate_self := chainRate_self n hn
  energy := chainEnergy n
  inlet := chainInlet n
  inlet_nonneg := by
    intro k
    unfold chainInlet
    by_cases hk : k.val < n
    · simp only [hk, dite_true]
      unfold weight
      have hden : 0 < ∑ j ∈ Finset.range n, twoStepTime n j := by
        rw [sum_twoStepTime hn]
        have := delta_pos hn
        positivity
      exact div_nonneg (le_of_lt (twoStepTime_pos hn hk)) (le_of_lt hden)
    · simp [hk]
  inlet_sum := chainInlet_sum n hn
  heat_nonneg := chainEnergy_heat_nonneg n hn

/-! ### 速率矩阵的行与列 -/

lemma chainRate_from_A (n : ℕ) (i : Fin n) (l : Fin (2*n+1)) :
    chainRate n (chainIndexA i) l =
      if l = chainIndexB i then 1 / twoStepTime n i.val else 0 := by
  unfold chainRate chainIndexA chainIndexB
  rw [dif_pos i.isLt]
  by_cases h : l = ⟨n + i.val, by omega⟩
  · subst h
    simp
  · have hval : l.val ≠ n + i.val := by
      intro hv
      exact h (Fin.ext (by simpa [chainIndexB] using hv))
    simp [h, hval]

lemma chainRate_from_B (n : ℕ) (i : Fin n) (l : Fin (2*n+1)) :
    chainRate n (chainIndexB i) l =
      if l = chainIndexC n then 1 / twoStepTime n i.val else 0 := by
  unfold chainRate chainIndexB chainIndexC
  have h1 : ¬ (n + i.val < n) := by omega
  have h2 : n + i.val < 2*n := by omega
  rw [dif_neg h1, dif_pos h2]
  by_cases h : l = ⟨2*n, by omega⟩
  · subst h
    simp
  · have hval : l.val ≠ 2*n := by
      intro hv
      exact h (Fin.ext (by simpa [chainIndexC] using hv))
    simp [h, hval]

lemma chainRate_from_C (n : ℕ) (l : Fin (2*n+1)) :
    chainRate n (chainIndexC n) l = 0 := by
  unfold chainRate chainIndexC
  have h1 : ¬ (2*n < n) := by omega
  have h2 : ¬ (2*n < 2*n) := by omega
  rw [dif_neg h1, dif_neg h2]

lemma chainRate_to_A (n : ℕ) (j : Fin (2*n+1)) (i : Fin n) :
    chainRate n j (chainIndexA i) = 0 := by
  unfold chainRate chainIndexA
  by_cases h1 : j.val < n
  · rw [dif_pos h1]
    have h : ¬ (i.val = n + j.val) := by omega
    rw [if_neg h]
  · rw [dif_neg h1]
    by_cases h2 : j.val < 2*n
    · rw [dif_pos h2]
      have h : ¬ (i.val = 2*n) := by omega
      rw [if_neg h]
    · rw [dif_neg h2]

lemma chainRate_to_B (n : ℕ) (j : Fin (2*n+1)) (i : Fin n) :
    chainRate n j (chainIndexB i) =
      if j = chainIndexA i then 1 / twoStepTime n i.val else 0 := by
  by_cases h : j = chainIndexA i
  · subst h
    unfold chainRate chainIndexA chainIndexB
    rw [dif_pos i.isLt]
    simp
  · unfold chainRate chainIndexB
    by_cases h1 : j.val < n
    · rw [dif_pos h1]
      have hne_val : j.val ≠ i.val := by
        intro hv
        exact h (Fin.ext (by simpa [chainIndexA] using hv))
      have hne : ¬ (n + i.val = n + j.val) := by omega
      rw [if_neg hne]
      simp [h]
    · rw [dif_neg h1]
      by_cases h2 : j.val < 2*n
      · rw [dif_pos h2]
        have hne : ¬ (n + i.val = 2*n) := by omega
        rw [if_neg hne]
        simp [h]
      · rw [dif_neg h2]
        simp [h]

lemma chainRate_to_C_of_A (n : ℕ) (i : Fin n) :
    chainRate n (chainIndexA i) (chainIndexC n) = 0 := by
  unfold chainRate chainIndexA chainIndexC
  rw [dif_pos i.isLt]
  have h : ¬ (2*n = n + i.val) := by omega
  rw [if_neg h]

lemma chainRate_to_C_of_B (n : ℕ) (i : Fin n) :
    chainRate n (chainIndexB i) (chainIndexC n) = 1 / twoStepTime n i.val := by
  unfold chainRate chainIndexB chainIndexC
  have h1 : ¬ (n + i.val < n) := by omega
  have h2 : n + i.val < 2*n := by omega
  rw [dif_neg h1, dif_pos h2]
  have h : n + i.val - n = i.val := by omega
  rw [if_pos rfl, h]

lemma chainRate_to_C_of_C (n : ℕ) :
    chainRate n (chainIndexC n) (chainIndexC n) = 0 := by
  unfold chainRate chainIndexC
  have h1 : ¬ (2*n < n) := by omega
  have h2 : ¬ (2*n < 2*n) := by omega
  rw [dif_neg h1, dif_neg h2]

/-! ### 流出率与列和 -/

lemma networkOutRate_chain_A (n : ℕ) (hn : 0 < n) (i : Fin n) :
    networkOutRate (chainNetwork n hn) (chainIndexA i) =
      1 / twoStepTime n i.val := by
  unfold networkOutRate
  change (∑ l, chainRate n (chainIndexA i) l) = 1 / twoStepTime n i.val
  rw [Finset.sum_congr rfl (fun l _ => chainRate_from_A n i l)]
  simp

lemma networkOutRate_chain_B (n : ℕ) (hn : 0 < n) (i : Fin n) :
    networkOutRate (chainNetwork n hn) (chainIndexB i) =
      1 / twoStepTime n i.val := by
  unfold networkOutRate
  change (∑ l, chainRate n (chainIndexB i) l) = 1 / twoStepTime n i.val
  rw [Finset.sum_congr rfl (fun l _ => chainRate_from_B n i l)]
  simp

lemma networkOutRate_chain_C (n : ℕ) (hn : 0 < n) :
    networkOutRate (chainNetwork n hn) (chainIndexC n) = 0 := by
  unfold networkOutRate
  change (∑ l, chainRate n (chainIndexC n) l) = 0
  rw [Finset.sum_congr rfl (fun l _ => chainRate_from_C n l)]
  simp

lemma sum_rate_mul_to_A (n : ℕ) (Y : Fin (2*n+1) → ℝ) (i : Fin n) :
    (∑ j : Fin (2*n+1), chainRate n j (chainIndexA i) * Y j) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [chainRate_to_A n j i, zero_mul]

lemma sum_rate_mul_to_B (n : ℕ) (Y : Fin (2*n+1) → ℝ) (i : Fin n) :
    (∑ j : Fin (2*n+1), chainRate n j (chainIndexB i) * Y j) =
      (1 / twoStepTime n i.val) * Y (chainIndexA i) := by
  calc
    (∑ j : Fin (2*n+1), chainRate n j (chainIndexB i) * Y j) =
        ∑ j : Fin (2*n+1),
          (if j = chainIndexA i then 1 / twoStepTime n i.val else 0) * Y j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [chainRate_to_B n j i]
    _ = (1 / twoStepTime n i.val) * Y (chainIndexA i) := by
      rw [Finset.sum_eq_single (chainIndexA i)]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        simp at h

lemma sum_rate_mul_to_C (n : ℕ) (Y : Fin (2*n+1) → ℝ) :
    (∑ j : Fin (2*n+1), chainRate n j (chainIndexC n) * Y j) =
      ∑ i : Fin n, (1 / twoStepTime n i.val) * Y (chainIndexB i) := by
  rw [sum_fin_two_n_add_one n (fun j => chainRate n j (chainIndexC n) * Y j)]
  have hA : (∑ i : Fin n, chainRate n (chainIndexA i) (chainIndexC n) * Y (chainIndexA i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [chainRate_to_C_of_A n i, zero_mul]
  have hB : (∑ i : Fin n, chainRate n (chainIndexB i) (chainIndexC n) * Y (chainIndexB i)) =
      ∑ i : Fin n, (1 / twoStepTime n i.val) * Y (chainIndexB i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [chainRate_to_C_of_B n i]
  have hC : chainRate n (chainIndexC n) (chainIndexC n) * Y (chainIndexC n) = 0 := by
    rw [chainRate_to_C_of_C n, zero_mul]
  rw [hA, hB, hC, zero_add, add_zero]

/-! ### 线性算子 `L` 在三个组分块上的作用 -/

lemma networkL_chain_A (n : ℕ) (hn : 0 < n) (Y : Fin (2*n+1) → ℝ) (i : Fin n) :
    networkL (chainNetwork n hn) Y (chainIndexA i) =
      -(1 / twoStepTime n i.val) * Y (chainIndexA i) := by
  rw [networkL_apply]
  change (∑ j : Fin (2*n+1), chainRate n j (chainIndexA i) * Y j) -
      networkOutRate (chainNetwork n hn) (chainIndexA i) * Y (chainIndexA i) = _
  rw [sum_rate_mul_to_A n Y i, networkOutRate_chain_A]
  ring

lemma networkL_chain_B (n : ℕ) (hn : 0 < n) (Y : Fin (2*n+1) → ℝ) (i : Fin n) :
    networkL (chainNetwork n hn) Y (chainIndexB i) =
      (1 / twoStepTime n i.val) * Y (chainIndexA i) -
        (1 / twoStepTime n i.val) * Y (chainIndexB i) := by
  rw [networkL_apply]
  change (∑ j : Fin (2*n+1), chainRate n j (chainIndexB i) * Y j) -
      networkOutRate (chainNetwork n hn) (chainIndexB i) * Y (chainIndexB i) = _
  rw [sum_rate_mul_to_B n Y i, networkOutRate_chain_B]

lemma networkL_chain_C (n : ℕ) (hn : 0 < n) (Y : Fin (2*n+1) → ℝ) :
    networkL (chainNetwork n hn) Y (chainIndexC n) =
      ∑ i : Fin n, (1 / twoStepTime n i.val) * Y (chainIndexB i) := by
  rw [networkL_apply]
  change (∑ j : Fin (2*n+1), chainRate n j (chainIndexC n) * Y j) -
      networkOutRate (chainNetwork n hn) (chainIndexC n) * Y (chainIndexC n) = _
  rw [sum_rate_mul_to_C, networkOutRate_chain_C]
  simp

/-! ### 闭式组分与初值 -/

/-- 第 `i` 条链第一个组分的闭式质量分数。 -/
def chainYA (n : ℕ) (i : Fin n) (t : ℝ) : ℝ :=
  YA (weight n i.val) (twoStepTime n i.val) t

/-- 第 `i` 条链中间组分的闭式质量分数。 -/
def chainYB (n : ℕ) (i : Fin n) (t : ℝ) : ℝ :=
  YB (weight n i.val) (twoStepTime n i.val) t

/-- 全网质量分数向量的闭式候选解：前两块为 `YA`、`YB`，最后一维由质量守恒给出。 -/
def chainExplicitY (n : ℕ) (t : ℝ) : Fin (2*n+1) → ℝ :=
  fun k =>
    if hk : k.val < n then chainYA n ⟨k.val, hk⟩ t
    else if hk2 : k.val < 2*n then chainYB n ⟨k.val - n, by omega⟩ t
    else 1 - ∑ i : Fin n, (chainYA n i t + chainYB n i t)

lemma chainYA_zero (n : ℕ) (i : Fin n) : chainYA n i 0 = weight n i.val := by
  unfold chainYA YA
  simp

lemma chainYB_zero (n : ℕ) (i : Fin n) : chainYB n i 0 = 0 := by
  unfold chainYB YB
  simp

lemma chainYA_hasDerivAt (n : ℕ) (i : Fin n) (t : ℝ) :
    HasDerivAt (chainYA n i)
      (-(1 / twoStepTime n i.val) * chainYA n i t) t := by
  unfold chainYA
  have h := YA_hasDerivAt (weight n i.val) (twoStepTime n i.val) t
  convert h using 1
  unfold kRate
  ring

lemma chainYB_hasDerivAt (n : ℕ) (i : Fin n) (t : ℝ) :
    HasDerivAt (chainYB n i)
      ((1 / twoStepTime n i.val) * chainYA n i t -
        (1 / twoStepTime n i.val) * chainYB n i t) t := by
  unfold chainYB chainYA
  have h := YB_hasDerivAt (weight n i.val) (twoStepTime n i.val) t
  convert h using 1
  unfold kRate
  ring

lemma sum_weight_fin (n : ℕ) (hn : 0 < n) :
    (∑ i : Fin n, weight n i.val) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => weight n k) n]
  exact sum_weights hn

lemma chainExplicitY_zero (n : ℕ) (hn : 0 < n) :
    chainExplicitY n 0 = (chainNetwork n hn).inlet := by
  funext k
  change chainExplicitY n 0 k = chainInlet n k
  unfold chainExplicitY chainInlet
  by_cases hk : k.val < n
  · rw [dif_pos hk]
    rw [dif_pos hk]
    exact chainYA_zero n ⟨k.val, hk⟩
  · rw [dif_neg hk]
    by_cases hk2 : k.val < 2*n
    · rw [dif_pos hk2]
      rw [dif_neg hk]
      exact chainYB_zero n ⟨k.val - n, by omega⟩
    · rw [dif_neg hk2]
      rw [dif_neg hk]
      have hsum : (∑ i : Fin n, (chainYA n i 0 + chainYB n i 0)) = 1 := by
        simp [chainYA_zero, chainYB_zero, sum_weight_fin n hn]
      rw [hsum, sub_self]

lemma chainExplicitY_value_A (n : ℕ) (t : ℝ) (i : Fin n) :
    chainExplicitY n t (chainIndexA i) = chainYA n i t := by
  unfold chainExplicitY
  have h : (chainIndexA i).val < n := i.isLt
  rw [dif_pos h]
  rfl

lemma chainExplicitY_value_B (n : ℕ) (t : ℝ) (i : Fin n) :
    chainExplicitY n t (chainIndexB i) = chainYB n i t := by
  unfold chainExplicitY
  have h1 : ¬ (chainIndexB i).val < n := by
    simp only [chainIndexB]
    omega
  have h2 : (chainIndexB i).val < 2*n := by
    simp only [chainIndexB]
    omega
  rw [dif_neg h1, dif_pos h2]
  have hidx : (⟨(chainIndexB i).val - n, by omega⟩ : Fin n) = i := by
    ext
    simp [chainIndexB]
  rw [hidx]

lemma chainExplicitY_hasDerivAt (n : ℕ) (hn : 0 < n) (t : ℝ) :
    HasDerivAt (chainExplicitY n)
      (networkL (chainNetwork n hn) (chainExplicitY n t)) t := by
  rw [hasDerivAt_pi]
  intro k
  by_cases hk : k.val < n
  · have hcoord : (fun s => chainExplicitY n s k) =
        fun s => chainYA n ⟨k.val, hk⟩ s := by
      funext s
      simp [chainExplicitY, hk]
    rw [hcoord]
    let i : Fin n := ⟨k.val, hk⟩
    have hk_eq : k = chainIndexA i := by
      ext
      rfl
    have hnet : networkL (chainNetwork n hn) (chainExplicitY n t) k =
        -(1 / twoStepTime n i.val) * chainExplicitY n t k := by
      rw [hk_eq, networkL_chain_A]
    rw [hnet]
    have hval : chainExplicitY n t k = chainYA n i t := by
      simpa using congrFun hcoord t
    rw [hval]
    exact chainYA_hasDerivAt n i t
  · by_cases hk2 : k.val < 2*n
    · have hcoord : (fun s => chainExplicitY n s k) =
          fun s => chainYB n ⟨k.val - n, by omega⟩ s := by
        funext s
        simp [chainExplicitY, hk, hk2]
      rw [hcoord]
      let i : Fin n := ⟨k.val - n, by omega⟩
      have hk_eq : k = chainIndexB i := by
        ext
        simp [chainIndexB, i]
        omega
      have hnet : networkL (chainNetwork n hn) (chainExplicitY n t) k =
          (1 / twoStepTime n i.val) * chainExplicitY n t (chainIndexA i) -
            (1 / twoStepTime n i.val) * chainExplicitY n t (chainIndexB i) := by
        rw [hk_eq, networkL_chain_B]
      rw [hnet, chainExplicitY_value_A, chainExplicitY_value_B]
      exact chainYB_hasDerivAt n i t
    · have hk_eq : k = chainIndexC n := by
        ext
        have hklt := k.isLt
        simp only [chainIndexC]
        omega
      have hcoord : (fun s => chainExplicitY n s k) =
          fun s => 1 - ∑ i : Fin n, (chainYA n i s + chainYB n i s) := by
        funext s
        simp [chainExplicitY, hk, hk2]
      have hnet : networkL (chainNetwork n hn) (chainExplicitY n t) k =
          ∑ i : Fin n, (1 / twoStepTime n i.val) * chainExplicitY n t (chainIndexB i) := by
        rw [hk_eq, networkL_chain_C]
      rw [hcoord, hnet]
      simp_rw [chainExplicitY_value_B]
      have hsum : HasDerivAt
          (fun s => ∑ i : Fin n, (chainYA n i s + chainYB n i s))
          (∑ i : Fin n, (-(1 / twoStepTime n i.val) * chainYA n i t +
            ((1 / twoStepTime n i.val) * chainYA n i t -
              (1 / twoStepTime n i.val) * chainYB n i t))) t := by
        apply HasDerivAt.fun_sum
        intro i _
        exact (chainYA_hasDerivAt n i t).add (chainYB_hasDerivAt n i t)
      have hderiv := (hasDerivAt_const t (1 : ℝ)).sub hsum
      have hderiv' : HasDerivAt
          (fun s => 1 - ∑ i : Fin n, (chainYA n i s + chainYB n i s))
          (∑ i : Fin n, (1 / twoStepTime n i.val) * chainYB n i t) t := by
        refine hderiv.congr_deriv ?_
        rw [zero_sub]
        have hneg : (∑ i : Fin n,
            (-(1 / twoStepTime n i.val) * chainYA n i t +
              ((1 / twoStepTime n i.val) * chainYA n i t -
                (1 / twoStepTime n i.val) * chainYB n i t))) =
            -∑ i : Fin n, (1 / twoStepTime n i.val) * chainYB n i t := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hneg, neg_neg]
      exact hderiv'

lemma networkY_eq_chainExplicitY (n : ℕ) (hn : 0 < n) :
    networkY (chainNetwork n hn) = chainExplicitY n := by
  apply ODE_solution_unique_univ
    (v := fun (_ : ℝ) (y : Fin (2*n+1) → ℝ) => networkL (chainNetwork n hn) y)
    (s := fun _ => Set.univ)
    (K := ‖networkL (chainNetwork n hn)‖₊)
    (f := networkY (chainNetwork n hn)) (g := chainExplicitY n) (t₀ := 0)
  · intro t
    exact (networkL (chainNetwork n hn)).lipschitzWith.lipschitzOnWith
  · intro t
    exact ⟨networkY_hasDerivAt (chainNetwork n hn) t, trivial⟩
  · intro t
    exact ⟨chainExplicitY_hasDerivAt n hn t, trivial⟩
  · rw [networkY_zero]
    exact (chainExplicitY_zero n hn).symm

/-! ### 网络的放热率等于 `gChain` -/

lemma chainEnergy_A (n : ℕ) (i : Fin n) : chainEnergy n (chainIndexA i) = eA := by
  unfold chainEnergy chainIndexA
  simp

lemma chainEnergy_B (n : ℕ) (i : Fin n) : chainEnergy n (chainIndexB i) = eB n := by
  unfold chainEnergy chainIndexB
  have h1 : ¬ (n + i.val < n) := by omega
  have h2 : n + i.val < 2*n := by omega
  simp [h1, h2]

lemma chainEnergy_C (n : ℕ) : chainEnergy n (chainIndexC n) = 0 := by
  unfold chainEnergy chainIndexC
  have h1 : ¬ (2*n < n) := by omega
  have h2 : ¬ (2*n < 2*n) := by omega
  simp [h1, h2]

lemma chainHeatCoeff_A (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (∑ j : Fin (2*n+1), chainRate n (chainIndexA i) j *
      (chainEnergy n (chainIndexA i) - chainEnergy n j)) =
      (1 / twoStepTime n i.val) * (eA - eB n) := by
  rw [Finset.sum_eq_single (chainIndexB i)]
  · rw [chainRate_from_A n i (chainIndexB i), if_pos rfl, chainEnergy_A, chainEnergy_B]
  · intro j _ hj
    rw [chainRate_from_A n i j, if_neg hj, zero_mul]
  · intro h
    simp at h

lemma chainHeatCoeff_B (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (∑ j : Fin (2*n+1), chainRate n (chainIndexB i) j *
      (chainEnergy n (chainIndexB i) - chainEnergy n j)) =
      (1 / twoStepTime n i.val) * (eB n - 0) := by
  rw [Finset.sum_eq_single (chainIndexC n)]
  · rw [chainRate_from_B n i (chainIndexC n), if_pos rfl, chainEnergy_B, chainEnergy_C]
  · intro j _ hj
    rw [chainRate_from_B n i j, if_neg hj, zero_mul]
  · intro h
    simp at h

lemma chainHeatCoeff_C (n : ℕ) :
    (∑ j : Fin (2*n+1), chainRate n (chainIndexC n) j *
      (chainEnergy n (chainIndexC n) - chainEnergy n j)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [chainRate_from_C n j, zero_mul]

lemma heatRate_chain_eq_chainYA_YB (n : ℕ) (hn : 0 < n) (i : Fin n) (t : ℝ) :
    (eA - eB n) * (1 / twoStepTime n i.val) * chainYA n i t +
        eB n * (1 / twoStepTime n i.val) * chainYB n i t =
      chainTerm n i.val t := by
  have h := heatRate_chain (n := n) (i := i.val) hn i.isLt t
  have hR : (delta n + 80 * t / twoStepTime n i.val) *
        Real.exp (-t / twoStepTime n i.val) = chainTerm n i.val t := by
    unfold chainTerm
    ring
  rw [← hR]
  simpa [chainYA, chainYB, weight, kRate, chainTerm] using h

lemma chainNetwork_heat_eq_gChain (n : ℕ) (hn : 0 < n) :
    networkG (chainNetwork n hn) = gChain n := by
  funext t
  rw [networkG_apply]
  unfold networkHeat
  change (∑ k : Fin (2*n+1),
    (∑ j : Fin (2*n+1), chainRate n k j * (chainEnergy n k - chainEnergy n j)) *
      networkY (chainNetwork n hn) t k) = gChain n t
  rw [networkY_eq_chainExplicitY n hn]
  rw [sum_fin_two_n_add_one n (fun k =>
    (∑ j : Fin (2*n+1), chainRate n k j * (chainEnergy n k - chainEnergy n j)) *
      chainExplicitY n t k)]
  have hA : (∑ i : Fin n,
      (∑ j : Fin (2*n+1), chainRate n (chainIndexA i) j *
        (chainEnergy n (chainIndexA i) - chainEnergy n j)) *
          chainExplicitY n t (chainIndexA i)) =
      ∑ i : Fin n, (eA - eB n) * (1 / twoStepTime n i.val) * chainYA n i t := by
    apply Finset.sum_congr rfl
    intro i _
    rw [chainHeatCoeff_A n hn i, chainExplicitY_value_A n t i]
    ring
  have hB : (∑ i : Fin n,
      (∑ j : Fin (2*n+1), chainRate n (chainIndexB i) j *
        (chainEnergy n (chainIndexB i) - chainEnergy n j)) *
          chainExplicitY n t (chainIndexB i)) =
      ∑ i : Fin n, eB n * (1 / twoStepTime n i.val) * chainYB n i t := by
    apply Finset.sum_congr rfl
    intro i _
    rw [chainHeatCoeff_B n hn i, chainExplicitY_value_B n t i]
    ring
  have hC : (∑ j : Fin (2*n+1), chainRate n (chainIndexC n) j *
      (chainEnergy n (chainIndexC n) - chainEnergy n j)) *
        chainExplicitY n t (chainIndexC n) = 0 := by
    rw [chainHeatCoeff_C n, zero_mul]
  rw [hA, hB, hC, add_zero]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin n,
      (eA - eB n) * (1 / twoStepTime n i.val) * chainYA n i t +
          eB n * (1 / twoStepTime n i.val) * chainYB n i t =
        chainTerm n i.val t :=
    fun i => heatRate_chain_eq_chainYA_YB n hn i t
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  unfold gChain
  rw [← Fin.sum_univ_eq_sum_range (fun i => chainTerm n i t) n]

/-! ## 时间规范化：把 `PressureCurve` 的区间 `[0,T]` 归一化为 `[0,1]` -/

/-- 把临界点穿插排列成的 `2n+2` 个断点；在 `2n+1` 之后线性延拓以便整体严格递增。 -/
def breakTime {n : ℕ} (D : ExtremumData n) (T : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k < 2*n+1 then
    if k % 2 = 1 then upperCritical D (k / 2) else lowerCritical D (k / 2 - 1)
  else T + (k - (2*n+1) : ℝ)

lemma breakTime_zero {n : ℕ} (D : ExtremumData n) (T : ℝ) :
    breakTime D T 0 = 0 := by
  simp [breakTime]

lemma breakTime_last {n : ℕ} (D : ExtremumData n) (T : ℝ) :
    breakTime D T (2*n+1) = T := by
  unfold breakTime
  rw [if_neg (by omega : (2*n+1) ≠ 0), if_neg (by omega : ¬ (2*n+1 < 2*n+1))]
  simp

lemma breakTime_odd {n : ℕ} (D : ExtremumData n) (T : ℝ) {i : ℕ} (hi : i < n) :
    breakTime D T (2*i+1) = upperCritical D i := by
  unfold breakTime
  rw [if_neg (by omega : 2*i+1 ≠ 0), if_pos (by omega : 2*i+1 < 2*n+1),
    if_pos (by omega : (2*i+1) % 2 = 1), show (2*i+1)/2 = i by omega]

lemma breakTime_even {n : ℕ} (D : ExtremumData n) (T : ℝ) {i : ℕ} (hi : i < n) :
    breakTime D T (2*i+2) = lowerCritical D i := by
  unfold breakTime
  rw [if_neg (by omega : 2*i+2 ≠ 0), if_pos (by omega : 2*i+2 < 2*n+1),
    if_neg (by omega : ¬ ((2*i+2) % 2 = 1)), show (2*i+2)/2 - 1 = i by omega]

lemma pressureCurve_T_pos {n : ℕ} (D : ExtremumData n) {T : ℝ} (Q : PressureCurve D T) :
    0 < T := by
  have hlast : n - 1 < n := by have := D.hn; omega
  have ht := twoStepTime_pos D.hn hlast
  have h := Q.T_gt
  linarith

lemma breakTime_strictMono {n : ℕ} (D : ExtremumData n) {T : ℝ} (Q : PressureCurve D T) :
    StrictMono (breakTime D T) := by
  apply strictMono_nat_of_lt_succ
  intro k
  by_cases h0 : k = 0
  · subst k
    rw [breakTime_zero, show 0+1 = 2*0+1 by omega, breakTime_odd D T D.hn]
    exact upperCritical_pos D D.hn
  · by_cases hk2n : k = 2*n
    · subst k
      have hlast : n - 1 < n := by have := D.hn; omega
      have hlt : lowerCritical D (n-1) < T :=
        lt_trans (lowerCritical_mem D hlast).1.2 Q.T_gt
      rw [show 2*n = 2*(n-1)+2 by omega, breakTime_even D T hlast,
        show 2*(n-1)+2+1 = 2*n+1 by omega, breakTime_last D T]
      exact hlt
    · by_cases hklt : k < 2*n
      · rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
        · let i := k/2 - 1
          let j := k/2
          have hk_eq : k = 2*i+2 := by dsimp [i]; omega
          have hkp1 : k+1 = 2*j+1 := by dsimp [j]; omega
          have hi : i < n := by dsimp [i]; omega
          have hj : j < n := by dsimp [j]; omega
          have hij : i < j := by dsimp [i, j]; omega
          have hL : breakTime D T k = lowerCritical D i := by
            rw [hk_eq, breakTime_even D T hi]
          have hR : breakTime D T (k+1) = upperCritical D j := by
            rw [hkp1, breakTime_odd D T hj]
          rw [hL, hR]
          exact lowerCritical_lt_upperCritical_of_lt D hij hj
        · let j := k/2
          have hk_eq : k = 2*j+1 := by dsimp [j]; omega
          have hkp1 : k+1 = 2*j+2 := by dsimp [j]; omega
          have hj : j < n := by dsimp [j]; omega
          have hL : breakTime D T k = upperCritical D j := by
            rw [hk_eq, breakTime_odd D T hj]
          have hR : breakTime D T (k+1) = lowerCritical D j := by
            rw [hkp1, breakTime_even D T hj]
          rw [hL, hR]
          exact upperCritical_lt_lowerCritical D hj
      · have hkge : 2*n+1 ≤ k := by omega
        have h1 : breakTime D T k = T + (k - (2*n+1) : ℝ) := by
          unfold breakTime
          rw [if_neg h0, if_neg (by omega : ¬ k < 2*n+1)]
        have h2 : breakTime D T (k+1) = T + ((k+1) - (2*n+1) : ℝ) := by
          unfold breakTime
          rw [if_neg (by omega : k+1 ≠ 0), if_neg (by omega : ¬ k+1 < 2*n+1)]
          push_cast
          ring
        rw [h1, h2]
        have hgapR : (k : ℝ) - (2*n+1 : ℝ) < (k+1 : ℝ) - (2*n+1 : ℝ) := by
          have hk : (k : ℝ) < (k+1 : ℝ) := by exact_mod_cast Nat.lt_succ_self k
          linarith
        linarith

def normalizedBreakTime {n : ℕ} (D : ExtremumData n) (T : ℝ) (k : ℕ) : ℝ :=
  breakTime D T k / T

def normalizedPressure {n : ℕ} {D : ExtremumData n} {T : ℝ}
    (Q : PressureCurve D T) : ℝ → ℝ :=
  fun s => Q.P (s * T)

lemma normalizedBreakTime_strictMono {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    StrictMono (normalizedBreakTime D T) := by
  intro a b hab
  exact div_lt_div_of_pos_right (breakTime_strictMono D Q hab) (pressureCurve_T_pos D Q)

lemma normalizedBreakTime_zero {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    normalizedBreakTime D T 0 = 0 := by
  simp [normalizedBreakTime, breakTime_zero]

lemma normalizedBreakTime_last {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    normalizedBreakTime D T (2*n+1) = 1 := by
  unfold normalizedBreakTime
  rw [breakTime_last]
  exact div_self (ne_of_gt (pressureCurve_T_pos D Q))

lemma normalizedPressure_continuousOn {n : ℕ} {D : ExtremumData n} {T : ℝ}
    (Q : PressureCurve D T) :
    ContinuousOn (normalizedPressure Q) (Icc (0 : ℝ) 1) := by
  have hT := pressureCurve_T_pos D Q
  have hP : ContinuousOn Q.P (Icc (0 : ℝ) T) := by
    intro x hx
    exact (Q.P_deriv x hx).continuousAt.continuousWithinAt
  have hscale : ContinuousOn (fun s : ℝ => s * T) (Icc (0 : ℝ) 1) := by
    fun_prop
  have hmap : MapsTo (fun s : ℝ => s * T) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) T) := by
    intro s hs
    constructor
    · nlinarith [hs.1, hT]
    · nlinarith [hs.2, hT]
  exact hP.comp hscale hmap

lemma strictMonoOn_comp_mul {f : ℝ → ℝ} {a b T : ℝ} (hT : 0 < T)
    (hf : StrictMonoOn f (Icc a b)) :
    StrictMonoOn (fun s : ℝ => f (s * T)) (Icc (a / T) (b / T)) := by
  intro x hx y hy hxy
  have hx1 : a ≤ x * T := (div_le_iff₀ hT).mp hx.1
  have hx2 : x * T ≤ b := (le_div_iff₀ hT).mp hx.2
  have hy1 : a ≤ y * T := (div_le_iff₀ hT).mp hy.1
  have hy2 : y * T ≤ b := (le_div_iff₀ hT).mp hy.2
  exact hf ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ (mul_lt_mul_of_pos_right hxy hT)

lemma strictAntiOn_comp_mul {f : ℝ → ℝ} {a b T : ℝ} (hT : 0 < T)
    (hf : StrictAntiOn f (Icc a b)) :
    StrictAntiOn (fun s : ℝ => f (s * T)) (Icc (a / T) (b / T)) := by
  intro x hx y hy hxy
  have hx1 : a ≤ x * T := (div_le_iff₀ hT).mp hx.1
  have hx2 : x * T ≤ b := (le_div_iff₀ hT).mp hx.2
  have hy1 : a ≤ y * T := (div_le_iff₀ hT).mp hy.1
  have hy2 : y * T ≤ b := (le_div_iff₀ hT).mp hy.2
  exact hf ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ (mul_lt_mul_of_pos_right hxy hT)

lemma normalizedPressure_strictMonoOn_even {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    ∀ k < 2*n+1, Even k →
      StrictMonoOn (normalizedPressure Q)
        (Icc (normalizedBreakTime D T k) (normalizedBreakTime D T (k+1))) := by
  intro k hk heven
  have hT := pressureCurve_T_pos D Q
  rcases proposition_3_1 D Q with
    ⟨_, _, _, _, _, _, hmono0, _, hmonoNext, hmonoLast⟩
  have hlast : n - 1 < n := by have := D.hn; omega
  by_cases hk0 : k = 0
  · subst k
    have h1 : normalizedBreakTime D T 1 = upperCritical D 0 / T := by
      unfold normalizedBreakTime
      rw [show (1 : ℕ) = 2*0+1 by norm_num, breakTime_odd D T D.hn]
    rw [normalizedBreakTime_zero D Q, h1]
    have hcomp := strictMonoOn_comp_mul (f := Q.P) hT hmono0
    change StrictMonoOn (fun s : ℝ => Q.P (s * T)) (Icc 0 (upperCritical D 0 / T))
    simpa using hcomp
  · by_cases hk2n : k = 2*n
    · subst k
      have h1 : normalizedBreakTime D T (2*n) = lowerCritical D (n-1) / T := by
        unfold normalizedBreakTime
        rw [show 2*n = 2*(n-1)+2 by omega, breakTime_even D T hlast]
      rw [h1, normalizedBreakTime_last D Q]
      have hcomp := strictMonoOn_comp_mul (f := Q.P) hT hmonoLast
      change StrictMonoOn (fun s : ℝ => Q.P (s * T))
        (Icc (lowerCritical D (n-1) / T) 1)
      simpa [div_self (ne_of_gt hT)] using hcomp
    · have hklt : k < 2*n := by omega
      have hmod : k % 2 = 0 := Nat.even_iff.mp heven
      let i := k/2 - 1
      have hk_eq : k = 2*i+2 := by dsimp [i]; omega
      have hkp1 : k+1 = 2*(i+1)+1 := by dsimp [i]; omega
      have hi : i < n := by dsimp [i]; omega
      have hi' : i + 1 < n := by dsimp [i]; omega
      have h1 : normalizedBreakTime D T k = lowerCritical D i / T := by
        unfold normalizedBreakTime
        rw [hk_eq, breakTime_even D T hi]
      have h2 : normalizedBreakTime D T (k+1) = upperCritical D (i+1) / T := by
        unfold normalizedBreakTime
        rw [hkp1, breakTime_odd D T hi']
      rw [h1, h2]
      have hcomp := strictMonoOn_comp_mul (f := Q.P) hT (hmonoNext i hi')
      change StrictMonoOn (fun s : ℝ => Q.P (s * T))
        (Icc (lowerCritical D i / T) (upperCritical D (i+1) / T))
      exact hcomp

lemma normalizedPressure_strictAntiOn_odd {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    ∀ k < 2*n+1, Odd k →
      StrictAntiOn (normalizedPressure Q)
        (Icc (normalizedBreakTime D T k) (normalizedBreakTime D T (k+1))) := by
  intro k hk hodd
  have hT := pressureCurve_T_pos D Q
  rcases proposition_3_1 D Q with
    ⟨_, _, _, _, _, _, _, hanti, _, _⟩
  have hmod : k % 2 = 1 := Nat.odd_iff.mp hodd
  let i := k/2
  have hk_eq : k = 2*i+1 := by dsimp [i]; omega
  have hkp1 : k+1 = 2*i+2 := by dsimp [i]; omega
  have hi : i < n := by dsimp [i]; omega
  have h1 : normalizedBreakTime D T k = upperCritical D i / T := by
    unfold normalizedBreakTime
    rw [hk_eq, breakTime_odd D T hi]
  have h2 : normalizedBreakTime D T (k+1) = lowerCritical D i / T := by
    unfold normalizedBreakTime
    rw [hkp1, breakTime_even D T hi]
  rw [h1, h2]
  have hcomp := strictAntiOn_comp_mul (f := Q.P) hT (hanti i hi)
  change StrictAntiOn (fun s : ℝ => Q.P (s * T))
    (Icc (upperCritical D i / T) (lowerCritical D i / T))
  exact hcomp

lemma normalizedPressure_zero {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    normalizedPressure Q (normalizedBreakTime D T 0) = Q.P 0 := by
  simp [normalizedPressure, normalizedBreakTime_zero D Q]

lemma normalizedPressure_last {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) :
    normalizedPressure Q (normalizedBreakTime D T (2*n+1)) = Q.P T := by
  simp [normalizedPressure, normalizedBreakTime_last D Q]

lemma normalizedPressure_breakTime_odd {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {i : ℕ} (hi : i < n) :
    normalizedPressure Q (normalizedBreakTime D T (2*i+1)) =
      Q.P (upperCritical D i) := by
  unfold normalizedPressure normalizedBreakTime
  rw [breakTime_odd D T hi]
  field_simp [ne_of_gt (pressureCurve_T_pos D Q)]

lemma normalizedPressure_breakTime_even {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {i : ℕ} (hi : i < n) :
    normalizedPressure Q (normalizedBreakTime D T (2*i+2)) =
      Q.P (lowerCritical D i) := by
  unfold normalizedPressure normalizedBreakTime
  rw [breakTime_even D T hi]
  field_simp [ne_of_gt (pressureCurve_T_pos D Q)]

lemma peakValue_normalized {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {i : ℕ} (hi : i < n) :
    peakValue (normalizedPressure Q) (normalizedBreakTime D T) i =
      Q.P (upperCritical D i) := by
  simp [peakValue, normalizedPressure_breakTime_odd D Q hi]

lemma valleyValue_normalized {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T) {i : ℕ} (hi : i < n) :
    valleyValue (normalizedPressure Q) (normalizedBreakTime D T) i =
      Q.P (lowerCritical D i) := by
  simp [valleyValue, normalizedPressure_breakTime_even D Q hi]

lemma extremumOrder_normalized {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    (hPf_gt : 26 * twoStepTime n (n - 1) < Q.P 0)
    (hPT_gt : Q.P (upperCritical D (n - 1)) < Q.P T) :
    ExtremumOrder n (normalizedPressure Q) (normalizedBreakTime D T) := by
  have h32 := lemma_3_2 D Q ha_lo ha_hi
  have hend := lemma_3_2_endpoint_order D Q ha_lo ha_hi hPf_gt hPT_gt
  have hlast : n - 1 < n := by have := D.hn; omega
  have h0peak : Q.P 0 < Q.P (upperCritical D 0) := (h32.2.1 0 D.hn).2
  have hstartEnd : Q.P 0 < Q.P T := by
    by_cases hn1 : n = 1
    · subst n
      have hu : upperCritical D 0 = upperCritical D (1 - 1) := by norm_num
      have hgt : Q.P (upperCritical D (1 - 1)) < Q.P T := hPT_gt
      rw [hu] at hgt
      exact lt_trans h0peak hgt
    · have hlt : Q.P (upperCritical D 0) < Q.P (upperCritical D (n - 1)) :=
        (h32.2.2 0 (n - 1) (by omega) hlast).1
      exact lt_trans h0peak (lt_trans hlt hPT_gt)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [normalizedPressure_zero D Q, normalizedPressure_last D Q]
    exact hstartEnd
  · intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [valleyValue_normalized D Q hi_lt, normalizedPressure_zero D Q]
    exact (h32.2.1 i hi_lt).1
  · intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [peakValue_normalized D Q hi_lt, normalizedPressure_zero D Q]
    exact (h32.2.1 i hi_lt).2
  · have hval : normalizedPressure Q (normalizedBreakTime D T (2*n)) =
        Q.P (lowerCritical D (n - 1)) := by
      rw [show 2*n = 2*(n-1)+2 by omega]
      exact normalizedPressure_breakTime_even D Q hlast
    rw [hval]
    exact hend.1
  · intro i j hi hj hij
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [valleyValue_normalized D Q hi_lt, valleyValue_normalized D Q hj_lt]
    exact (h32.2.2 i j hij hj_lt).2
  · intro i j hi hj hij
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [peakValue_normalized D Q hi_lt, peakValue_normalized D Q hj_lt]
    exact (h32.2.2 i j hij hj_lt).1
  · intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [peakValue_normalized D Q hi_lt, normalizedPressure_last D Q]
    by_cases hlasti : i = n - 1
    · subst i
      exact hPT_gt
    · have hilt : i < n - 1 := by omega
      have hpeaklt : Q.P (upperCritical D i) < Q.P (upperCritical D (n - 1)) :=
        (h32.2.2 i (n - 1) hilt hlast).1
      exact lt_trans hpeaklt hPT_gt

/-! ## 定理 3.3：解数公式 -/

/-- 论文定理 3.3（压力曲线归一化到 `[0,1]` 的版本）：对任一背压 `p`，
`N(p)` 等于端点区间示性项加各峰谷区间示性项之和。 -/
theorem theorem_3_3 {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    (hPf_gt : 26 * twoStepTime n (n - 1) < Q.P 0)
    (hPT_gt : Q.P (upperCritical D (n - 1)) < Q.P T)
    (p : ℝ) :
    Set.ncard {x ∈ Ioo (0 : ℝ) 1 | normalizedPressure Q x = p} =
      indicator (Q.P 0 < p ∧ p < Q.P T) +
        ∑ i ∈ Finset.range n,
          (indicator (Q.P (lowerCritical D i) < p ∧
              p < Q.P (upperCritical D i)) +
            indicator (Q.P (lowerCritical D i) ≤ p ∧
              p ≤ Q.P (upperCritical D i))) := by
  have hT := pressureCurve_T_pos D Q
  have horder := extremumOrder_normalized D Q ha_lo ha_hi hPf_gt hPT_gt
  have h := rootCount_formula_of_extremumOrder n (normalizedPressure Q)
    (normalizedBreakTime D T) p
    (normalizedBreakTime_strictMono D Q)
    (normalizedBreakTime_zero D Q)
    (normalizedBreakTime_last D Q)
    (normalizedPressure_continuousOn Q)
    (normalizedPressure_strictMonoOn_even D Q)
    (normalizedPressure_strictAntiOn_odd D Q)
    horder
  rw [h, normalizedPressure_zero D Q, normalizedPressure_last D Q]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi_lt : i < n := Finset.mem_range.mp hi
  rw [valleyValue_normalized D Q hi_lt, peakValue_normalized D Q hi_lt]

/-! ### 纯抽象压力曲线形式 -/

/-- 论文定理 3.3 的抽象形式：只假设 `P` 连续、断点严格递增且各分支严格单调，
并由 `ExtremumOrder` 记录峰谷次序。 -/
theorem theorem_3_3_abstract (n : ℕ) (P : ℝ → ℝ) (t : ℕ → ℝ) (p : ℝ)
    (ht : StrictMono t) (ht0 : t 0 = 0) (htN : t (2*n+1) = 1)
    (hcont : ContinuousOn P (Icc (0 : ℝ) 1))
    (heven : ∀ k < 2*n+1, Even k →
      StrictMonoOn P (Icc (t k) (t (k+1))))
    (hodd : ∀ k < 2*n+1, Odd k →
      StrictAntiOn P (Icc (t k) (t (k+1))))
    (horder : ExtremumOrder n P t) :
    Set.ncard {x ∈ Ioo (0 : ℝ) 1 | P x = p} =
      indicator (P (t 0) < p ∧ p < P (t (2*n+1))) +
        ∑ i ∈ Finset.range n,
          (indicator (valleyValue P t i < p ∧ p < peakValue P t i) +
            indicator (valleyValue P t i ≤ p ∧ p ≤ peakValue P t i)) :=
  rootCount_formula_of_extremumOrder n P t p ht ht0 htN hcont heven hodd horder

lemma sum_range_ite_two (n m : ℕ) (hm : m ≤ n) :
    (∑ i ∈ Finset.range n, if m ≤ i then (2 : ℕ) else 0) = 2 * (n - m) := by
  classical
  rw [← Finset.sum_filter]
  have hfilter : Finset.filter (fun i => m ≤ i) (Finset.range n) = Finset.Ico m n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1⟩
  rw [hfilter]
  simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  ring

lemma rootCount_even_of_cutoff {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    (hPf_gt : 26 * twoStepTime n (n - 1) < Q.P 0)
    (hPT_gt : Q.P (upperCritical D (n - 1)) < Q.P T)
    {m : ℕ} (hm : m ≤ n) {p : ℝ}
    (hp0 : p < Q.P 0)
    (hcut : ∀ i < n, Q.P (lowerCritical D i) < p ↔ m ≤ i)
    (hne : ∀ i < n, Q.P (lowerCritical D i) ≠ p) :
    Set.ncard {x ∈ Ioo (0 : ℝ) 1 | normalizedPressure Q x = p} = 2 * (n - m) := by
  have h32 := lemma_3_2 D Q ha_lo ha_hi
  rw [theorem_3_3 D Q ha_lo ha_hi hPf_gt hPT_gt p]
  have hend0 : indicator (Q.P 0 < p ∧ p < Q.P T) = 0 := by
    have hnot : ¬ (Q.P 0 < p) := not_lt.mpr (le_of_lt hp0)
    simp [indicator, hnot]
  rw [hend0, zero_add]
  have hterm : ∀ i ∈ Finset.range n,
      (indicator (Q.P (lowerCritical D i) < p ∧
          p < Q.P (upperCritical D i)) +
        indicator (Q.P (lowerCritical D i) ≤ p ∧
          p ≤ Q.P (upperCritical D i))) =
      (if Q.P (lowerCritical D i) < p then (2 : ℕ) else 0) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hA : p < Q.P (upperCritical D i) :=
      lt_trans hp0 (h32.2.1 i hi_lt).2
    by_cases h : Q.P (lowerCritical D i) < p
    · have hle : Q.P (lowerCritical D i) ≤ p := le_of_lt h
      have hpA : p ≤ Q.P (upperCritical D i) := le_of_lt hA
      simp [indicator, h, hA, hle, hpA]
    · have hpB : p ≤ Q.P (lowerCritical D i) := le_of_not_gt h
      have hneq : Q.P (lowerCritical D i) ≠ p := hne i hi_lt
      have h1 : ¬ (Q.P (lowerCritical D i) < p ∧
          p < Q.P (upperCritical D i)) := fun hc => h hc.1
      have h2 : ¬ (Q.P (lowerCritical D i) ≤ p ∧
          p ≤ Q.P (upperCritical D i)) := by
        intro hc
        exact hneq (le_antisymm hc.1 hpB)
      simp [indicator, h, h1, h2]
  rw [Finset.sum_congr rfl hterm]
  have hcut_sum :
      (∑ i ∈ Finset.range n, (if Q.P (lowerCritical D i) < p then (2 : ℕ) else 0)) =
        ∑ i ∈ Finset.range n, (if m ≤ i then (2 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have h := hcut i hi_lt
    by_cases hm' : m ≤ i
    · rw [if_pos hm', if_pos (h.mpr hm')]
    · rw [if_neg hm', if_neg (fun hlt => hm' (h.mp hlt))]
  rw [hcut_sum, sum_range_ite_two n m hm]

lemma rootCount_odd_of_cutoff {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    (hPf_gt : 26 * twoStepTime n (n - 1) < Q.P 0)
    (hPT_gt : Q.P (upperCritical D (n - 1)) < Q.P T)
    {m : ℕ} (hm : m ≤ n) {p : ℝ}
    (hp0 : Q.P 0 < p) (hpT : p < Q.P T)
    (hcut : ∀ i < n, p < Q.P (upperCritical D i) ↔ m ≤ i)
    (hne : ∀ i < n, Q.P (upperCritical D i) ≠ p) :
    Set.ncard {x ∈ Ioo (0 : ℝ) 1 | normalizedPressure Q x = p} =
      2 * (n - m) + 1 := by
  have h32 := lemma_3_2 D Q ha_lo ha_hi
  rw [theorem_3_3 D Q ha_lo ha_hi hPf_gt hPT_gt p]
  have hend : indicator (Q.P 0 < p ∧ p < Q.P T) = 1 := by
    simp [indicator, hp0, hpT]
  rw [hend]
  have hterm : ∀ i ∈ Finset.range n,
      (indicator (Q.P (lowerCritical D i) < p ∧
          p < Q.P (upperCritical D i)) +
        indicator (Q.P (lowerCritical D i) ≤ p ∧
          p ≤ Q.P (upperCritical D i))) =
      (if p < Q.P (upperCritical D i) then (2 : ℕ) else 0) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hB : Q.P (lowerCritical D i) < p :=
      lt_trans (h32.2.1 i hi_lt).1 hp0
    by_cases h : p < Q.P (upperCritical D i)
    · have hBle : Q.P (lowerCritical D i) ≤ p := le_of_lt hB
      have hpA : p ≤ Q.P (upperCritical D i) := le_of_lt h
      simp [indicator, hB, h, hBle, hpA]
    · have hAle : Q.P (upperCritical D i) ≤ p := le_of_not_gt h
      have hneq : Q.P (upperCritical D i) ≠ p := hne i hi_lt
      have hAlt : Q.P (upperCritical D i) < p := lt_of_le_of_ne hAle hneq
      have h1 : ¬ (Q.P (lowerCritical D i) < p ∧
          p < Q.P (upperCritical D i)) := fun hc => h hc.2
      have h2 : ¬ (Q.P (lowerCritical D i) ≤ p ∧
          p ≤ Q.P (upperCritical D i)) := by
        intro hc
        exact (not_le.mpr hAlt) hc.2
      simp [indicator, h, h1, h2]
  rw [Finset.sum_congr rfl hterm]
  have hcut_sum :
      (∑ i ∈ Finset.range n, (if p < Q.P (upperCritical D i) then (2 : ℕ) else 0)) =
        ∑ i ∈ Finset.range n, (if m ≤ i then (2 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have h := hcut i hi_lt
    by_cases hm' : m ≤ i
    · rw [if_pos hm', if_pos (h.mpr hm')]
    · rw [if_neg hm', if_neg (fun hlt => hm' (h.mp hlt))]
  rw [hcut_sum, sum_range_ite_two n m hm]
  omega

theorem rootCounts_realized_on_open_intervals {n : ℕ} (D : ExtremumData n) {T : ℝ}
    (Q : PressureCurve D T)
    (ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t)
    (ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ))
    (hPf_gt : 26 * twoStepTime n (n - 1) < Q.P 0)
    (hPT_gt : Q.P (upperCritical D (n - 1)) < Q.P T) :
    ∀ k ∈ Finset.range (2*n+2), ∃ a b : ℝ, a < b ∧
      ∀ p ∈ Ioo a b,
        Set.ncard {x ∈ Ioo (0 : ℝ) 1 | normalizedPressure Q x = p} = k := by
  intro k hk
  have h32 := lemma_3_2 D Q ha_lo ha_hi
  have hend := lemma_3_2_endpoint_order D Q ha_lo ha_hi hPf_gt hPT_gt
  have hlast : n - 1 < n := by have := D.hn; omega
  have hVltP0 : ∀ i < n, Q.P (lowerCritical D i) < Q.P 0 :=
    fun i hi => (h32.2.1 i hi).1
  have hP0ltU : ∀ i < n, Q.P 0 < Q.P (upperCritical D i) :=
    fun i hi => (h32.2.1 i hi).2
  have hVdec : ∀ i j, i < j → j < n →
      Q.P (lowerCritical D j) < Q.P (lowerCritical D i) :=
    fun i j hij hj => (h32.2.2 i j hij hj).2
  have hUinc : ∀ i j, i < j → j < n →
      Q.P (upperCritical D i) < Q.P (upperCritical D j) :=
    fun i j hij hj => (h32.2.2 i j hij hj).1
  have hVpos : 0 < Q.P (lowerCritical D (n-1)) := hend.1
  have hk_le : k ≤ 2*n+1 := by
    have := Finset.mem_range.mp hk
    omega
  by_cases heven : Even k
  · let j := k/2
    have hk_eq : k = 2*j := by
      have := Nat.even_iff.mp heven
      dsimp [j]
      omega
    have hj_le : j ≤ n := by omega
    let m := n - j
    have hm_le : m ≤ n := by omega
    have hk_2 : k = 2 * (n - m) := by omega
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · refine ⟨Q.P (lowerCritical D 0), Q.P 0, hVltP0 0 D.hn, ?_⟩
      intro p hp
      have hp0 : p < Q.P 0 := hp.2
      have hleV : ∀ i < n,
          Q.P (lowerCritical D i) ≤ Q.P (lowerCritical D 0) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst i
          exact le_rfl
        · exact le_of_lt (hVdec 0 i (by omega) hi)
      have hcut : ∀ i < n, Q.P (lowerCritical D i) < p ↔ m ≤ i := by
        intro i hi
        constructor
        · intro _
          omega
        · intro _
          exact lt_of_le_of_lt (hleV i hi) hp.1
      have hne : ∀ i < n, Q.P (lowerCritical D i) ≠ p := by
        intro i hi
        exact ne_of_lt ((hcut i hi).mpr (by omega))
      have hres := rootCount_even_of_cutoff D Q ha_lo ha_hi hPf_gt hPT_gt
        hm_le hp0 hcut hne
      rw [hres, ← hk_2]
    · by_cases hmn : m = n
      · refine ⟨0, Q.P (lowerCritical D (n-1)), hVpos, ?_⟩
        intro p hp
        have hp0 : p < Q.P 0 := lt_trans hp.2 (hVltP0 (n-1) hlast)
        have hleV : ∀ i < n,
            Q.P (lowerCritical D (n-1)) ≤ Q.P (lowerCritical D i) := by
          intro i hi
          by_cases hin : i = n - 1
          · subst i
            exact le_rfl
          · exact le_of_lt (hVdec i (n-1) (by omega) hlast)
        have hcut : ∀ i < n, Q.P (lowerCritical D i) < p ↔ m ≤ i := by
          intro i hi
          constructor
          · intro hlt
            have hpi : p < Q.P (lowerCritical D i) :=
              lt_of_lt_of_le hp.2 (hleV i hi)
            exact (not_lt_of_gt hpi hlt).elim
          · intro hmi
            omega
        have hne : ∀ i < n, Q.P (lowerCritical D i) ≠ p := by
          intro i hi
          have hpi : p < Q.P (lowerCritical D i) :=
            lt_of_lt_of_le hp.2 (hleV i hi)
          exact (ne_of_lt hpi).symm
        have hres := rootCount_even_of_cutoff D Q ha_lo ha_hi hPf_gt hPT_gt
          hm_le hp0 hcut hne
        rw [hres, ← hk_2]
      · have hmlt : m < n := by omega
        have hm1 : m - 1 < n := by omega
        refine ⟨Q.P (lowerCritical D m), Q.P (lowerCritical D (m-1)), ?_, ?_⟩
        · exact hVdec (m-1) m (by omega) hmlt
        · intro p hp
          have hp0 : p < Q.P 0 := lt_trans hp.2 (hVltP0 (m-1) hm1)
          have hle_m : ∀ i < n, m ≤ i →
              Q.P (lowerCritical D i) ≤ Q.P (lowerCritical D m) := by
            intro i hi hmi
            rcases eq_or_lt_of_le hmi with heq | hlt
            · subst i
              exact le_rfl
            · exact le_of_lt (hVdec m i hlt hi)
          have hge_prev : ∀ i < n, i < m →
              Q.P (lowerCritical D (m-1)) ≤ Q.P (lowerCritical D i) := by
            intro i hi him
            by_cases him1 : i = m - 1
            · subst i
              exact le_rfl
            · exact le_of_lt (hVdec i (m-1) (by omega) hm1)
          have hcut : ∀ i < n, Q.P (lowerCritical D i) < p ↔ m ≤ i := by
            intro i hi
            constructor
            · intro hlt
              by_contra hmi
              have hpi : p < Q.P (lowerCritical D i) :=
                lt_of_lt_of_le hp.2 (hge_prev i hi (by omega))
              exact (not_lt_of_gt hpi) hlt
            · intro hmi
              exact lt_of_le_of_lt (hle_m i hi hmi) hp.1
          have hne : ∀ i < n, Q.P (lowerCritical D i) ≠ p := by
            intro i hi
            by_cases hmi : m ≤ i
            · exact ne_of_lt (lt_of_le_of_lt (hle_m i hi hmi) hp.1)
            · have hpi : p < Q.P (lowerCritical D i) :=
                lt_of_lt_of_le hp.2 (hge_prev i hi (by omega))
              exact (ne_of_lt hpi).symm
          have hres := rootCount_even_of_cutoff D Q ha_lo ha_hi hPf_gt hPT_gt
            hm_le hp0 hcut hne
          rw [hres, ← hk_2]
  · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
    let j := k/2
    have hk_eq : k = 2*j+1 := by
      have := Nat.odd_iff.mp hodd
      dsimp [j]
      omega
    have hj_le : j ≤ n := by omega
    let m := n - j
    have hm_le : m ≤ n := by omega
    have hk_2 : k = 2 * (n - m) + 1 := by omega
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · refine ⟨Q.P 0, Q.P (upperCritical D 0), hP0ltU 0 D.hn, ?_⟩
      intro p hp
      have hp0 : Q.P 0 < p := hp.1
      have hleU : ∀ i < n,
          Q.P (upperCritical D 0) ≤ Q.P (upperCritical D i) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst i
          exact le_rfl
        · exact le_of_lt (hUinc 0 i (by omega) hi)
      have h0T : Q.P (upperCritical D 0) < Q.P T := by
        by_cases hn1 : n = 1
        · subst n
          have hu : upperCritical D 0 = upperCritical D (1 - 1) := by norm_num
          simpa [hu] using hPT_gt
        · exact lt_trans (hUinc 0 (n-1) (by omega) hlast) hPT_gt
      have hpT : p < Q.P T := lt_trans hp.2 h0T
      have hcut : ∀ i < n, p < Q.P (upperCritical D i) ↔ m ≤ i := by
        intro i hi
        constructor
        · intro _
          omega
        · intro _
          exact lt_of_lt_of_le hp.2 (hleU i hi)
      have hne : ∀ i < n, Q.P (upperCritical D i) ≠ p := by
        intro i hi
        exact (ne_of_lt ((hcut i hi).mpr (by omega))).symm
      have hres := rootCount_odd_of_cutoff D Q ha_lo ha_hi hPf_gt hPT_gt
        hm_le hp0 hpT hcut hne
      rw [hres, ← hk_2]
    · by_cases hmn : m = n
      · refine ⟨Q.P (upperCritical D (n-1)), Q.P T, hPT_gt, ?_⟩
        intro p hp
        have hle0 : Q.P (upperCritical D 0) ≤ Q.P (upperCritical D (n-1)) := by
          by_cases hn1 : n = 1
          · rw [show n - 1 = 0 by omega]
          · exact le_of_lt (hUinc 0 (n-1) (by omega) hlast)
        have hp0 : Q.P 0 < p := by
          exact lt_trans (lt_of_lt_of_le (hP0ltU 0 D.hn) hle0) hp.1
        have hpT : p < Q.P T := hp.2
        have hleU : ∀ i < n,
            Q.P (upperCritical D i) ≤ Q.P (upperCritical D (n-1)) := by
          intro i hi
          by_cases hin : i = n - 1
          · subst i
            exact le_rfl
          · exact le_of_lt (hUinc i (n-1) (by omega) hlast)
        have hcut : ∀ i < n, p < Q.P (upperCritical D i) ↔ m ≤ i := by
          intro i hi
          constructor
          · intro hlt
            have hUp : Q.P (upperCritical D i) < p :=
              lt_of_le_of_lt (hleU i hi) hp.1
            exact (not_lt_of_gt hUp hlt).elim
          · intro hmi
            omega
        have hne : ∀ i < n, Q.P (upperCritical D i) ≠ p := by
          intro i hi
          have hUp : Q.P (upperCritical D i) < p :=
            lt_of_le_of_lt (hleU i hi) hp.1
          exact ne_of_lt hUp
        have hres := rootCount_odd_of_cutoff D Q ha_lo ha_hi hPf_gt hPT_gt
          hm_le hp0 hpT hcut hne
        rw [hres, ← hk_2]
      · have hmlt : m < n := by omega
        have hm1 : m - 1 < n := by omega
        refine ⟨Q.P (upperCritical D (m-1)), Q.P (upperCritical D m), ?_, ?_⟩
        · exact hUinc (m-1) m (by omega) hmlt
        · intro p hp
          have hle0 : ∀ i < n,
              Q.P (upperCritical D 0) ≤ Q.P (upperCritical D i) := by
            intro i hi
            by_cases hi0 : i = 0
            · subst i
              exact le_rfl
            · exact le_of_lt (hUinc 0 i (by omega) hi)
          have hp0 : Q.P 0 < p := by
            exact lt_trans (lt_of_lt_of_le (hP0ltU 0 D.hn) (hle0 (m-1) hm1)) hp.1
          have hUmLast : Q.P (upperCritical D m) ≤
              Q.P (upperCritical D (n-1)) := by
            by_cases hmn1 : m = n - 1
            · rw [hmn1]
            · exact le_of_lt (hUinc m (n-1) (by omega) hlast)
          have hpT : p < Q.P T :=
            lt_trans (lt_of_lt_of_le hp.2 hUmLast) hPT_gt
          have hle_m : ∀ i < n, m ≤ i →
              Q.P (upperCritical D m) ≤ Q.P (upperCritical D i) := by
            intro i hi hmi
            rcases eq_or_lt_of_le hmi with heq | hlt
            · subst i
              exact le_rfl
            · exact le_of_lt (hUinc m i hlt hi)
          have hle_prev : ∀ i < n, i < m →
              Q.P (upperCritical D i) ≤ Q.P (upperCritical D (m-1)) := by
            intro i hi him
            by_cases him1 : i = m - 1
            · subst i
              exact le_rfl
            · exact le_of_lt (hUinc i (m-1) (by omega) hm1)
          have hcut : ∀ i < n, p < Q.P (upperCritical D i) ↔ m ≤ i := by
            intro i hi
            constructor
            · intro hlt
              by_contra hmi
              have hUp : Q.P (upperCritical D i) < p :=
                lt_of_le_of_lt (hle_prev i hi (by omega)) hp.1
              exact (not_lt_of_gt hUp) hlt
            · intro hmi
              exact lt_of_lt_of_le hp.2 (hle_m i hi hmi)
          have hne : ∀ i < n, Q.P (upperCritical D i) ≠ p := by
            intro i hi
            by_cases hmi : m ≤ i
            · have hpU : p < Q.P (upperCritical D i) :=
                lt_of_lt_of_le hp.2 (hle_m i hi hmi)
              exact (ne_of_lt hpU).symm
            · have hUp : Q.P (upperCritical D i) < p :=
                lt_of_le_of_lt (hle_prev i hi (by omega)) hp.1
              exact ne_of_lt hUp
          have hres := rootCount_odd_of_cutoff D Q ha_lo ha_hi hPf_gt hPT_gt
            hm_le hp0 hpT hcut hne
          rw [hres, ← hk_2]

/-! ## 真实 ODE 实例化接口与定理 1.1 的构造部分 -/

/-- 把真实 ODE / 解析层尚未证明的输入显式打包。

* `D` 封装阈值层 `ExtremumData n`：连续函数 `Γ`、短时 `10<Γ<153/10`、
  全局 `Γ>15/2` 以及每个交点处 `0<Γ̇<90`；
* `T`、`Q` 封装压力层 `PressureCurve D T`：`T>4t_{n-1}`、`a>0` 连续、
  `P'=a(Γ-gChain n)`；
* `ha_lo`、`ha_hi` 是引理 3.2 所需的短时 `237/1000<a<316/1000`；
* `hPf_gt`、`hPT_gt` 是引理 3.2 的端点条件 `p_f>26t_{n-1}` 与 `A_n<P(T)`。

这些字段没有被声称已由真实流体的 ODE 解证明；本结构只是把缺口放在
定理假设中，而不是隐藏在证明里。已有的条件接口见 `Construction/Extrema.lean`、
`Model/ShortTimeBounds.lean`、`Model/SecondVariation.lean`。 -/
structure ActualExtremumInstantiation (n : ℕ) where
  D : ExtremumData n
  T : ℝ
  Q : PressureCurve D T
  ha_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 50), (237 / 1000 : ℝ) < Q.a t
  ha_hi : ∀ t ∈ Icc (0 : ℝ) (1 / 50), Q.a t < (316 / 1000 : ℝ)
  hPf_gt : 26 * twoStepTime n (n - 1) < Q.P 0
  hPT_gt : Q.P (upperCritical D (n - 1)) < Q.P T

/-- **定理 1.1 的构造部分（条件形式）**：对每个 `n>0`，在显式接口
`ActualExtremumInstantiation n` 下，实际网络 `chainNetwork n hn` 的放热率等于
`gChain n`；归一化压力曲线 `normalizedPressure H.Q` 与断点序列
`normalizedBreakTime H.D H.T` 满足 `ExtremumOrder`、各分支严格单调，定理 3.3
的解数公式成立，且背压可在非空开区间上实现 `0,1,…,2n+1` 的每个解数。

`ActualExtremumInstantiation n` 是定理的显式假设，而不是已证的 ODE 实例。 -/
theorem main_theorem_1_1_construction {n : ℕ} (hn : 0 < n)
    (H : ActualExtremumInstantiation n) :
    networkG (chainNetwork n hn) = gChain n ∧
    ContinuousOn (normalizedPressure H.Q) (Icc (0 : ℝ) 1) ∧
    StrictMono (normalizedBreakTime H.D H.T) ∧
    normalizedBreakTime H.D H.T 0 = 0 ∧
    normalizedBreakTime H.D H.T (2*n+1) = 1 ∧
    ExtremumOrder n (normalizedPressure H.Q) (normalizedBreakTime H.D H.T) ∧
    (∀ k < 2*n+1, Even k →
      StrictMonoOn (normalizedPressure H.Q)
        (Icc (normalizedBreakTime H.D H.T k)
          (normalizedBreakTime H.D H.T (k+1)))) ∧
    (∀ k < 2*n+1, Odd k →
      StrictAntiOn (normalizedPressure H.Q)
        (Icc (normalizedBreakTime H.D H.T k)
          (normalizedBreakTime H.D H.T (k+1)))) ∧
    (∀ p : ℝ, Set.ncard {x ∈ Ioo (0 : ℝ) 1 | normalizedPressure H.Q x = p} =
      indicator (H.Q.P 0 < p ∧ p < H.Q.P H.T) +
        ∑ i ∈ Finset.range n,
          (indicator (H.Q.P (lowerCritical H.D i) < p ∧
              p < H.Q.P (upperCritical H.D i)) +
            indicator (H.Q.P (lowerCritical H.D i) ≤ p ∧
              p ≤ H.Q.P (upperCritical H.D i)))) ∧
    (∀ k ∈ Finset.range (2*n+2), ∃ a b : ℝ, a < b ∧
      ∀ p ∈ Ioo a b,
        Set.ncard {x ∈ Ioo (0 : ℝ) 1 | normalizedPressure H.Q x = p} = k) := by
  refine ⟨chainNetwork_heat_eq_gChain n hn, normalizedPressure_continuousOn H.Q,
    normalizedBreakTime_strictMono H.D H.Q, normalizedBreakTime_zero H.D H.Q,
    normalizedBreakTime_last H.D H.Q,
    extremumOrder_normalized H.D H.Q H.ha_lo H.ha_hi H.hPf_gt H.hPT_gt,
    normalizedPressure_strictMonoOn_even H.D H.Q,
    normalizedPressure_strictAntiOn_odd H.D H.Q, ?_, ?_⟩
  · intro p
    exact theorem_3_3 H.D H.Q H.ha_lo H.ha_hi H.hPf_gt H.hPT_gt p
  · exact rootCounts_realized_on_open_intervals H.D H.Q H.ha_lo H.ha_hi
      H.hPf_gt H.hPT_gt

/-- 定理 1.1 构造部分的显式存在形式。 -/
theorem main_theorem_1_1_construction_exists {n : ℕ} (hn : 0 < n)
    (H : ActualExtremumInstantiation n) :
    ∃ (net : LinearNetwork (2*n+1)) (P : ℝ → ℝ) (t : ℕ → ℝ),
      networkG net = gChain n ∧
      ContinuousOn P (Icc (0 : ℝ) 1) ∧
      StrictMono t ∧ t 0 = 0 ∧ t (2*n+1) = 1 ∧
      ExtremumOrder n P t ∧
      (∀ p : ℝ, Set.ncard {x ∈ Ioo (0 : ℝ) 1 | P x = p} =
        indicator (H.Q.P 0 < p ∧ p < H.Q.P H.T) +
          ∑ i ∈ Finset.range n,
            (indicator (H.Q.P (lowerCritical H.D i) < p ∧
                p < H.Q.P (upperCritical H.D i)) +
              indicator (H.Q.P (lowerCritical H.D i) ≤ p ∧
                p ≤ H.Q.P (upperCritical H.D i)))) ∧
      (∀ k ∈ Finset.range (2*n+2), ∃ a b : ℝ, a < b ∧
        ∀ p ∈ Ioo a b, Set.ncard {x ∈ Ioo (0 : ℝ) 1 | P x = p} = k) := by
  refine ⟨chainNetwork n hn, normalizedPressure H.Q, normalizedBreakTime H.D H.T,
    chainNetwork_heat_eq_gChain n hn, normalizedPressure_continuousOn H.Q,
    normalizedBreakTime_strictMono H.D H.Q, normalizedBreakTime_zero H.D H.Q,
    normalizedBreakTime_last H.D H.Q,
    extremumOrder_normalized H.D H.Q H.ha_lo H.ha_hi H.hPf_gt H.hPT_gt,
    ?_, ?_⟩
  · intro p
    exact theorem_3_3 H.D H.Q H.ha_lo H.ha_hi H.hPf_gt H.hPT_gt p
  · exact rootCounts_realized_on_open_intervals H.D H.Q H.ha_lo H.ha_hi
      H.hPf_gt H.hPT_gt

/-! ## 与深度一结论的并列 -/

/-- 论文中 `𝓜(1)=2` 的部分：在 `DepthOneData`、`DepthOnePressure` 及
`g(t)=16e^{-40t}` 的条件下，存在背压使解数恰为 2。和主定理一样，这仍是
以 ODE 层接口为前提的条件命题，不是对真实流体的无条件验证。 -/
theorem depthOne_two_solutions_conditional {D : DepthOneData} {T : ℝ}
    (Q : DepthOnePressure D T)
    (hg : D.g = fun t : ℝ => 16 * Real.exp (-40 * t)) :
    ∃ p : ℝ, depthOneSolutionCount T Q.P p = 2 :=
  depthOne_example_two_solutions Q hg

end TransonicReaction
