import TransonicVerification.Theorems.MainTheorem

set_option maxHeartbeats 1600000

/-!
# 极值计数公式的解数实现

这些纯序论引理只使用峰谷高度次序和计数公式，不要求压力来自某个
`PressureCurve`，因而同样适用于真实出口压力。
-/

noncomputable section

open Set
open scoped BigOperators Classical

namespace TransonicReaction

private lemma count_even_of_cutoff {n : ℕ} (V U : ℕ → ℝ) (P0 PE : ℝ)
    (N : ℝ → ℕ)
    (hcount : ∀ p, N p =
      indicator (P0 < p ∧ p < PE) + ∑ i ∈ Finset.range n,
        (indicator (V i < p ∧ p < U i) + indicator (V i ≤ p ∧ p ≤ U i)))
    (hP0U : ∀ i, i < n → P0 < U i)
    {m : ℕ} (hm : m ≤ n) {p : ℝ}
    (hp0 : p < P0) (hcut : ∀ i < n, V i < p ↔ m ≤ i)
    (hne : ∀ i < n, V i ≠ p) :
    N p = 2 * (n - m) := by
  rw [hcount p]
  have hend0 : indicator (P0 < p ∧ p < PE) = 0 := by
    have hnot : ¬ P0 < p := not_lt.mpr hp0.le
    simp [indicator, hnot]
  rw [hend0, zero_add]
  have hterm : ∀ i ∈ Finset.range n,
      (indicator (V i < p ∧ p < U i) + indicator (V i ≤ p ∧ p ≤ U i)) =
        (if V i < p then (2 : ℕ) else 0) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hA : p < U i := lt_trans hp0 (hP0U i hi')
    by_cases h : V i < p
    · have hle : V i ≤ p := h.le
      have hpA : p ≤ U i := hA.le
      simp [indicator, h, hA, hle, hpA]
    · have hpB : p ≤ V i := le_of_not_gt h
      have hneq := hne i hi'
      have h1 : ¬ (V i < p ∧ p < U i) := fun hc => h hc.1
      have h2 : ¬ (V i ≤ p ∧ p ≤ U i) := by
        intro hc
        exact hneq (le_antisymm hc.1 hpB)
      simp [indicator, h, h1, h2]
  rw [Finset.sum_congr rfl hterm]
  have hcut_sum :
      (∑ i ∈ Finset.range n, (if V i < p then (2 : ℕ) else 0)) =
        ∑ i ∈ Finset.range n, (if m ≤ i then (2 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := hcut i (Finset.mem_range.mp hi)
    by_cases hm' : m ≤ i
    · rw [if_pos hm', if_pos (h.mpr hm')]
    · rw [if_neg hm', if_neg (fun hlt => hm' (h.mp hlt))]
  rw [hcut_sum, sum_range_ite_two n m hm]

private lemma count_odd_of_cutoff {n : ℕ} (V U : ℕ → ℝ) (P0 PE : ℝ)
    (N : ℝ → ℕ)
    (hcount : ∀ p, N p =
      indicator (P0 < p ∧ p < PE) + ∑ i ∈ Finset.range n,
        (indicator (V i < p ∧ p < U i) + indicator (V i ≤ p ∧ p ≤ U i)))
    (hVP0 : ∀ i, i < n → V i < P0)
    {m : ℕ} (hm : m ≤ n) {p : ℝ}
    (hp0 : P0 < p) (hpE : p < PE)
    (hcut : ∀ i < n, p < U i ↔ m ≤ i)
    (hne : ∀ i < n, U i ≠ p) :
    N p = 2 * (n - m) + 1 := by
  rw [hcount p]
  have hend : indicator (P0 < p ∧ p < PE) = 1 := by
    simp [indicator, hp0, hpE]
  rw [hend]
  have hterm : ∀ i ∈ Finset.range n,
      (indicator (V i < p ∧ p < U i) + indicator (V i ≤ p ∧ p ≤ U i)) =
        (if p < U i then (2 : ℕ) else 0) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hB : V i < p := lt_trans (hVP0 i hi') hp0
    by_cases h : p < U i
    · have hBle : V i ≤ p := hB.le
      have hpA : p ≤ U i := h.le
      simp [indicator, hB, h, hBle, hpA]
    · have hAle : U i ≤ p := le_of_not_gt h
      have hneq := hne i hi'
      have hAlt : U i < p := lt_of_le_of_ne hAle hneq
      have h1 : ¬ (V i < p ∧ p < U i) := fun hc => h hc.2
      have h2 : ¬ (V i ≤ p ∧ p ≤ U i) := by
        intro hc
        exact (not_le.mpr hAlt) hc.2
      simp [indicator, h, h1, h2]
  rw [Finset.sum_congr rfl hterm]
  have hcut_sum :
      (∑ i ∈ Finset.range n, (if p < U i then (2 : ℕ) else 0)) =
        ∑ i ∈ Finset.range n, (if m ≤ i then (2 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := hcut i (Finset.mem_range.mp hi)
    by_cases hm' : m ≤ i
    · rw [if_pos hm', if_pos (h.mpr hm')]
    · rw [if_neg hm', if_neg (fun hlt => hm' (h.mp hlt))]
  rw [hcut_sum, sum_range_ite_two n m hm]
  omega

/-- 严格嵌套的正峰谷使 `0, …, 2n+1` 均在正背压开区间上实现。 -/
theorem rootCounts_realized_of_height_order {n : ℕ} (hn : 0 < n)
    (V U : ℕ → ℝ) (P0 PE : ℝ) (N : ℝ → ℕ)
    (hcount : ∀ p, N p =
      indicator (P0 < p ∧ p < PE) + ∑ i ∈ Finset.range n,
        (indicator (V i < p ∧ p < U i) + indicator (V i ≤ p ∧ p ≤ U i)))
    (hVP0 : ∀ i, i < n → V i < P0)
    (hP0U : ∀ i, i < n → P0 < U i)
    (hVdec : ∀ i j, i < j → j < n → V j < V i)
    (hUinc : ∀ i j, i < j → j < n → U i < U j)
    (hVpos : 0 < V (n - 1)) (hUE : U (n - 1) < PE) :
    ∀ k ∈ Finset.range (2*n+2), ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      ∀ p ∈ Ioo a b, N p = k := by
  have hlast : n - 1 < n := by omega
  have hVle : ∀ i j, i ≤ j → j < n → V j ≤ V i := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact (hVdec i j hij hj).le
  have hUle : ∀ i j, i ≤ j → j < n → U i ≤ U j := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact (hUinc i j hij hj).le
  have hVpos' : ∀ i, i < n → 0 < V i := by
    intro i hi
    exact lt_of_lt_of_le hVpos (hVle i (n-1) (by omega) hlast)
  have hP0pos : 0 < P0 := lt_trans (hVpos' 0 hn) (hVP0 0 hn)
  have hUend : ∀ i, i < n → U i < PE := by
    intro i hi
    exact lt_of_le_of_lt (hUle i (n-1) (by omega) hlast) hUE
  intro k hk
  have hk_le : k ≤ 2*n+1 := by
    have := Finset.mem_range.mp hk
    omega
  by_cases heven : Even k
  · let j := k / 2
    have hk_eq : k = 2*j := by
      have := Nat.even_iff.mp heven
      dsimp [j]
      omega
    have hj_le : j ≤ n := by omega
    let m := n - j
    have hm_le : m ≤ n := by omega
    have hk_2 : k = 2 * (n - m) := by omega
    have hinterval : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ P0 ∧
        (∀ i, i < n → m ≤ i → V i ≤ a) ∧
        (∀ i, i < n → i < m → b ≤ V i) := by
      by_cases hm0 : m = 0
      · refine ⟨V 0, P0, (hVpos' 0 hn).le, hVP0 0 hn, le_rfl, ?_, ?_⟩
        · intro i hi _
          exact hVle 0 i (Nat.zero_le i) hi
        · intro i hi him
          omega
      · by_cases hmn : m = n
        · refine ⟨0, V (n-1), le_rfl, hVpos, (hVP0 (n-1) hlast).le, ?_, ?_⟩
          · intro i hi hmi
            omega
          · intro i hi _
            exact hVle i (n-1) (by omega) hlast
        · have hmlt : m < n := by omega
          have hm1 : m - 1 < n := by omega
          refine ⟨V m, V (m-1), (hVpos' m hmlt).le,
            hVdec (m-1) m (by omega) hmlt, (hVP0 (m-1) hm1).le, ?_, ?_⟩
          · intro i hi hmi
            exact hVle m i hmi hi
          · intro i hi him
            exact hVle i (m-1) (by omega) hm1
    obtain ⟨a, b, ha, hab, hb0, hlo, hhi⟩ := hinterval
    refine ⟨a, b, ha, hab, ?_⟩
    intro p hp
    have hp0 : p < P0 := lt_of_lt_of_le hp.2 hb0
    have hcut : ∀ i < n, V i < p ↔ m ≤ i := by
      intro i hi
      by_cases hmi : m ≤ i
      · exact ⟨fun _ => hmi, fun _ => lt_of_le_of_lt (hlo i hi hmi) hp.1⟩
      · have him : i < m := by omega
        have hpV : p < V i := lt_of_lt_of_le hp.2 (hhi i hi him)
        exact ⟨fun h => (not_lt_of_gt hpV h).elim, fun h => (hmi h).elim⟩
    have hne : ∀ i < n, V i ≠ p := by
      intro i hi
      by_cases hmi : m ≤ i
      · exact ne_of_lt (lt_of_le_of_lt (hlo i hi hmi) hp.1)
      · have hpV : p < V i := lt_of_lt_of_le hp.2 (hhi i hi (by omega))
        exact (ne_of_lt hpV).symm
    have hresult := count_even_of_cutoff V U P0 PE N hcount hP0U hm_le hp0 hcut hne
    rw [hresult, ← hk_2]
  · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
    let j := k / 2
    have hk_eq : k = 2*j+1 := by
      have := Nat.odd_iff.mp hodd
      dsimp [j]
      omega
    have hj_le : j ≤ n := by omega
    let m := n - j
    have hm_le : m ≤ n := by omega
    have hk_2 : k = 2 * (n - m) + 1 := by omega
    have hinterval : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ P0 ≤ a ∧ b ≤ PE ∧
        (∀ i, i < n → m ≤ i → b ≤ U i) ∧
        (∀ i, i < n → i < m → U i ≤ a) := by
      by_cases hm0 : m = 0
      · refine ⟨P0, U 0, hP0pos.le, hP0U 0 hn, le_rfl, (hUend 0 hn).le, ?_, ?_⟩
        · intro i hi _
          exact hUle 0 i (Nat.zero_le i) hi
        · intro i hi him
          omega
      · by_cases hmn : m = n
        · have hP0last := hP0U (n-1) hlast
          refine ⟨U (n-1), PE, (lt_trans hP0pos hP0last).le, hUE,
            hP0last.le, le_rfl, ?_, ?_⟩
          · intro i hi hmi
            omega
          · intro i hi _
            exact hUle i (n-1) (by omega) hlast
        · have hmlt : m < n := by omega
          have hm1 : m - 1 < n := by omega
          have hP0prev := hP0U (m-1) hm1
          refine ⟨U (m-1), U m, (lt_trans hP0pos hP0prev).le,
            hUinc (m-1) m (by omega) hmlt, hP0prev.le, (hUend m hmlt).le,
            ?_, ?_⟩
          · intro i hi hmi
            exact hUle m i hmi hi
          · intro i hi him
            exact hUle i (m-1) (by omega) hm1
    obtain ⟨a, b, ha, hab, h0a, hbE, hlo, hhi⟩ := hinterval
    refine ⟨a, b, ha, hab, ?_⟩
    intro p hp
    have hp0 : P0 < p := lt_of_le_of_lt h0a hp.1
    have hpE : p < PE := lt_of_lt_of_le hp.2 hbE
    have hcut : ∀ i < n, p < U i ↔ m ≤ i := by
      intro i hi
      by_cases hmi : m ≤ i
      · exact ⟨fun _ => hmi, fun _ => lt_of_lt_of_le hp.2 (hlo i hi hmi)⟩
      · have him : i < m := by omega
        have hUp : U i < p := lt_of_le_of_lt (hhi i hi him) hp.1
        exact ⟨fun h => (not_lt_of_gt hUp h).elim, fun h => (hmi h).elim⟩
    have hne : ∀ i < n, U i ≠ p := by
      intro i hi
      by_cases hmi : m ≤ i
      · exact (ne_of_lt (lt_of_lt_of_le hp.2 (hlo i hi hmi))).symm
      · exact ne_of_lt (lt_of_le_of_lt (hhi i hi (by omega)) hp.1)
    have hresult := count_odd_of_cutoff V U P0 PE N hcount hVP0 hm_le hp0 hpE hcut hne
    rw [hresult, ← hk_2]

end TransonicReaction
