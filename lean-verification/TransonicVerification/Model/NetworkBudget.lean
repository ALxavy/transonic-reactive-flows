import TransonicVerification.Model.Network
import TransonicVerification.Model.Heat

set_option maxHeartbeats 800000

/-!
# 有限线性反应网络的总放热

对一般有限网络，累计放热等于化学能的下降量。质量守恒、组分非负和有限个
化学能值保证累计放热有上界。因此可将论文中的 `Q(∞)` 定义为累计放热的
上确界，并证明它确实是时间趋于无穷时的极限。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter MeasureTheory
open scoped BigOperators Interval Topology

/-- 完全点火状态的质量加权化学能。 -/
def networkChemicalEnergy {N : ℕ} (net : LinearNetwork N) (t : ℝ) : ℝ :=
  ∑ i, net.energy i * networkY net t i

@[simp] theorem networkChemicalEnergy_zero {N : ℕ} (net : LinearNetwork N) :
    networkChemicalEnergy net 0 = ∑ i, net.energy i * net.inlet i := by
  simp [networkChemicalEnergy]

theorem networkChemicalEnergy_hasDerivAt {N : ℕ} (net : LinearNetwork N) (t : ℝ) :
    HasDerivAt (networkChemicalEnergy net) (-networkG net t) t := by
  have h := energy_hasDerivAt net t
  rw [energy_mul_networkL_eq_neg_heat] at h
  exact h

/-- 累计放热等于初始化学能减去当前化学能。 -/
theorem integral_networkG_eq_energy_drop {N : ℕ} (net : LinearNetwork N) (t : ℝ) :
    (∫ x in (0 : ℝ)..t, networkG net x) =
      networkChemicalEnergy net 0 - networkChemicalEnergy net t := by
  have hint : IntervalIntegrable (networkG net) volume 0 t :=
    (networkG_continuous net).intervalIntegrable 0 t
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt
        (fun s => networkChemicalEnergy net 0 - networkChemicalEnergy net s)
        (networkG net x) x := by
    intro x _
    have h := (hasDerivAt_const x (networkChemicalEnergy net 0)).sub
      (networkChemicalEnergy_hasDerivAt net x)
    convert h using 1
    simp only [zero_sub, neg_neg]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- 质量加权化学能不低于所有组分化学能的共同下界。 -/
theorem networkChemicalEnergy_ge {N : ℕ} (net : LinearNetwork N) {lo t : ℝ}
    (hlo : ∀ i, lo ≤ net.energy i) (ht : 0 ≤ t) :
    lo ≤ networkChemicalEnergy net t := by
  have hmass : (∑ i, lo * networkY net t i) = lo := by
    rw [← Finset.mul_sum, networkY_sum_eq_one, mul_one]
  rw [← hmass]
  unfold networkChemicalEnergy
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hlo i) (networkY_nonneg net ht i)

/-- 非负时间上的累计放热值域。 -/
def networkHeatRange {N : ℕ} (net : LinearNetwork N) : Set ℝ :=
  {q | ∃ t : ℝ, 0 ≤ t ∧ q = Qfun (networkG net) t}

theorem networkHeatRange_nonempty {N : ℕ} (net : LinearNetwork N) :
    (networkHeatRange net).Nonempty := by
  refine ⟨0, 0, le_rfl, ?_⟩
  simp

theorem networkHeatRange_bddAbove {N : ℕ} (net : LinearNetwork N) :
    BddAbove (networkHeatRange net) := by
  obtain ⟨lo, hlo⟩ := (Set.finite_range net.energy).bddBelow
  have hlo' : ∀ i, lo ≤ net.energy i := fun i => hlo ⟨i, rfl⟩
  refine ⟨networkChemicalEnergy net 0 - lo, ?_⟩
  rintro q ⟨t, ht, rfl⟩
  rw [Qfun, integral_networkG_eq_energy_drop]
  linarith [networkChemicalEnergy_ge net hlo' ht]

/-- 论文中的总放热 `Q(∞)`。 -/
def networkTotalHeat {N : ℕ} (net : LinearNetwork N) : ℝ :=
  sSup (networkHeatRange net)

theorem networkCumulative_le_total {N : ℕ} (net : LinearNetwork N) {t : ℝ}
    (ht : 0 ≤ t) :
    Qfun (networkG net) t ≤ networkTotalHeat net := by
  exact le_csSup (networkHeatRange_bddAbove net) ⟨t, ht, rfl⟩

theorem networkCumulative_monotoneOn {N : ℕ} (net : LinearNetwork N) :
    MonotoneOn (Qfun (networkG net)) (Ici 0) := by
  intro s hs t _ hst
  have h0s : IntervalIntegrable (networkG net) volume 0 s :=
    (networkG_continuous net).intervalIntegrable 0 s
  have hst' : IntervalIntegrable (networkG net) volume s t :=
    (networkG_continuous net).intervalIntegrable s t
  have hnonneg : 0 ≤ ∫ x in s..t, networkG net x :=
    intervalIntegral.integral_nonneg hst
      (fun x hx => networkG_nonneg net (le_trans hs hx.1))
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0s hst'
  change (∫ x in (0 : ℝ)..s, networkG net x) ≤
    (∫ x in (0 : ℝ)..t, networkG net x)
  linarith

/-- 上确界与真实的长期累计放热极限一致。 -/
theorem networkCumulative_tendsto_total {N : ℕ} (net : LinearNetwork N) :
    Tendsto (Qfun (networkG net)) atTop (𝓝 (networkTotalHeat net)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨q, ⟨t, ht, rfl⟩, hyq⟩ :=
      exists_lt_of_lt_csSup (networkHeatRange_nonempty net) hy
    filter_upwards [eventually_ge_atTop t] with s hts
    exact lt_of_lt_of_le hyq
      (networkCumulative_monotoneOn net ht (le_trans ht hts) hts)
  · intro y hy
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact lt_of_le_of_lt (networkCumulative_le_total net ht) hy

/-- 一般有限网络满足流动热预算，当且仅当论文的总放热不超过 `2/5`。 -/
theorem networkG_heatBudget_iff {N : ℕ} (net : LinearNetwork N) :
    HeatBudget (networkG net) ↔ networkTotalHeat net ≤ 2 / 5 := by
  constructor
  · intro hg
    apply csSup_le (networkHeatRange_nonempty net)
    rintro q ⟨t, ht, rfl⟩
    exact hg.2.2 t ht
  · intro htotal
    refine ⟨(networkG_continuous net).continuousOn, ?_, ?_⟩
    · intro t ht
      exact networkG_nonneg net ht
    · intro t ht
      exact le_trans (networkCumulative_le_total net ht) htotal

/-- 用初始化学能和组分化学能下界验证总放热预算的充分条件。 -/
theorem networkG_heatBudget_of_energy_floor {N : ℕ} (net : LinearNetwork N)
    {lo : ℝ} (hlo : ∀ i, lo ≤ net.energy i)
    (hbudget : networkChemicalEnergy net 0 - lo ≤ 2 / 5) :
    HeatBudget (networkG net) := by
  refine ⟨(networkG_continuous net).continuousOn, ?_, ?_⟩
  · intro t ht
    exact networkG_nonneg net ht
  · intro t ht
    rw [integral_networkG_eq_energy_drop]
    linarith [networkChemicalEnergy_ge net hlo ht]

end TransonicReaction
