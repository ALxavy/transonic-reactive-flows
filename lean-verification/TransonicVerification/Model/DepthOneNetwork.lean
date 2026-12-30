import TransonicVerification.Model.NetworkBudget
import TransonicVerification.Analysis.DepthOneHeat

set_option maxHeartbeats 1600000

/-!
# 一般深度一反应网络

深度一表示不存在两条正速率反应边组成的路径。每个仍有流出反应的组分
没有流入反应，因而按自身总流出速率作指数衰减；没有流出的组分不放热。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter MeasureTheory
open scoped BigOperators Interval Topology

/-- 不存在长度为二的正速率反应路径。 -/
def IsDepthOneNetwork {N : ℕ} (net : LinearNetwork N) : Prop :=
  ∀ i j k, net.rate i j * net.rate j k = 0

/-- 从正入口组分出发不存在长度为二的正速率路径；不可达支路不受限制。 -/
def IsInletDepthOneNetwork {N : ℕ} (net : LinearNetwork N) : Prop :=
  ∀ i j k, net.inlet i * net.rate i j * net.rate j k = 0

theorem IsDepthOneNetwork.inlet {N : ℕ} {net : LinearNetwork N}
    (hdepth : IsDepthOneNetwork net) : IsInletDepthOneNetwork net := by
  intro i j k
  rw [mul_assoc, hdepth i j k, mul_zero]

def depthOneNetworkWeight {N : ℕ} (net : LinearNetwork N) (i : Fin N) : ℝ :=
  net.inlet i * (∑ j, net.rate i j * (net.energy i - net.energy j)) /
    networkOutRate net i

theorem networkOutRate_nonneg {N : ℕ} (net : LinearNetwork N) (i : Fin N) :
    0 ≤ networkOutRate net i :=
  Finset.sum_nonneg fun j _ => net.rate_nonneg i j

theorem depthOneNetworkWeight_nonneg {N : ℕ} (net : LinearNetwork N) (i : Fin N) :
    0 ≤ depthOneNetworkWeight net i :=
  div_nonneg (mul_nonneg (net.inlet_nonneg i) (heatCoeff_nonneg net i))
    (networkOutRate_nonneg net i)

theorem rate_eq_zero_of_outRate_eq_zero {N : ℕ} (net : LinearNetwork N)
    {i : Fin N} (hzero : networkOutRate net i = 0) (j : Fin N) :
    net.rate i j = 0 := by
  have hle : net.rate i j ≤ networkOutRate net i :=
    Finset.single_le_sum (fun k _ => net.rate_nonneg i k) (Finset.mem_univ j)
  linarith [net.rate_nonneg i j]

private theorem inlet_mul_rate_eq_zero_of_reactive {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) (j i : Fin N)
    (hout : networkOutRate net i ≠ 0) :
    net.inlet j * net.rate j i = 0 := by
  have h : net.inlet j * net.rate j i * networkOutRate net i = 0 := by
    rw [networkOutRate, Finset.mul_sum]
    exact Finset.sum_eq_zero (fun k _ => hdepth j i k)
  exact (mul_eq_zero.mp h).resolve_right hout

/-- 正入口不可达且仍有流出反应的组分在整个线性流中始终为零。 -/
theorem inletDepthOne_unseeded_reactant_zero {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) (i : Fin N)
    (hinlet : net.inlet i = 0) (hout : networkOutRate net i ≠ 0) (t : ℝ) :
    networkY net t i = 0 := by
  let B : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := t • networkL net
  have hB : ∀ y : Fin N → ℝ,
      (∀ j, net.inlet j = 0 → networkOutRate net j ≠ 0 → y j = 0) →
      ∀ j, net.inlet j = 0 → networkOutRate net j ≠ 0 → (B y) j = 0 := by
    intro y hy j hjin hjout
    have hinflow : (∑ k, net.rate k j * y k) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hrate : net.rate k j = 0
      · simp [hrate]
      · have hkin : net.inlet k = 0 :=
          (mul_eq_zero.mp (inlet_mul_rate_eq_zero_of_reactive net hdepth k j hjout)).resolve_right hrate
        have hkout : networkOutRate net k ≠ 0 := by
          intro hz
          exact hrate (rate_eq_zero_of_outRate_eq_zero net hz j)
        rw [hy k hkin hkout, mul_zero]
    change t * networkL net y j = 0
    rw [networkL_apply, hinflow, hy j hjin hjout]
    ring
  have hpow : ∀ n : ℕ, ∀ j, net.inlet j = 0 →
      networkOutRate net j ≠ 0 → ((B ^ n) net.inlet) j = 0 := by
    intro n
    induction n with
    | zero =>
        intro j hjin _
        simpa using hjin
    | succ n ih =>
        intro j hjin hjout
        have h := hB ((B ^ n) net.inlet) ih j hjin hjout
        simpa only [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
  have hsum : HasSum (fun n : ℕ => (↑n.factorial : ℝ)⁻¹ • (B ^ n))
      (NormedSpace.exp B) := NormedSpace.exp_series_hasSum_exp' B
  have happ := (ContinuousLinearMap.apply ℝ (Fin N → ℝ) net.inlet).hasSum hsum
  have hcoord : HasSum (fun n : ℕ => (((↑n.factorial : ℝ)⁻¹ • (B ^ n)) net.inlet) i)
      ((NormedSpace.exp B net.inlet) i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasSum happ
  have hzero : (fun n : ℕ => (((↑n.factorial : ℝ)⁻¹ • (B ^ n)) net.inlet) i) =
      (fun _ : ℕ => (0 : ℝ)) := by
    funext n
    simp [hpow n i hinlet hout]
  rw [hzero] at hcoord
  change (NormedSpace.exp B net.inlet) i = 0
  simpa using hcoord.tsum_eq.symm

theorem inletDepthOne_source_hasDerivAt {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) {i : Fin N}
    (hout : networkOutRate net i ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => networkY net s i)
      (-networkOutRate net i * networkY net t i) t := by
  have hinflow : (∑ j, net.rate j i * networkY net t j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hrate : net.rate j i = 0
    · simp [hrate]
    · have hjin : net.inlet j = 0 :=
        (mul_eq_zero.mp (inlet_mul_rate_eq_zero_of_reactive net hdepth j i hout)).resolve_right hrate
      have hjout : networkOutRate net j ≠ 0 := by
        intro hz
        exact hrate (rate_eq_zero_of_outRate_eq_zero net hz i)
      rw [inletDepthOne_unseeded_reactant_zero net hdepth j hjin hjout t, mul_zero]
  have h := networkY_coord_hasDerivAt net i t
  rw [networkL_apply, hinflow] at h
  simpa using h

theorem depthOne_no_inflow {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) {i : Fin N}
    (hout : networkOutRate net i ≠ 0) (j : Fin N) :
    net.rate j i = 0 := by
  have hprod : net.rate j i * networkOutRate net i = 0 := by
    rw [networkOutRate, Finset.mul_sum]
    exact Finset.sum_eq_zero (fun k _ => hdepth j i k)
  exact (mul_eq_zero.mp hprod).resolve_right hout

theorem depthOne_source_hasDerivAt {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) {i : Fin N}
    (hout : networkOutRate net i ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => networkY net s i)
      (-networkOutRate net i * networkY net t i) t := by
  have h := networkY_coord_hasDerivAt net i t
  have hL : networkL net (networkY net t) i =
      -networkOutRate net i * networkY net t i := by
    rw [networkL_apply]
    simp [depthOne_no_inflow net hdepth hout]
  rw [hL] at h
  exact h

private theorem network_source_eq_exp_of_deriv {N : ℕ} (net : LinearNetwork N)
    {i : Fin N} (hsource : ∀ s, HasDerivAt (fun t => networkY net t i)
      (-networkOutRate net i * networkY net s i) s) (t : ℝ) :
    networkY net t i = net.inlet i * Real.exp (-networkOutRate net i * t) := by
  let k := networkOutRate net i
  let F : ℝ → ℝ := fun s => Real.exp (k * s) * networkY net s i
  have hderiv : ∀ s, HasDerivAt F 0 s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => k * x) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    have hexp := (Real.hasDerivAt_exp (k * s)).comp s hlin
    have hprod := hexp.mul (hsource s)
    convert hprod using 1
    · funext x
      rfl
    · simp only [Function.comp_apply]
      dsimp [k]
      ring
  have hdiff : Differentiable ℝ F := fun s => (hderiv s).differentiableAt
  have hzero : ∀ s, deriv F s = 0 := fun s => (hderiv s).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hzero t 0
  have hF0 : F 0 = net.inlet i := by
    simp [F]
  have hFt : Real.exp (k * t) * networkY net t i = net.inlet i := by
    change F t = net.inlet i
    rw [hconst, hF0]
  have hexp : Real.exp (-k * t) * Real.exp (k * t) = 1 := by
    rw [← Real.exp_add]
    have h : -k * t + k * t = 0 := by ring
    rw [h, Real.exp_zero]
  calc
    networkY net t i =
        (Real.exp (-k * t) * Real.exp (k * t)) * networkY net t i := by
          rw [hexp, one_mul]
    _ = Real.exp (-k * t) * (Real.exp (k * t) * networkY net t i) := by ring
    _ = net.inlet i * Real.exp (-k * t) := by rw [hFt]; ring

theorem inletDepthOne_source_eq_exp {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) {i : Fin N}
    (hout : networkOutRate net i ≠ 0) (t : ℝ) :
    networkY net t i = net.inlet i * Real.exp (-networkOutRate net i * t) :=
  network_source_eq_exp_of_deriv net (inletDepthOne_source_hasDerivAt net hdepth hout) t

theorem depthOne_source_eq_exp {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) {i : Fin N}
    (hout : networkOutRate net i ≠ 0) (t : ℝ) :
    networkY net t i = net.inlet i * Real.exp (-networkOutRate net i * t) :=
  inletDepthOne_source_eq_exp net hdepth.inlet hout t

/-- 按入口可达路径定义的深度一网络仍具有有限指数混合放热率。 -/
theorem inletDepthOne_networkG_eq_sum {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) (t : ℝ) :
    networkG net t =
      ∑ i, depthOneNetworkWeight net i * networkOutRate net i *
        Real.exp (-networkOutRate net i * t) := by
  unfold networkG networkHeat
  apply Finset.sum_congr rfl
  intro i _
  by_cases hout : networkOutRate net i = 0
  · have hrate : ∀ j, net.rate i j = 0 := rate_eq_zero_of_outRate_eq_zero net hout
    simp [hout, hrate]
  · rw [inletDepthOne_source_eq_exp net hdepth hout]
    unfold depthOneNetworkWeight
    field_simp

/-- 深度一网络的放热率具有有限指数混合形式；不要求所有速率非零。 -/
theorem depthOne_networkG_eq_sum {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) (t : ℝ) :
    networkG net t =
      ∑ i, depthOneNetworkWeight net i * networkOutRate net i *
        Real.exp (-networkOutRate net i * t) :=
  inletDepthOne_networkG_eq_sum net hdepth.inlet t

/-- 指数表示对应的累计放热。 -/
def depthOneNetworkCumulative {N : ℕ} (net : LinearNetwork N) (t : ℝ) : ℝ :=
  ∑ i, depthOneNetworkWeight net i *
    (1 - Real.exp (-networkOutRate net i * t))

theorem inletDepthOneNetworkCumulative_hasDerivAt {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) (t : ℝ) :
    HasDerivAt (depthOneNetworkCumulative net) (networkG net t) t := by
  rw [inletDepthOne_networkG_eq_sum net hdepth]
  unfold depthOneNetworkCumulative
  apply HasDerivAt.fun_sum
  intro i _
  have hlin : HasDerivAt (fun x : ℝ => -networkOutRate net i * x)
      (-networkOutRate net i) t := by
    simpa using (hasDerivAt_id t).const_mul (-networkOutRate net i)
  have hexp := (Real.hasDerivAt_exp (-networkOutRate net i * t)).comp t hlin
  have h := ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul
    (depthOneNetworkWeight net i)
  convert h using 1
  · funext x
    simp only [Pi.sub_apply, Function.comp_apply]
  · ring

theorem depthOneNetworkCumulative_hasDerivAt {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) (t : ℝ) :
    HasDerivAt (depthOneNetworkCumulative net) (networkG net t) t :=
  inletDepthOneNetworkCumulative_hasDerivAt net hdepth.inlet t

theorem inletDepthOneNetworkCumulative_eq_Q {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) (t : ℝ) :
    Qfun (networkG net) t = depthOneNetworkCumulative net t := by
  have hint : IntervalIntegrable (networkG net) volume 0 t :=
    (networkG_continuous net).intervalIntegrable 0 t
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (depthOneNetworkCumulative net) (networkG net x) x :=
    fun x _ => inletDepthOneNetworkCumulative_hasDerivAt net hdepth x
  have h0 : depthOneNetworkCumulative net 0 = 0 := by
    simp [depthOneNetworkCumulative]
  simpa [Qfun, h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

theorem depthOneNetworkCumulative_eq_Q {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) (t : ℝ) :
    Qfun (networkG net) t = depthOneNetworkCumulative net t :=
  inletDepthOneNetworkCumulative_eq_Q net hdepth.inlet t

theorem depthOneNetworkCumulative_tendsto {N : ℕ} (net : LinearNetwork N) :
    Tendsto (depthOneNetworkCumulative net) atTop
      (𝓝 (∑ i, depthOneNetworkWeight net i)) := by
  have hterm : ∀ i : Fin N,
      Tendsto (fun t : ℝ => depthOneNetworkWeight net i *
        (1 - Real.exp (-networkOutRate net i * t))) atTop
          (𝓝 (depthOneNetworkWeight net i)) := by
    intro i
    by_cases hz : networkOutRate net i = 0
    · simp [depthOneNetworkWeight, hz]
    · have hpos : 0 < networkOutRate net i :=
        lt_of_le_of_ne (networkOutRate_nonneg net i) (Ne.symm hz)
      have hlin : Tendsto (fun t : ℝ => -networkOutRate net i * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
      have hexp : Tendsto (fun t : ℝ => Real.exp (-networkOutRate net i * t))
          atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin
      have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa using ((hone.sub hexp).const_mul (depthOneNetworkWeight net i))
  unfold depthOneNetworkCumulative
  exact tendsto_finsetSum Finset.univ (fun i _ => hterm i)

/-- 指数权重之和恰是网络的长期总放热。 -/
theorem inletDepthOne_networkTotalHeat_eq_sum {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) :
    networkTotalHeat net = ∑ i, depthOneNetworkWeight net i := by
  have hlim := networkCumulative_tendsto_total net
  have heq : Qfun (networkG net) = depthOneNetworkCumulative net :=
    funext (inletDepthOneNetworkCumulative_eq_Q net hdepth)
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim (depthOneNetworkCumulative_tendsto net)

/-- 指数权重之和恰是网络的长期总放热。 -/
theorem depthOne_networkTotalHeat_eq_sum {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) :
    networkTotalHeat net = ∑ i, depthOneNetworkWeight net i :=
  inletDepthOne_networkTotalHeat_eq_sum net hdepth.inlet

/-- 将入口可达深度一网络转换为对应的有限指数混合。 -/
def inletDepthOneMixtureOfNetwork {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) (hbudget : networkTotalHeat net ≤ 2 / 5) :
    DepthOneMixture N where
  heat := depthOneNetworkWeight net
  rate := networkOutRate net
  heat_nonneg := depthOneNetworkWeight_nonneg net
  rate_nonneg := networkOutRate_nonneg net
  total_heat_le := by
    rw [← inletDepthOne_networkTotalHeat_eq_sum net hdepth]
    exact hbudget

theorem inletDepthOneMixtureOfNetwork_heat {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsInletDepthOneNetwork net) (hbudget : networkTotalHeat net ≤ 2 / 5) :
    depthOneHeat (inletDepthOneMixtureOfNetwork net hdepth hbudget) = networkG net := by
  funext t
  exact (inletDepthOne_networkG_eq_sum net hdepth t).symm

/-- 将满足总放热预算的任意深度一网络转换为对应的有限指数混合。 -/
def depthOneMixtureOfNetwork {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) (hbudget : networkTotalHeat net ≤ 2 / 5) :
    DepthOneMixture N where
  heat := depthOneNetworkWeight net
  rate := networkOutRate net
  heat_nonneg := depthOneNetworkWeight_nonneg net
  rate_nonneg := networkOutRate_nonneg net
  total_heat_le := by
    rw [← depthOne_networkTotalHeat_eq_sum net hdepth]
    exact hbudget

theorem depthOneMixtureOfNetwork_heat {N : ℕ} (net : LinearNetwork N)
    (hdepth : IsDepthOneNetwork net) (hbudget : networkTotalHeat net ≤ 2 / 5) :
    depthOneHeat (depthOneMixtureOfNetwork net hdepth hbudget) = networkG net := by
  funext t
  exact (depthOne_networkG_eq_sum net hdepth t).symm

end TransonicReaction
