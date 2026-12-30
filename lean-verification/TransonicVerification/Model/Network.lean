import Mathlib

set_option maxHeartbeats 800000

/-!
# 有限线性一级反应网络与完全点火放热率的实解析性

本模块为论文第 3 章的“有限无环一级反应网络”建立线性模型。解析性证明不需要
无环性，因此这里直接允许任意有限线性反应网络：每个有序对 `i j` 都有非负速率
`rate i j`（对角线恒为零），并保留论文的参数条件（入口质量分数非负且和为一、
化学能差与速率之积非负）。这比论文的无环网络类更宽，故论文中的网络都是本结构
的实例。

状态向量 `y : Fin N → ℝ` 的线性演化算子 `L` 为
`(L y) i = ∑ j, rate j i * y j - (∑ j, rate i j) * y i`，
即质量沿有向边 `i → j` 以速率 `rate i j` 从组分 `i` 流向组分 `j`。
完全点火后的质量分数向量为 `networkY net t = exp (t • L) inlet`。

主要结论：
* `networkY_hasDerivAt`：`networkY` 是线性 ODE `Y' = L Y` 的解；
* `networkY_analyticAt`、`networkY_analytic`：`t ↦ networkY net t` 实解析；
* `networkHeat_analyticAt`、`networkHeat_analytic`：放热率关于 `t` 实解析；
* `networkY_sum_eq_one`：入口质量分数之和为一在演化中守恒；
* `networkHeat_eq_neg_deriv_energy`：`g(t) = -d/dt ∑ i, energy i * Y_i(t)`。
* `networkY_nonneg`：`t ≥ 0` 时每个组分的质量分数非负；
* `networkHeat_nonneg`、`networkG_nonneg`：`t ≥ 0` 时放热率非负。

`HeatBudget` 所需的连续性与非负性已在本模块证明；累计放热上界 `≤ 2/5`
不是一般有限网络的结论，应由论文特定网络另行证明。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

/-- 有限线性反应网络。

`rate i j` 是组分 `i` 到组分 `j` 的一级反应速率；`energy i` 是组分 `i` 的
化学能；`inlet i` 是入口处组分 `i` 的质量分数。`heat_nonneg` 表示沿边放热
（化学能降低）而不是吸热。结构不要求网络无环。 -/
structure LinearNetwork (N : ℕ) where
  rate : Fin N → Fin N → ℝ
  rate_nonneg : ∀ i j, 0 ≤ rate i j
  rate_self : ∀ i, rate i i = 0
  energy : Fin N → ℝ
  inlet : Fin N → ℝ
  inlet_nonneg : ∀ i, 0 ≤ inlet i
  inlet_sum : ∑ i, inlet i = 1
  heat_nonneg : ∀ i j, 0 ≤ rate i j * (energy i - energy j)

variable {N : ℕ}

/-- 组分 `i` 的总流出速率。 -/
def networkOutRate (net : LinearNetwork N) (i : Fin N) : ℝ := ∑ j, net.rate i j

/-- 线性网络在标准基下的系数矩阵（列向量约定）。 -/
def networkMatrix (net : LinearNetwork N) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => net.rate j i - if i = j then networkOutRate net i else 0

/-- 完全点火动力学的线性算子 `L`，视为连续线性映射。 -/
def networkL (net : LinearNetwork N) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (Matrix.mulVecLin (networkMatrix net)).toContinuousLinearMap

/-- 完全点火后的质量分数向量 `Y(t) = exp (t • L) inlet`。 -/
def networkY (net : LinearNetwork N) (t : ℝ) : Fin N → ℝ :=
  NormedSpace.exp (t • networkL net) net.inlet

/-- 完全点火后的瞬时放热率
`g(t) = ∑ i, (∑ j, rate i j * (energy i - energy j)) * Y_i(t)`。 -/
def networkHeat (net : LinearNetwork N) (t : ℝ) : ℝ :=
  ∑ i, (∑ j, net.rate i j * (net.energy i - net.energy j)) * networkY net t i

/-- 论文中的放热率函数 `g : ℝ → ℝ`。 -/
def networkG (net : LinearNetwork N) : ℝ → ℝ := fun t => networkHeat net t

@[simp] theorem networkG_apply (net : LinearNetwork N) (t : ℝ) :
    networkG net t = networkHeat net t := rfl

@[simp] theorem networkY_zero (net : LinearNetwork N) :
    networkY net 0 = net.inlet := by
  simp [networkY]

/-- 系数矩阵对应的线性算子逐分量作用公式。 -/
theorem networkL_apply (net : LinearNetwork N) (y : Fin N → ℝ) (i : Fin N) :
    networkL net y i = (∑ j, net.rate j i * y j) - networkOutRate net i * y i := by
  classical
  simp only [networkL, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    networkMatrix, Matrix.mulVec, dotProduct, networkOutRate]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hij : i ≠ j := fun h => hji h.symm
    simp [hij]
  · intro hi
    simp at hi

/-- 每个组分的放热系数非负。 -/
theorem heatCoeff_nonneg (net : LinearNetwork N) (i : Fin N) :
    0 ≤ ∑ j, net.rate i j * (net.energy i - net.energy j) :=
  Finset.sum_nonneg fun j _ => net.heat_nonneg i j

/-- `Y` 满足线性 ODE `Y' = L Y`。 -/
theorem networkY_hasDerivAt (net : LinearNetwork N) (t : ℝ) :
    HasDerivAt (networkY net) (networkL net (networkY net t)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ)
    (x := networkL net) t
  have h' := h.clm_apply (hasDerivAt_const t net.inlet)
  convert h' using 1
  · ext s
    rfl
  · simp [networkY]

/-- 单个组分的质量分数满足相应坐标的线性 ODE。 -/
theorem networkY_coord_hasDerivAt (net : LinearNetwork N) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s => networkY net s i)
      (networkL net (networkY net t) i) t := by
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt
    (x := networkY net t)
  convert hproj.comp_hasDerivAt t (networkY_hasDerivAt net t) using 1
  · ext s
    rfl
  · rfl

/-- 完全点火质量分数向量关于时间实解析。 -/
theorem networkY_analyticAt (net : LinearNetwork N) (t : ℝ) :
    AnalyticAt ℝ (networkY net) t := by
  have hlin : AnalyticAt ℝ (fun s : ℝ => s • networkL net) t :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (networkL net)).analyticAt t
  have hexp : AnalyticAt ℝ (NormedSpace.exp : ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) →
      ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ))) (t • networkL net) :=
    NormedSpace.exp_analytic (𝕂 := ℝ) (t • networkL net)
  have happ : AnalyticAt ℝ (ContinuousLinearMap.apply ℝ (Fin N → ℝ) net.inlet)
      (NormedSpace.exp (t • networkL net)) :=
    (ContinuousLinearMap.apply ℝ (Fin N → ℝ) net.inlet).analyticAt _
  have hcoord : AnalyticAt ℝ (fun A : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) =>
      NormedSpace.exp A net.inlet) (t • networkL net) := by
    simpa [Function.comp_def] using happ.comp hexp
  exact AnalyticAt.comp (f := fun s : ℝ => s • networkL net) (x := t) hcoord hlin

theorem networkY_analytic (net : LinearNetwork N) :
    AnalyticOn ℝ (networkY net) Set.univ :=
  fun t _ => (networkY_analyticAt net t).analyticWithinAt

/-- 单个组分的质量分数关于时间实解析。 -/
theorem networkY_coord_analyticAt (net : LinearNetwork N) (i : Fin N) (t : ℝ) :
    AnalyticAt ℝ (fun s => networkY net s i) t :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).analyticAt
    (networkY net t)).comp (networkY_analyticAt net t)

/-- 完全点火放热率关于时间实解析。 -/
theorem networkHeat_analyticAt (net : LinearNetwork N) (t : ℝ) :
    AnalyticAt ℝ (networkHeat net) t := by
  classical
  refine Finset.analyticAt_fun_sum (𝕜 := ℝ) (c := t)
    (f := fun i s => (∑ j, net.rate i j * (net.energy i - net.energy j)) *
      networkY net s i) Finset.univ ?_
  intro i _
  exact (analyticAt_const (v := ∑ j, net.rate i j * (net.energy i - net.energy j))).mul
    (networkY_coord_analyticAt net i t)

theorem networkHeat_analytic (net : LinearNetwork N) :
    AnalyticOn ℝ (networkHeat net) Set.univ :=
  fun t _ => (networkHeat_analyticAt net t).analyticWithinAt

theorem networkG_analyticAt (net : LinearNetwork N) (t : ℝ) :
    AnalyticAt ℝ (networkG net) t :=
  networkHeat_analyticAt net t

theorem networkG_analytic (net : LinearNetwork N) :
    AnalyticOn ℝ (networkG net) Set.univ :=
  fun t _ => (networkG_analyticAt net t).analyticWithinAt

/-- 放热率函数连续，足以提供 `HeatBudget` 所需的连续性。 -/
theorem networkG_continuous (net : LinearNetwork N) : Continuous (networkG net) :=
  continuous_iff_continuousAt.mpr fun t => (networkG_analyticAt net t).continuousAt

theorem networkG_continuousOn (net : LinearNetwork N) :
    ContinuousOn (networkG net) (Set.Ici 0) :=
  (networkG_continuous net).continuousOn

/-- 若某时刻各组分的质量分数非负，则该时刻放热率非负。 -/
theorem networkHeat_nonneg_of_nonneg (net : LinearNetwork N) {t : ℝ}
    (hY : ∀ i, 0 ≤ networkY net t i) : 0 ≤ networkHeat net t :=
  Finset.sum_nonneg fun i _ => mul_nonneg (heatCoeff_nonneg net i) (hY i)

/-! ### 质量守恒与能量恒等式 -/

/-- 线性算子 `L` 保持总质量不变：`∑ i, (L y) i = 0`。 -/
theorem sum_networkL_apply (net : LinearNetwork N) (y : Fin N → ℝ) :
    ∑ i, networkL net y i = 0 := by
  simp only [networkL_apply, networkOutRate]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ i, ∑ j, net.rate j i * y j) = ∑ i, (∑ j, net.rate i j) * y i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  rw [h1, sub_self]

/-- 总质量关于时间的导数为零。 -/
theorem networkMass_hasDerivAt (net : LinearNetwork N) (t : ℝ) :
    HasDerivAt (fun s => ∑ i, networkY net s i) 0 t := by
  have h : HasDerivAt (fun s => ∑ i, networkY net s i)
      (∑ i, networkL net (networkY net t) i) t := by
    refine HasDerivAt.fun_sum (u := Finset.univ) ?_
    intro i _
    exact networkY_coord_hasDerivAt net i t
  simpa [sum_networkL_apply net (networkY net t)] using h

/-- 入口质量分数之和为一在完全点火演化中守恒。 -/
theorem networkY_sum_eq_one (net : LinearNetwork N) (t : ℝ) :
    ∑ i, networkY net t i = 1 := by
  have hdiff : Differentiable ℝ (fun s => ∑ i, networkY net s i) := by
    intro s
    exact (networkMass_hasDerivAt net s).differentiableAt
  have hzero : ∀ s, deriv (fun s => ∑ i, networkY net s i) s = 0 := by
    intro s
    simpa using (networkMass_hasDerivAt net s).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hzero t 0
  simpa [networkY_zero, net.inlet_sum] using hconst

/-- 化学能加权和沿线性演化的变化率等于负的放热率（有限和代数恒等式）。 -/
theorem energy_mul_networkL_eq_neg_heat (net : LinearNetwork N) (y : Fin N → ℝ) :
    (∑ i, net.energy i * networkL net y i)
      = - ∑ i, (∑ j, net.rate i j * (net.energy i - net.energy j)) * y i := by
  classical
  have hFirst :
      (∑ i, net.energy i * (∑ j, net.rate j i * y j))
        = ∑ i, ∑ j, net.rate i j * net.energy j * y i := by
    calc
      (∑ i, net.energy i * (∑ j, net.rate j i * y j))
          = ∑ i, ∑ j, net.energy i * net.rate j i * y j := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
      _ = ∑ j, ∑ i, net.energy i * net.rate j i * y j := Finset.sum_comm
      _ = ∑ i, ∑ j, net.rate i j * net.energy j * y i := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              ring
  calc
    (∑ i, net.energy i * networkL net y i)
        = ∑ i, (net.energy i * (∑ j, net.rate j i * y j) -
            net.energy i * (networkOutRate net i * y i)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [networkL_apply, mul_sub]
    _ = (∑ i, net.energy i * (∑ j, net.rate j i * y j)) -
            ∑ i, net.energy i * (networkOutRate net i * y i) := by
              rw [Finset.sum_sub_distrib]
    _ = (∑ i, ∑ j, net.rate i j * net.energy j * y i) -
            ∑ i, net.energy i * (networkOutRate net i * y i) := by rw [hFirst]
    _ = - ∑ i, (∑ j, net.rate i j * (net.energy i - net.energy j)) * y i := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i _
              simp only [networkOutRate]
              have hS1 : (∑ j, net.rate i j * net.energy j * y i)
                  = (∑ j, net.rate i j * net.energy j) * y i := by
                rw [Finset.sum_mul]
              have hS3 : (∑ j, net.rate i j * (net.energy i - net.energy j))
                  = net.energy i * (∑ j, net.rate i j) -
                      (∑ j, net.rate i j * net.energy j) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro j _
                ring
              rw [hS1, hS3, ← neg_mul, neg_sub, sub_mul]
              ring

/-- 化学能加权和关于时间的导数。 -/
theorem energy_hasDerivAt (net : LinearNetwork N) (t : ℝ) :
    HasDerivAt (fun s => ∑ i, net.energy i * networkY net s i)
      (∑ i, net.energy i * networkL net (networkY net t) i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i s => net.energy i * networkY net s i)
    (A' := fun i => net.energy i * networkL net (networkY net t) i)
    (fun i _ => HasDerivAt.const_mul (net.energy i) (networkY_coord_hasDerivAt net i t))
  simpa using h

/-- 放热率等于化学能加权和的负时间导数：
`g(t) = -d/dt ∑ i, energy i * Y_i(t)`。 -/
theorem networkHeat_eq_neg_deriv_energy (net : LinearNetwork N) (t : ℝ) :
    networkHeat net t =
      - deriv (fun s => ∑ i, net.energy i * networkY net s i) t := by
  have hderiv := (energy_hasDerivAt net t).deriv
  have hval := energy_mul_networkL_eq_neg_heat net (networkY net t)
  rw [hderiv, hval, neg_neg]
  rfl

/-! ### 保正性：非负入口和非负非对角速率给出非负解 -/

/-- 连续线性算子保持非负锥：把逐分量非负向量映到逐分量非负向量。 -/
def IsNonnegEnd (S : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) : Prop :=
  ∀ y : Fin N → ℝ, (∀ i, 0 ≤ y i) → ∀ i, 0 ≤ (S y) i

theorem isNonnegEnd_one :
    IsNonnegEnd (1 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) := by
  intro y hy i
  simpa using hy i

theorem IsNonnegEnd.add {S T : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hS : IsNonnegEnd S) (hT : IsNonnegEnd T) : IsNonnegEnd (S + T) := by
  intro y hy i
  simpa using add_nonneg (hS y hy i) (hT y hy i)

theorem IsNonnegEnd.smul {S : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)} (hS : IsNonnegEnd S)
    {c : ℝ} (hc : 0 ≤ c) : IsNonnegEnd (c • S) := by
  intro y hy i
  simpa [smul_eq_mul] using mul_nonneg hc (hS y hy i)

theorem IsNonnegEnd.comp {S T : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hS : IsNonnegEnd S) (hT : IsNonnegEnd T) : IsNonnegEnd (S * T) := by
  intro y hy i
  have hTy := hT y hy
  simpa [ContinuousLinearMap.mul_def] using hS (T y) hTy i

theorem IsNonnegEnd.pow {S : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)} (hS : IsNonnegEnd S)
    (n : ℕ) : IsNonnegEnd (S ^ n) := by
  induction n with
  | zero => simpa using isNonnegEnd_one
  | succ n ih =>
      rw [pow_succ]
      exact ih.comp hS

/-- 全部流出速率之和。 -/
def networkRateSum (net : LinearNetwork N) : ℝ := ∑ k, networkOutRate net k

/-- 平移后的算子 `A = L + C • 1`，其中 `C = ∑ k, out_k`。 -/
def networkShift (net : LinearNetwork N) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  networkL net + networkRateSum net • (1 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))

theorem networkOutRate_le_rateSum (net : LinearNetwork N) (i : Fin N) :
    networkOutRate net i ≤ networkRateSum net :=
  Finset.single_le_sum
    (fun k _ => Finset.sum_nonneg fun j _ => net.rate_nonneg k j) (Finset.mem_univ i)

theorem networkShift_apply (net : LinearNetwork N) (y : Fin N → ℝ) (i : Fin N) :
    networkShift net y i = (∑ j, net.rate j i * y j) +
      (networkRateSum net - networkOutRate net i) * y i := by
  change (networkL net y + networkRateSum net • y) i = _
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, networkL_apply]
  ring

/-- 平移后的算子非负：对角元由平移补成非负，非对角元即原速率。 -/
theorem networkShift_nonneg (net : LinearNetwork N) : IsNonnegEnd (networkShift net) := by
  intro y hy i
  rw [networkShift_apply]
  apply add_nonneg
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (net.rate_nonneg j i) (hy j)
  · exact mul_nonneg (sub_nonneg.mpr (networkOutRate_le_rateSum net i)) (hy i)

theorem smul_one_mul (r : ℝ) (M : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) :
    (r • (1 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))) * M = r • M := by
  rw [← Algebra.algebraMap_eq_smul_one (R := ℝ)
    (A := (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) r, ← Algebra.smul_def]

/-- 平移恒等式：`exp (t • L) = exp (-(t C)) • exp (t • (L + C • 1))`。 -/
theorem exp_shift (net : LinearNetwork N) (t : ℝ) :
    NormedSpace.exp (t • networkL net)
      = Real.exp (-(t * networkRateSum net)) • NormedSpace.exp (t • networkShift net) := by
  let A := (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)
  let S : A := (-(t * networkRateSum net)) • (1 : A)
  let B : A := t • networkShift net
  have hsplit : t • networkL net = S + B := by
    simp only [networkShift, networkRateSum, S, B, smul_add, smul_smul]
    module
  have hcomm : Commute S B :=
    (Commute.one_left (t • networkShift net)).smul_left (-(t * networkRateSum net))
  have hball : ∀ x : A, x ∈ Metric.eball 0 (NormedSpace.expSeries ℝ A).radius := by
    intro x
    rw [NormedSpace.expSeries_radius_eq_top ℝ A]
    simp
  have hscalar : NormedSpace.exp S =
      Real.exp (-(t * networkRateSum net)) • (1 : A) := by
    have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := A)
      (-(t * networkRateSum net))
    rw [Algebra.algebraMap_eq_smul_one] at h
    rw [Real.exp_eq_exp_ℝ]
    exact h.symm
  calc
    NormedSpace.exp (t • networkL net)
        = NormedSpace.exp (S + B) := by rw [hsplit]
    _ = NormedSpace.exp S * NormedSpace.exp B :=
          NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm (hball S) (hball B)
    _ = (Real.exp (-(t * networkRateSum net)) • (1 : A)) *
          NormedSpace.exp (t • networkShift net) := by rw [hscalar]
    _ = Real.exp (-(t * networkRateSum net)) • NormedSpace.exp (t • networkShift net) := by
          exact smul_one_mul _ _

/-- 非负算子的指数（按时间 `t ≥ 0` 缩放）保持非负锥。 -/
theorem exp_smul_nonneg {S : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)} (hS : IsNonnegEnd S)
    {t : ℝ} (ht : 0 ≤ t) (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ (NormedSpace.exp (t • S) v) i := by
  intro i
  let B : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := t • S
  have hB : IsNonnegEnd B := hS.smul ht
  have hsum : HasSum (fun n : ℕ => (↑n.factorial : ℝ)⁻¹ • (B ^ n)) (NormedSpace.exp B) :=
    NormedSpace.exp_series_hasSum_exp' B
  have happ : HasSum (fun n : ℕ => ((↑n.factorial : ℝ)⁻¹ • (B ^ n)) v)
      (NormedSpace.exp B v) :=
    (ContinuousLinearMap.apply ℝ (Fin N → ℝ) v).hasSum hsum
  have hcoord : HasSum (fun n : ℕ => (((↑n.factorial : ℝ)⁻¹ • (B ^ n)) v) i)
      ((NormedSpace.exp B v) i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasSum happ
  rw [← hcoord.tsum_eq]
  apply tsum_nonneg
  intro n
  have hpow : IsNonnegEnd (B ^ n) := hB.pow n
  have hcoef : 0 ≤ (↑n.factorial : ℝ)⁻¹ := by positivity
  exact (hpow.smul hcoef) v hv i

/-- **主定理**：非负入口、非负速率（与零对角）下，完全点火质量分数对所有
`t ≥ 0` 逐分量非负。等价地，`exp (t • L)` 是正的线性 ODE 流。 -/
theorem networkY_nonneg (net : LinearNetwork N) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i, 0 ≤ networkY net t i := by
  intro i
  rw [networkY, exp_shift net t]
  have hpos : 0 ≤ Real.exp (-(t * networkRateSum net)) := (Real.exp_pos _).le
  have hbase : 0 ≤ (NormedSpace.exp (t • networkShift net) net.inlet) i :=
    exp_smul_nonneg (networkShift_nonneg net) ht net.inlet net.inlet_nonneg i
  simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg hpos hbase

/-- **主定理**：`t ≥ 0` 时完全点火放热率非负。 -/
theorem networkHeat_nonneg (net : LinearNetwork N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ networkHeat net t :=
  networkHeat_nonneg_of_nonneg net (networkY_nonneg net ht)

theorem networkG_nonneg (net : LinearNetwork N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ networkG net t :=
  networkHeat_nonneg net ht

end TransonicReaction
