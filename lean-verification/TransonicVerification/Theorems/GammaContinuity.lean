import TransonicVerification.Theorems.ActualInstantiation

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

/-!
# 出口阈值函数的连续性

本文件证明真实构造网络中阈值函数
`actualGammaFun n t = exitGamma (gChain n) (shockFromTime (gChain n) t)`
在开区间 `(0, exitTime (gChain n) 1)` 上连续。

证明分两步：

* 对任意内点 `s0 ∈ (1,R)`，`actual_exitGammaData` 给出
  `exitBeta` 在 `s0` 的导数，因而 `exitBeta` 在 `s0` 连续；
  再用 `outletJ/outletH/outletU` 在闭区间 `[1,R]` 上的连续性得到
  `exitGamma` 在 `(1,R)` 上连续。
* `shockFromTime` 在 `[0,exitTime g 1]` 上连续并把 `(0,exitTime g 1)` 映入 `(1,R)`，
  复合即得 `actualGammaFun` 在内点连续。

两个端点的连续性等价于 `exitGamma g` 在 `s=1,R` 的单侧连续性。由于
`exitEta`、`exitB` 在端点处由 `limUnder` 定义（分别涉及 `t<exitTime` 与
`t<0` 方向上的 `paramEta`、`paramB`），而现有接口没有给出端点的单侧极限值，
本文件把端点连续性准确归约为显式前提：

* `actualGammaFun_continuousWithinAt_zero_of_exitGamma`：
  由 `ContinuousWithinAt (exitGamma g) (Icc 1 R) R` 推出 `t=0` 处连续；
* `actualGammaFun_continuousWithinAt_exitTime_of_exitGamma`：
  由 `ContinuousWithinAt (exitGamma g) (Icc 1 R) 1` 推出 `t=exitTime g 1` 处连续；
* `actualGammaFun_continuousOn_of_exitGamma_endpoints` 与
  `actualGammaFun_continuousOn_of_exitGamma_continuousOn`：把上述两个显式
  前提与内点连续性合并成 `[0, exitTime g 1]` 上的连续 `ContinuousOn`。

-/

noncomputable section

open Real Set Filter MeasureTheory
open scoped Interval Topology BigOperators Classical

namespace TransonicReaction

/-! ## `exitBeta` 与 `exitGamma` 在内点的连续性 -/

theorem exitBeta_continuousOn_Ioo {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (exitBeta g) (Ioo (1 : ℝ) R) := by
  intro s0 hs0
  have hD : ExitGammaData g s0 (exitTime g s0)
      (exitR g s0) (exitJ g s0) (exitParamEta g s0) (exitParamB g s0)
      (secondVariationE g s0) :=
    actual_exitGammaData (g := g) (s0 := s0) hs0 hg
  exact hD.hBetaderiv.continuousAt.continuousWithinAt

theorem exitGamma_continuousOn_Ioo {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (exitGamma g) (Ioo (1 : ℝ) R) := by
  intro s0 hs0
  have hmem : Icc (1 : ℝ) R ∈ 𝓝 s0 := Icc_mem_nhds hs0.1 hs0.2
  have hJ : ContinuousAt (outletJ g) s0 :=
    (outletJ_continuousOn hg).continuousAt hmem
  have hH : ContinuousAt (outletH g) s0 :=
    (outletH_continuousOn hg).continuousAt hmem
  have hU : ContinuousAt (outletU g) s0 :=
    (outletU_continuousOn hg).continuousAt hmem
  have hW : ContinuousAt (outletW g) s0 := by
    change ContinuousAt (fun s => outletJ g s - outletU g s) s0
    exact hJ.sub hU
  have hF : ContinuousAt (exitF g) s0 := by
    unfold exitF
    have h2 : ContinuousAt (fun _ : ℝ => (2 : ℝ)) s0 := continuousAt_const
    exact (h2.mul hW).div_const R
  have hβ : ContinuousAt (exitBeta g) s0 :=
    (exitBeta_continuousOn_Ioo hg).continuousAt (Ioo_mem_nhds hs0.1 hs0.2)
  have hgamma : ContinuousAt
      (fun s => (outletH g s + (outletU g s) ^ 2 / 2) *
        (exitF g s - exitBeta g s)) s0 :=
    (hH.add ((hU.pow 2).div_const 2)).mul (hF.sub hβ)
  change ContinuousWithinAt
    (fun s => (outletH g s + (outletU g s) ^ 2 / 2) *
      (exitF g s - exitBeta g s)) (Ioo (1 : ℝ) R) s0
  exact hgamma.continuousWithinAt

lemma exitGamma_continuousAt_of_mem_Ioo {g : ℝ → ℝ} (hg : HeatBudget g)
    {s0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R) :
    ContinuousAt (exitGamma g) s0 :=
  (exitGamma_continuousOn_Ioo hg).continuousAt (Ioo_mem_nhds hs0.1 hs0.2)

/-! ## 阈值函数在开区间 `(0, exitTime g 1)` 上连续 -/

theorem actualGammaFun_continuousOn_Ioo (n : ℕ) (hn : 0 < n) :
    ContinuousOn (actualGammaFun n) (Ioo 0 (exitTime (gChain n) 1)) := by
  intro t0 ht0
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  have hshock : ContinuousAt (shockFromTime (gChain n)) t0 :=
    (shockFromTime_continuousOn hg).continuousAt (Icc_mem_nhds ht0.1 ht0.2)
  have hs0 : shockFromTime (gChain n) t0 ∈ Ioo (1 : ℝ) R :=
    shockFromTime_mem_Ioo hg ht0
  have hΓ : ContinuousAt (exitGamma (gChain n)) (shockFromTime (gChain n) t0) :=
    exitGamma_continuousAt_of_mem_Ioo hg hs0
  have hcomp : ContinuousAt (actualGammaFun n) t0 := by
    change ContinuousAt
      (fun t => exitGamma (gChain n) (shockFromTime (gChain n) t)) t0
    exact hΓ.comp hshock
  exact hcomp.continuousWithinAt

/-! ## 两个端点的精确归约 -/

/-- `t=0` 处的连续性只差 `exitGamma g` 在 `s=R` 的左侧连续性。 -/
theorem actualGammaFun_continuousWithinAt_zero_of_exitGamma
    (n : ℕ) (hn : 0 < n)
    (hΓ : ContinuousWithinAt (exitGamma (gChain n)) (Icc (1 : ℝ) R) R) :
    ContinuousWithinAt (actualGammaFun n)
      (Icc 0 (exitTime (gChain n) 1)) 0 := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  let T : ℝ := exitTime (gChain n) 1
  have hT0 : 0 ≤ T := exitTime_one_nonneg n hn
  have hshock : ContinuousWithinAt (shockFromTime (gChain n)) (Icc 0 T) 0 :=
    (shockFromTime_continuousOn hg) 0 ⟨le_rfl, hT0⟩
  have hmap : MapsTo (shockFromTime (gChain n)) (Icc 0 T) (Icc (1 : ℝ) R) :=
    fun t ht => shockFromTime_mem hg ht
  have hΓ' : ContinuousWithinAt (exitGamma (gChain n)) (Icc (1 : ℝ) R)
      (shockFromTime (gChain n) 0) := by
    rwa [shockFromTime_zero (g := gChain n) hg]
  have hcomp := hΓ'.comp hshock hmap
  change ContinuousWithinAt
    (fun x => exitGamma (gChain n) (shockFromTime (gChain n) x))
    (Icc 0 (exitTime (gChain n) 1)) 0
  simpa [T, Function.comp_def] using hcomp

/-- `t=exitTime g 1` 处的连续性只差 `exitGamma g` 在 `s=1` 的右侧连续性。 -/
theorem actualGammaFun_continuousWithinAt_exitTime_of_exitGamma
    (n : ℕ) (hn : 0 < n)
    (hΓ : ContinuousWithinAt (exitGamma (gChain n)) (Icc (1 : ℝ) R) 1) :
    ContinuousWithinAt (actualGammaFun n)
      (Icc 0 (exitTime (gChain n) 1)) (exitTime (gChain n) 1) := by
  have hg : HeatBudget (gChain n) := gChain_heatBudget n hn
  let T : ℝ := exitTime (gChain n) 1
  have hT0 : 0 ≤ T := exitTime_one_nonneg n hn
  have hshock : ContinuousWithinAt (shockFromTime (gChain n)) (Icc 0 T) T :=
    (shockFromTime_continuousOn hg) T ⟨hT0, le_rfl⟩
  have hmap : MapsTo (shockFromTime (gChain n)) (Icc 0 T) (Icc (1 : ℝ) R) :=
    fun t ht => shockFromTime_mem hg ht
  have hst : shockFromTime (gChain n) T = 1 := by
    simpa [T] using shockFromTime_tstar (g := gChain n) hg
  have hΓ' : ContinuousWithinAt (exitGamma (gChain n)) (Icc (1 : ℝ) R)
      (shockFromTime (gChain n) T) := by
    rwa [hst]
  have hcomp := hΓ'.comp hshock hmap
  change ContinuousWithinAt
    (fun x => exitGamma (gChain n) (shockFromTime (gChain n) x))
    (Icc 0 (exitTime (gChain n) 1)) (exitTime (gChain n) 1)
  simpa [T, Function.comp_def] using hcomp

/-! ## 合并端点与内点的连续性 -/

/-- **条件形式**：若 `exitGamma g` 在 `[1,R]` 的两个端点处单侧连续，
则 `actualGammaFun n` 在闭区间 `[0, exitTime g 1]` 上连续。 -/
theorem actualGammaFun_continuousOn_of_exitGamma_endpoints
    (n : ℕ) (hn : 0 < n)
    (h0 : ContinuousWithinAt (exitGamma (gChain n)) (Icc (1 : ℝ) R) R)
    (h1 : ContinuousWithinAt (exitGamma (gChain n)) (Icc (1 : ℝ) R) 1) :
    ContinuousOn (actualGammaFun n) (Icc 0 (exitTime (gChain n) 1)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0eq | h0lt
  · have ht0 : t = 0 := h0eq.symm
    subst t
    exact actualGammaFun_continuousWithinAt_zero_of_exitGamma n hn h0
  · rcases lt_or_eq_of_le ht.2 with hlt | heq
    · have htIoo : t ∈ Ioo 0 (exitTime (gChain n) 1) := ⟨h0lt, hlt⟩
      have hcont := actualGammaFun_continuousOn_Ioo n hn t htIoo
      have hAt : ContinuousAt (actualGammaFun n) t :=
        hcont.continuousAt (Ioo_mem_nhds h0lt hlt)
      exact hAt.continuousWithinAt
    · have htT : t = exitTime (gChain n) 1 := heq
      subst t
      exact actualGammaFun_continuousWithinAt_exitTime_of_exitGamma n hn h1

/-- **充分条件形式**：`exitGamma g` 在闭区间 `[1,R]` 上连续即可推出完整结论。 -/
theorem actualGammaFun_continuousOn_of_exitGamma_continuousOn
    (n : ℕ) (hn : 0 < n)
    (hΓ : ContinuousOn (exitGamma (gChain n)) (Icc (1 : ℝ) R)) :
    ContinuousOn (actualGammaFun n) (Icc 0 (exitTime (gChain n) 1)) := by
  refine actualGammaFun_continuousOn_of_exitGamma_endpoints n hn ?_ ?_
  · exact hΓ.continuousWithinAt ⟨by norm_num [R], le_rfl⟩
  · exact hΓ.continuousWithinAt ⟨le_rfl, by norm_num [R]⟩

/-- **主实例化的最弱剩余假设形式**：只需 `exitGamma` 在两个端点的单侧连续性。 -/
noncomputable def actualExtremumInstantiation_of_exitGamma_endpoints
    (n : ℕ) (hn : 0 < n)
    (h0 : ContinuousWithinAt (exitGamma (gChain n)) (Icc (1 : ℝ) R) R)
    (h1 : ContinuousWithinAt (exitGamma (gChain n)) (Icc (1 : ℝ) R) 1) :
    ActualExtremumInstantiation n :=
  actualExtremumInstantiation_of_exitGammaFamily hn
    ⟨actualGammaFun_continuousOn_of_exitGamma_endpoints n hn h0 h1⟩

/-- 直接以 `actualGammaFun` 的闭区间连续性为唯一前提的实例化形式。 -/
noncomputable def actualExtremumInstantiation_of_gamma_cont
    (n : ℕ) (hn : 0 < n)
    (hcont : ContinuousOn (actualGammaFun n) (Icc 0 (exitTime (gChain n) 1))) :
    ActualExtremumInstantiation n :=
  actualExtremumInstantiation_of_exitGammaFamily hn ⟨hcont⟩

end TransonicReaction
