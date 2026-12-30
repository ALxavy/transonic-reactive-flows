import TransonicVerification.Model.Sensitivity

set_option maxHeartbeats 1600000

/-!
# 出口压力作为停留时间的函数

本模块在 `ParametricFlow` 已证的 `exitTime_hasDerivAt` 与 `VariationBounds` 的
变分估计之上，建立出口曲线的基本分析结构：

* `exitEta` 是 `paramEta` 在出口时刻的真实左极限，从而是严格正的；
* `exitTime` 在 `(1,R)` 严格递减，连续延拓到 `[1,R]`，端点值为
  `exitTime g R = 0` 与 `exitTime g 1 > 0`；
* `shockFromTime` 是 `exitTime` 在 `[1,R]` 上的反函数，`pressureProfile` 连续；
* 给出压力导数公式在“出口状态对参数可微”前提下的条件化接口。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter Function
open scoped Topology

/-! ### 出口状态处的变分系数 -/

lemma flowU_eq_exitState {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R)
    (hg : HeatBudget g) {t : ℝ} (ht : t ∈ Icc 0 (exitTime g s)) :
    flowU g s t = uSmall (exitState g s t).2 (Hfun g t) := by
  unfold flowU
  rw [globalState_eq_exitState hs hg t ht]

lemma flowD_eq_exitState {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R)
    (hg : HeatBudget g) {t : ℝ} (ht : t ∈ Icc 0 (exitTime g s)) :
    flowD g s t = dDisc (exitState g s t).2 (Hfun g t) := by
  unfold flowD
  rw [globalState_eq_exitState hs hg t ht]

lemma flowW_eq_exitState {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R)
    (hg : HeatBudget g) {t : ℝ} (ht : t ∈ Icc 0 (exitTime g s)) :
    flowW g s t =
      (exitState g s t).2 - uSmall (exitState g s t).2 (Hfun g t) := by
  unfold flowW
  rw [flowU_eq_exitState hs hg ht, globalState_eq_exitState hs hg t ht]

/-- 在出口之前，变分方程的所有系数有一致界。 -/
lemma flow_coeff_bounds {g : ℝ → ℝ} {s0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R)
    (hg : HeatBudget g) {t : ℝ} (ht0 : 0 < t) (ht : t < exitTime g s0) :
    0 < flowU g s0 t ∧ flowU g s0 t < 1 ∧
      0 < flowD g s0 t ∧ (869 / 1000 : ℝ) < flowD g s0 t ∧
      0 < flowA1 g s0 t ∧ flowA1 g s0 t < 1 ∧
      0 < flowF g s0 t ∧ flowF g s0 t < 343 / 50 ∧
      1 < (globalState g s0 t).1 := by
  have hsIcc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  have htIcc : t ∈ Icc 0 (exitTime g s0) := ⟨le_of_lt ht0, le_of_lt ht⟩
  let hpost := exitSolution_postshock hsIcc hg
  have hb := postshock_bounds hpost t htIcc
  have hinv := postshock_invariant hpost t htIcc
  have hr1 : 1 < (exitState g s0 t).1 := by
    have hle : s0 ≤ (exitState g s0 t).1 := hinv.2
    linarith [hs0.1]
  have hr1' : 1 < (globalState g s0 t).1 := by
    rwa [globalState_eq_exitState hsIcc hg t htIcc]
  have hJlt : (exitState g s0 t).2 < 343 / 100 := hb.2.1
  have hdgt : (869 / 1000 : ℝ) < dDisc (exitState g s0 t).2 (Hfun g t) :=
    hb.2.2.1
  have hupos : 0 < uSmall (exitState g s0 t).2 (Hfun g t) := by
    linarith [hb.2.2.2.1]
  have hult : uSmall (exitState g s0 t).2 (Hfun g t) < 87 / 100 :=
    hb.2.2.2.2.1
  have hWgt : (1489 / 1000 : ℝ) <
      (exitState g s0 t).2 - uSmall (exitState g s0 t).2 (Hfun g t) :=
    hb.2.2.2.2.2
  have hUeq := flowU_eq_exitState hsIcc hg htIcc
  have hDeq := flowD_eq_exitState hsIcc hg htIcc
  have hWeq := flowW_eq_exitState hsIcc hg htIcc
  have hU0 : 0 < flowU g s0 t := by rwa [hUeq]
  have hU1 : flowU g s0 t < 1 := by rw [hUeq]; linarith
  have hD0 : 0 < flowD g s0 t := by rw [hDeq]; linarith
  have hD1 : (869 / 1000 : ℝ) < flowD g s0 t := by rwa [hDeq]
  have hrpos : 0 < (globalState g s0 t).1 := by linarith
  have hWpos : 0 < flowW g s0 t := by rw [hWeq]; linarith
  have hWlt : flowW g s0 t < 343 / 100 := by
    rw [hWeq]
    linarith
  have hF0 : 0 < flowF g s0 t := by
    unfold flowF
    exact div_pos (by linarith [hWpos]) hrpos
  have hF1 : flowF g s0 t < 343 / 50 := by
    unfold flowF
    rw [div_lt_iff₀ hrpos]
    nlinarith [hWlt, hr1', hrpos]
  have hApos : 0 < flowA1 g s0 t := by
    unfold flowA1
    have hbpos : 0 < b := b_pos
    have hden : 0 < (globalState g s0 t).1 * flowD g s0 t := mul_pos hrpos hD0
    exact div_pos (by positivity) hden
  have hA1 : flowA1 g s0 t < 1 := by
    unfold flowA1
    rw [div_lt_one (mul_pos hrpos hD0)]
    have hUeq' : uSmall (exitState g s0 t).2 (Hfun g t) < 87 / 100 := hult
    have hnum : 2 * b * flowU g s0 t < (869 / 1000 : ℝ) := by
      rw [hUeq, show 2 * b = 4 / 7 by norm_num [b]]
      nlinarith [hUeq', hupos]
    have hden : (869 / 1000 : ℝ) <
        (globalState g s0 t).1 * flowD g s0 t := by
      calc
        (869 / 1000 : ℝ) = 1 * (869 / 1000) := by norm_num
        _ < (globalState g s0 t).1 * (869 / 1000) :=
          mul_lt_mul_of_pos_right hr1' (by norm_num)
        _ < (globalState g s0 t).1 * flowD g s0 t :=
          mul_lt_mul_of_pos_left hD1 hrpos
    linarith
  exact ⟨hU0, hU1, hD0, hD1, hApos, hA1, hF0, hF1, hr1'⟩

/-! ### `paramEta` 在出口时刻的左极限 -/

/-- 变分平方和的统一 Lipschitz 常数。 -/
def exitLipConst (g : ℝ → ℝ) (s0 : ℝ) : ℝ :=
  2 * Real.sqrt (((paramEta g s0 0) ^ 2 + (paramB g s0 0) ^ 2) *
    Real.exp (20 * exitTime g s0))

lemma exitLipConst_nonneg (g : ℝ → ℝ) (s0 : ℝ) : 0 ≤ exitLipConst g s0 := by
  unfold exitLipConst
  positivity

lemma param_sq_sum_hasDerivAt {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    {t : ℝ} (ht0 : 0 < t) (ht : t < exitTime g s0) :
    HasDerivAt (fun τ => (paramEta g s0 τ) ^ 2 + (paramB g s0 τ) ^ 2)
      (2 * paramEta g s0 t * (-(flowU g s0 t / flowD g s0 t) * paramB g s0 t) +
        2 * paramB g s0 t * (flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
          flowU g s0 t * flowF g s0 t * paramEta g s0 t /
            (globalState g s0 t).1)) t := by
  have he := paramEta_hasDerivAt hs0 hg ht0 ht
  have hb := paramB_hasDerivAt hs0 hg ht0 ht
  have h := (he.pow 2).add (hb.pow 2)
  convert h using 1
  ring

/-- 变分平方和的导数由平方和本身控制（Grönwall 微分形式）。 -/
lemma param_sq_sum_deriv_le {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    {t : ℝ} (ht0 : 0 < t) (ht : t < exitTime g s0) :
    deriv (fun τ => (paramEta g s0 τ) ^ 2 + (paramB g s0 τ) ^ 2) t ≤
      20 * ((paramEta g s0 t) ^ 2 + (paramB g s0 t) ^ 2) := by
  have hM := param_sq_sum_hasDerivAt hs0 hg ht0 ht
  rw [hM.deriv]
  obtain ⟨hu0, hu1, hd0, hd1, ha10, ha1, hF0, hF, hr1⟩ :=
    flow_coeff_bounds hs0 hg ht0 ht
  let e : ℝ := paramEta g s0 t
  let B : ℝ := paramB g s0 t
  let a : ℝ := |e|
  let c : ℝ := |B|
  have ha0 : 0 ≤ a := abs_nonneg e
  have hc0 : 0 ≤ c := abs_nonneg B
  have haa : a ^ 2 = e ^ 2 := sq_abs e
  have hcc : c ^ 2 = B ^ 2 := sq_abs B
  have hq_pos : 0 < flowU g s0 t / flowD g s0 t := div_pos hu0 hd0
  have hq_lt : flowU g s0 t / flowD g s0 t < 2 := by
    rw [div_lt_iff₀ hd0]
    nlinarith
  have he_abs : |-(flowU g s0 t / flowD g s0 t) * paramB g s0 t| ≤ 2 * c := by
    rw [abs_mul, abs_neg, abs_of_pos hq_pos]
    have hcabs : |paramB g s0 t| = c := rfl
    rw [hcabs]
    exact mul_le_mul_of_nonneg_right (le_of_lt hq_lt) hc0
  have hB_abs : |flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
      flowU g s0 t * flowF g s0 t * paramEta g s0 t /
        (globalState g s0 t).1| ≤ c + (343 / 50) * a := by
    have hrpos : 0 < (globalState g s0 t).1 := by linarith
    have hUA : 0 ≤ flowU g s0 t * flowA1 g s0 t :=
      mul_nonneg (le_of_lt hu0) (le_of_lt ha10)
    have hUA_le : flowU g s0 t * flowA1 g s0 t ≤ 1 := by
      nlinarith [hu0, hu1, ha10, ha1, mul_pos hu0 ha10]
    have hE_coeff : 0 ≤ flowU g s0 t * flowF g s0 t / (globalState g s0 t).1 :=
      div_nonneg (mul_nonneg (le_of_lt hu0) (le_of_lt hF0)) (le_of_lt hrpos)
    have hE_coeff_le : flowU g s0 t * flowF g s0 t /
        (globalState g s0 t).1 ≤ 343 / 50 := by
      rw [div_le_iff₀ hrpos]
      have h1 : flowU g s0 t * flowF g s0 t ≤ flowF g s0 t := by
        nlinarith [hu0, hu1, hF0]
      have h2 : flowF g s0 t ≤ (343 / 50) * (globalState g s0 t).1 := by
        nlinarith [hF, hr1]
      linarith
    have h1 : |flowU g s0 t * flowA1 g s0 t * paramB g s0 t| ≤ c := by
      have hEq : flowU g s0 t * flowA1 g s0 t * paramB g s0 t =
          (flowU g s0 t * flowA1 g s0 t) * paramB g s0 t := by ring
      rw [hEq, abs_mul, abs_of_nonneg hUA]
      simpa [c] using mul_le_mul_of_nonneg_right hUA_le hc0
    have h2 : |flowU g s0 t * flowF g s0 t * paramEta g s0 t /
          (globalState g s0 t).1| ≤ (343 / 50) * a := by
      have hEq : flowU g s0 t * flowF g s0 t * paramEta g s0 t /
            (globalState g s0 t).1 =
          (flowU g s0 t * flowF g s0 t / (globalState g s0 t).1) * paramEta g s0 t := by
        ring
      rw [hEq, abs_mul, abs_of_nonneg hE_coeff]
      exact mul_le_mul_of_nonneg_right hE_coeff_le ha0
    have htri : |flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
        flowU g s0 t * flowF g s0 t * paramEta g s0 t /
          (globalState g s0 t).1| ≤
        |flowU g s0 t * flowA1 g s0 t * paramB g s0 t| +
          |flowU g s0 t * flowF g s0 t * paramEta g s0 t /
            (globalState g s0 t).1| := by
      calc
        |flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
            flowU g s0 t * flowF g s0 t * paramEta g s0 t /
              (globalState g s0 t).1| =
            |(flowU g s0 t * flowA1 g s0 t * paramB g s0 t) +
              (-(flowU g s0 t * flowF g s0 t * paramEta g s0 t /
                (globalState g s0 t).1))| := by ring_nf
        _ ≤ |flowU g s0 t * flowA1 g s0 t * paramB g s0 t| +
              |-(flowU g s0 t * flowF g s0 t * paramEta g s0 t /
                (globalState g s0 t).1)| := abs_add_le _ _
        _ = |flowU g s0 t * flowA1 g s0 t * paramB g s0 t| +
              |flowU g s0 t * flowF g s0 t * paramEta g s0 t /
                (globalState g s0 t).1| := by rw [abs_neg]
    linarith
  have h1 : 2 * e * (-(flowU g s0 t / flowD g s0 t) * paramB g s0 t) ≤
      4 * a * c := by
    have hle : 2 * e * (-(flowU g s0 t / flowD g s0 t) * paramB g s0 t) ≤
        |2 * e * (-(flowU g s0 t / flowD g s0 t) * paramB g s0 t)| :=
      le_abs_self _
    have hEq : |2 * e * (-(flowU g s0 t / flowD g s0 t) * paramB g s0 t)| =
        2 * a * |-(flowU g s0 t / flowD g s0 t) * paramB g s0 t| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * e * (-(flowU g s0 t / flowD g s0 t) * paramB g s0 t)
          ≤ |2 * e * (-(flowU g s0 t / flowD g s0 t) * paramB g s0 t)| := hle
      _ = 2 * a * |-(flowU g s0 t / flowD g s0 t) * paramB g s0 t| := hEq
      _ ≤ 2 * a * (2 * c) := by
        exact mul_le_mul_of_nonneg_left he_abs (by positivity)
      _ = 4 * a * c := by ring
  have h2 : 2 * B * (flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
      flowU g s0 t * flowF g s0 t * paramEta g s0 t /
        (globalState g s0 t).1) ≤ 2 * c * (c + (343 / 50) * a) := by
    have hle : 2 * B * (flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
        flowU g s0 t * flowF g s0 t * paramEta g s0 t /
          (globalState g s0 t).1) ≤
        |2 * B * (flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
          flowU g s0 t * flowF g s0 t * paramEta g s0 t /
            (globalState g s0 t).1)| := le_abs_self _
    have hEq : |2 * B * (flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
          flowU g s0 t * flowF g s0 t * paramEta g s0 t /
            (globalState g s0 t).1)| =
        2 * c * |flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
          flowU g s0 t * flowF g s0 t * paramEta g s0 t /
            (globalState g s0 t).1| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * B * (flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
          flowU g s0 t * flowF g s0 t * paramEta g s0 t /
            (globalState g s0 t).1)
          ≤ |2 * B * (flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
            flowU g s0 t * flowF g s0 t * paramEta g s0 t /
              (globalState g s0 t).1)| := hle
      _ = 2 * c * |flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
            flowU g s0 t * flowF g s0 t * paramEta g s0 t /
              (globalState g s0 t).1| := hEq
      _ ≤ 2 * c * (c + (343 / 50) * a) := by
        exact mul_le_mul_of_nonneg_left hB_abs (by positivity)
  have hsum := add_le_add h1 h2
  have hprod : 2 * a * c ≤ a ^ 2 + c ^ 2 := by
    nlinarith [sq_nonneg (a - c)]
  have hfinal : 4 * a * c + 2 * c * (c + (343 / 50) * a) ≤
      20 * (a ^ 2 + c ^ 2) := by
    nlinarith [hprod, ha0, hc0]
  have hfinal' : 4 * a * c + 2 * c * (c + (343 / 50) * a) ≤
      20 * (e ^ 2 + B ^ 2) := by
    rwa [haa, hcc] at hfinal
  have hsum' : 2 * e * (-(flowU g s0 t / flowD g s0 t) * paramB g s0 t) +
      2 * B * (flowU g s0 t * flowA1 g s0 t * paramB g s0 t -
        flowU g s0 t * flowF g s0 t * paramEta g s0 t /
          (globalState g s0 t).1) ≤
      4 * a * c + 2 * c * (c + (343 / 50) * a) := by
    simpa [add_comm, add_left_comm, add_assoc] using hsum
  exact le_trans hsum' hfinal'

/-- 变分平方和在 `[0,exitTime)` 上由初值指数增长控制。 -/
lemma param_sq_sum_le_exp {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < exitTime g s0) :
    (paramEta g s0 t) ^ 2 + (paramB g s0 t) ^ 2 ≤
      ((paramEta g s0 0) ^ 2 + (paramB g s0 0) ^ 2) *
        Real.exp (20 * exitTime g s0) := by
  let T0 : ℝ := exitTime g s0
  have hT0pos : 0 < T0 := exitTime_pos_of_mem_Ioo hs0 hg
  let T : ℝ := (t + T0) / 2
  have hTpos : 0 < T := by dsimp [T]; linarith
  have hTlt : T < T0 := by dsimp [T]; linarith
  have hTmem : T ∈ Ioo (0 : ℝ) T0 := ⟨hTpos, hTlt⟩
  let M : ℝ → ℝ := fun τ => (paramEta g s0 τ) ^ 2 + (paramB g s0 τ) ^ 2
  have hS := sensitivityData_of_lt_exit hs0 hg hTmem
  have hMcont : ContinuousOn M (Icc 0 T) :=
    (hS.heta_cont.pow 2).add (hS.hB_cont.pow 2)
  let G : ℝ → ℝ := fun τ => M τ * Real.exp (-20 * τ)
  have hexpcont : ContinuousOn (fun τ : ℝ => Real.exp (-20 * τ)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (by fun_prop)
  have hGcont : ContinuousOn G (Icc 0 T) := hMcont.mul hexpcont
  have hGderiv : ∀ x ∈ interior (Icc 0 T),
      HasDerivWithinAt G ((deriv M x - 20 * M x) * Real.exp (-20 * x))
        (interior (Icc 0 T)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxlt : x < exitTime g s0 := by
      have h : x < T0 := lt_trans hx.2 hTlt
      simpa [T0] using h
    have hMx := param_sq_sum_hasDerivAt hs0 hg hx.1 hxlt
    have hlin : HasDerivAt (fun τ : ℝ => (-20 : ℝ) * τ) (-20) x := by
      simpa using (hasDerivAt_id x).const_mul (-20)
    have hExpd : HasDerivAt (fun τ : ℝ => Real.exp (-20 * τ))
        (Real.exp (-20 * x) * (-20)) x := hlin.exp
    have hGd := hMx.mul hExpd
    have hGd' : HasDerivAt G ((deriv M x - 20 * M x) * Real.exp (-20 * x)) x := by
      have hMx' : HasDerivAt M (deriv M x) x := hMx.congr_deriv hMx.deriv.symm
      have h := hMx'.mul hExpd
      convert h using 1
      ring
    exact hGd'.hasDerivWithinAt
  have hGnonpos : ∀ x ∈ interior (Icc 0 T),
      ((deriv M x - 20 * M x) * Real.exp (-20 * x)) ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have hxlt : x < exitTime g s0 := by
      have h : x < T0 := lt_trans hx.2 hTlt
      simpa [T0] using h
    have hle := param_sq_sum_deriv_le hs0 hg hx.1 hxlt
    have hExpPos : 0 < Real.exp (-20 * x) := Real.exp_pos _
    apply mul_nonpos_of_nonpos_of_nonneg _ (le_of_lt hExpPos)
    linarith
  have hAnti := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc (0 : ℝ) T) hGcont hGderiv hGnonpos
  have htIcc : t ∈ Icc 0 T := ⟨ht0, by dsimp [T]; linarith⟩
  have h0Icc : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, le_of_lt hTpos⟩
  have hGle : G t ≤ G 0 := hAnti h0Icc htIcc ht0
  have hMt : M t * Real.exp (-20 * t) ≤ M 0 := by
    simpa [G] using hGle
  have hMt' : M t ≤ M 0 * Real.exp (20 * t) := by
    have hpos : 0 < Real.exp (20 * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hMt (le_of_lt hpos)
    calc
      M t = M t * (Real.exp (-20 * t) * Real.exp (20 * t)) := by
        rw [← Real.exp_add]
        have hzero : -20 * t + 20 * t = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one]
      _ = (M t * Real.exp (-20 * t)) * Real.exp (20 * t) := by ring
      _ ≤ M 0 * Real.exp (20 * t) := hmul
  have hexp_le : Real.exp (20 * t) ≤ Real.exp (20 * T0) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hM0nonneg : 0 ≤ M 0 := by dsimp [M]; positivity
  have h := le_trans hMt' (mul_le_mul_of_nonneg_left hexp_le hM0nonneg)
  simpa [M, T0] using h

/-- 在出口之前 `η` 的导数有统一界。 -/
lemma paramEta_deriv_abs_le {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    {t : ℝ} (ht0 : 0 < t) (ht : t < exitTime g s0) :
    |deriv (paramEta g s0) t| ≤ exitLipConst g s0 := by
  have hder := (paramEta_hasDerivAt hs0 hg ht0 ht).deriv
  rw [hder]
  obtain ⟨hu0, hu1, hd0, hd1, ha10, ha1, hF0, hF, hr1⟩ :=
    flow_coeff_bounds hs0 hg ht0 ht
  have hq_pos : 0 < flowU g s0 t / flowD g s0 t := div_pos hu0 hd0
  have hq_lt : flowU g s0 t / flowD g s0 t < 2 := by
    rw [div_lt_iff₀ hd0]
    nlinarith
  have hB_le : |paramB g s0 t| ≤
      Real.sqrt (((paramEta g s0 0) ^ 2 + (paramB g s0 0) ^ 2) *
        Real.exp (20 * exitTime g s0)) := by
    apply Real.abs_le_sqrt
    have h := param_sq_sum_le_exp hs0 hg (le_of_lt ht0) ht
    have hsq : (paramB g s0 t) ^ 2 ≤
        ((paramEta g s0 0) ^ 2 + (paramB g s0 0) ^ 2) *
          Real.exp (20 * exitTime g s0) := by
      nlinarith [h, sq_nonneg (paramEta g s0 t)]
    exact hsq
  have h1 : |-(flowU g s0 t / flowD g s0 t) * paramB g s0 t| =
      (flowU g s0 t / flowD g s0 t) * |paramB g s0 t| := by
    rw [abs_mul, abs_neg, abs_of_pos hq_pos]
  rw [h1]
  calc
    (flowU g s0 t / flowD g s0 t) * |paramB g s0 t|
        ≤ 2 * |paramB g s0 t| :=
      mul_le_mul_of_nonneg_right (le_of_lt hq_lt) (abs_nonneg _)
    _ ≤ 2 * Real.sqrt (((paramEta g s0 0) ^ 2 + (paramB g s0 0) ^ 2) *
          Real.exp (20 * exitTime g s0)) := by
      have h2 : 0 ≤ (2 : ℝ) := by norm_num
      exact mul_le_mul_of_nonneg_left hB_le h2
    _ = exitLipConst g s0 := rfl

/-- `paramEta` 在每个紧子区间 `[a,b] ⊂ (0,exitTime)` 上 Lipschitz。 -/
lemma paramEta_lipschitz {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g)
    {a b : ℝ} (_hab : a ≤ b) (ha0 : 0 < a) (hb : b < exitTime g s0) :
    ∀ x ∈ Icc a b,
      |paramEta g s0 x - paramEta g s0 a| ≤ exitLipConst g s0 * (x - a) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := paramEta g s0) (f' := fun x => deriv (paramEta g s0) x)
    (a := a) (b := b) (C := exitLipConst g s0)
    (fun x hx => by
      have hd := paramEta_hasDerivAt hs0 hg (lt_of_lt_of_le ha0 hx.1)
        (lt_of_le_of_lt hx.2 hb)
      exact hd.hasDerivWithinAt.congr_deriv hd.deriv.symm)
    (fun x hx => by
      have hxIoo : x ∈ Ioo 0 (exitTime g s0) :=
        ⟨lt_of_lt_of_le ha0 hx.1, lt_trans hx.2 hb⟩
      rw [Real.norm_eq_abs]
      exact paramEta_deriv_abs_le hs0 hg hxIoo.1 hxIoo.2)
  intro x hx
  have hx' := h x hx
  simpa [Real.norm_eq_abs] using hx'

/-- `paramEta` 在出口时刻满足 Cauchy 条件，从而左极限存在。 -/
lemma paramEta_cauchy {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    Cauchy (Filter.map (paramEta g s0) (𝓝[<] (exitTime g s0))) := by
  let T0 : ℝ := exitTime g s0
  let C : ℝ := exitLipConst g s0
  have hC : 0 ≤ C := exitLipConst_nonneg g s0
  have hT0pos : 0 < T0 := exitTime_pos_of_mem_Ioo hs0 hg
  rw [Metric.cauchy_iff]
  constructor
  · infer_instance
  · intro ε hε
    let δ : ℝ := min (T0 / 2) (ε / (C + 1))
    have hC1 : 0 < C + 1 := by linarith
    have hδpos : 0 < δ := lt_min (by linarith) (div_pos hε hC1)
    have hδT : δ ≤ T0 / 2 := min_le_left _ _
    have hδε : δ ≤ ε / (C + 1) := min_le_right _ _
    have hS : Ioo (T0 - δ) T0 ∈ 𝓝[<] T0 := Ioo_mem_nhdsLT (by linarith)
    refine ⟨paramEta g s0 '' Ioo (T0 - δ) T0, image_mem_map hS, ?_⟩
    intro x hx y hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have ha_pos : 0 < a := by linarith [ha.1, hδT, hT0pos]
    have hb_pos : 0 < b := by linarith [hb.1, hδT, hT0pos]
    have ha_lt : a < T0 := ha.2
    have hb_lt : b < T0 := hb.2
    have hgap : |a - b| < δ := by
      rw [abs_lt]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have hbound : |paramEta g s0 a - paramEta g s0 b| ≤ C * δ := by
      rcases le_total a b with hab | hba
      · have h := paramEta_lipschitz hs0 hg hab ha_pos hb_lt b ⟨hab, le_rfl⟩
        have hdiff : b - a < δ := by
          have := (abs_lt.mp hgap).2
          rw [abs_of_nonpos (by linarith [hab])] at hgap
          linarith
        have h1 : |paramEta g s0 b - paramEta g s0 a| ≤ C * (b - a) := h
        have h2 : C * (b - a) ≤ C * δ :=
          mul_le_mul_of_nonneg_left (le_of_lt hdiff) hC
        rw [abs_sub_comm]
        exact le_trans h1 h2
      · have h := paramEta_lipschitz hs0 hg hba hb_pos ha_lt a ⟨hba, le_rfl⟩
        have hdiff : a - b < δ := by
          have := (abs_lt.mp hgap).1
          rw [abs_of_nonneg (by linarith [hba])] at hgap
          linarith
        have h1 : |paramEta g s0 a - paramEta g s0 b| ≤ C * (a - b) := h
        have h2 : C * (a - b) ≤ C * δ :=
          mul_le_mul_of_nonneg_left (le_of_lt hdiff) hC
        exact le_trans h1 h2
    have hCδ : C * δ ≤ C * (ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left hδε hC
    have hfrac : C * (ε / (C + 1)) < ε := by
      have hlt : C / (C + 1) < 1 := by
        rw [div_lt_one hC1]
        linarith
      have hpos : 0 < ε := hε
      have := mul_lt_mul_of_pos_right hlt hpos
      have hEq : C * (ε / (C + 1)) = (C / (C + 1)) * ε := by
        field_simp [ne_of_gt hC1]
      rw [hEq]
      simpa using this
    have hdist : dist (paramEta g s0 a) (paramEta g s0 b) < ε := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (le_trans hbound hCδ) hfrac
    exact hdist

/-- `paramEta` 在出口时刻存在真实左极限。 -/
lemma paramEta_tendsto_lt_exit {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    ∃ L : ℝ, Tendsto (paramEta g s0) (𝓝[<] (exitTime g s0)) (𝓝 L) :=
  cauchy_map_iff_exists_tendsto.mp (paramEta_cauchy hs0 hg)

/-- 若 `paramEta` 沿左侧趋于 `L`，则 `exitEta` 就等于 `L`。 -/
lemma exitEta_eq_of_tendsto {g : ℝ → ℝ} {s0 L : ℝ}
    (h : Tendsto (paramEta g s0) (𝓝[<] (exitTime g s0)) (𝓝 L)) :
    exitEta g s0 = L := by
  simpa [exitEta] using h.limUnder_eq

/-- `exitEta` 严格为正。 -/
theorem exitEta_pos {g : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (1 : ℝ) R) (hg : HeatBudget g) :
    0 < exitEta g s0 := by
  obtain ⟨L, hL⟩ := paramEta_tendsto_lt_exit hs0 hg
  have hEq : exitEta g s0 = L := exitEta_eq_of_tendsto hL
  rw [hEq]
  let c : ℝ := Real.exp (-((5 / 7 : ℝ) * (R - 1) / (869 / 1000)))
  have hcpos : 0 < c := Real.exp_pos _
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  have hev : ∀ᶠ t in 𝓝[<] (exitTime g s0), c < paramEta g s0 t := by
    filter_upwards [Ioo_mem_nhdsLT hT0pos] with t ht
    let T : ℝ := (t + exitTime g s0) / 2
    have hTpos : 0 < T := by dsimp [T]; linarith [ht.1]
    have hTlt : T < exitTime g s0 := by dsimp [T]; linarith [ht.2]
    have hS := sensitivityData_of_lt_exit hs0 hg ⟨hTpos, hTlt⟩
    have htIcc : t ∈ Icc 0 T := by
      constructor
      · exact le_of_lt ht.1
      · dsimp [T]; linarith [ht.2]
    exact hS.eta_lower_sharp htIcc
  have hev' : ∀ᶠ t in 𝓝[<] (exitTime g s0), c ≤ paramEta g s0 t :=
    hev.mono (fun t ht => le_of_lt ht)
  have hcL : c ≤ L := ge_of_tendsto hL hev'
  linarith

/-! ### 出口时刻的端点、连续性与严格单调性 -/

lemma exitTime_nonneg_of_mem {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R)
    (hg : HeatBudget g) : 0 ≤ exitTime g s :=
  (exitTime_exitState_spec hs hg).T_nonneg

lemma exitTime_le_Tmax_of_mem {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R)
    (hg : HeatBudget g) : exitTime g s ≤ Tmax :=
  FirstExitSolution.T_le_Tmax hg (exitTime_exitState_spec hs hg)

lemma globalState_r_exit {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R)
    (hg : HeatBudget g) : (globalState g s (exitTime g s)).1 = R := by
  have hspec := exitTime_exitState_spec hs hg
  rw [globalState_eq_exitState hs hg (exitTime g s) ⟨hspec.T_nonneg, le_rfl⟩]
  exact exitState_r_exit hs hg

lemma globalState_r_lt_R_of_lt_exit {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ < exitTime g s) :
    (globalState g s τ).1 < R := by
  rw [globalState_eq_exitState hs hg τ ⟨hτ0, le_of_lt hτ⟩]
  exact exitState_r_before hs hg hτ0 hτ

lemma globalState_r_gt_R_of_gt_exit {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) {τ : ℝ}
    (hτ : exitTime g s < τ) (hτTmax : τ ≤ Tmax) :
    R < (globalState g s τ).1 := by
  have hspec := exitTime_exitState_spec hs hg
  have hgap := globalSol_r_gap hg
    (z := globalState g s) (s := s) (a := exitTime g s) (b := τ)
    (fun t ht => globalState_hasDerivWithinAt hs hg ht)
    (globalState_zero hs hg) hs
    hspec.T_nonneg hτTmax (le_of_lt hτ)
  have hR := globalState_r_exit hs hg
  have hpos : 0 < (1 / 3 : ℝ) * (τ - exitTime g s) := by
    have hsub : 0 < τ - exitTime g s := sub_pos.mpr hτ
    positivity
  linarith

lemma exitTime_at_R {g : ℝ → ℝ} (hg : HeatBudget g) : exitTime g R = 0 := by
  have hsR : R ∈ Icc (1 : ℝ) R := ⟨by norm_num [R], le_rfl⟩
  exact (exitTime_eq_zero_iff hsR hg).mpr rfl

lemma flowU_at_exit_pos {g : ℝ → ℝ} {s0 : ℝ} (hs0 : s0 ∈ Ioo (1 : ℝ) R)
    (hg : HeatBudget g) : 0 < flowU g s0 (exitTime g s0) := by
  have hsIcc : s0 ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs0.1, le_of_lt hs0.2⟩
  have hT0pos : 0 < exitTime g s0 := exitTime_pos_of_mem_Ioo hs0 hg
  have hEq := globalState_eq_exitState hsIcc hg (exitTime g s0)
    ⟨le_of_lt hT0pos, le_rfl⟩
  have hU : (41 / 100 : ℝ) < outletU g s0 := (outlet_bounds hsIcc hg).2.2.2.1
  have hUeq : outletU g s0 =
      uSmall (exitState g s0 (exitTime g s0)).2 (Hfun g (exitTime g s0)) := by
    simp [outletU, outletJ, outletH, outletState, outletTime]
  unfold flowU
  rw [hEq]
  linarith

lemma exitTime_tendsto_at_R {g : ℝ → ℝ} (hg : HeatBudget g) :
    Tendsto (exitTime g) (𝓝[<] R) (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ => 3 * (R - s)) (𝓝[<] R) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ => 3 * (R - s)) R := by fun_prop
    have h0 : 3 * (R - R) = 0 := by ring
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT one_lt_R] with s hs
    exact exitTime_nonneg_of_mem ⟨le_of_lt hs.1, le_of_lt hs.2⟩ hg
  · filter_upwards [Ioo_mem_nhdsLT one_lt_R] with s hs
    have h := FirstExitSolution.T_div_three_le hg
      (exitTime_exitState_spec ⟨le_of_lt hs.1, le_of_lt hs.2⟩ hg)
    linarith

lemma jUp_tendsto_right_one : Tendsto jUp (𝓝[>] (1 : ℝ)) (𝓝 (jUp 1)) := by
  have h1mem : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
  have hwithin : Tendsto jUp (𝓝[Icc (1 : ℝ) R] 1) (𝓝 (jUp 1)) :=
    jUp_continuousOn.continuousWithinAt h1mem
  have hEq : 𝓝[Ioi (1 : ℝ)] 1 = 𝓝[Ioo (1 : ℝ) R] 1 := by
    have hmem : Iio R ∈ 𝓝 (1 : ℝ) := Iio_mem_nhds one_lt_R
    have h := nhdsWithin_restrict' (Ioi (1 : ℝ)) hmem
    rwa [Ioi_inter_Iio] at h
  have hle : 𝓝[Ioo (1 : ℝ) R] 1 ≤ 𝓝[Icc (1 : ℝ) R] 1 :=
    nhdsWithin_mono 1 (fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hle' : 𝓝[>] (1 : ℝ) ≤ 𝓝[Icc (1 : ℝ) R] 1 := by
    rw [show 𝓝[>] (1 : ℝ) = 𝓝[Ioi (1 : ℝ)] 1 from rfl, hEq]
    exact hle
  exact hwithin.mono_left hle'

lemma tendsto_globalState_right_one {g : ℝ → ℝ} (hg : HeatBudget g)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ Tmax) :
    Tendsto (fun s => globalState g s τ) (𝓝[>] (1 : ℝ))
      (𝓝 (globalState g 1 τ)) := by
  let C : ℝ := Real.exp ((globalLip : ℝ) * Tmax)
  let φ : ℝ → ℝ × ℝ := fun s => (s, jUp s)
  have hpair : Tendsto φ (𝓝[>] (1 : ℝ)) (𝓝 (φ 1)) := by
    have hsid : Tendsto (fun s : ℝ => s) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hpair' := hsid.prodMk jUp_tendsto_right_one
    simpa [φ, nhds_prod_eq] using hpair'
  have hdist0 : Tendsto (fun s : ℝ => dist (φ s) (φ 1)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => (φ 1 : ℝ × ℝ)) (𝓝[>] (1 : ℝ)) (𝓝 (φ 1)) :=
      tendsto_const_nhds
    have h := Filter.Tendsto.dist hpair hconst
    simpa using h
  have hbound : Tendsto (fun s : ℝ => dist (φ s) (φ 1) * C)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have h := hdist0.mul_const C
    simpa using h
  have hdistG : Tendsto (fun s : ℝ => dist (globalState g s τ) (globalState g 1 τ))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards with s
      exact dist_nonneg
    · filter_upwards [Ioo_mem_nhdsGT one_lt_R] with s hs
      have hsIcc : s ∈ Icc (1 : ℝ) R := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have h1Icc : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
      simpa [C, φ] using
        (globalState_dist_le (g := g) (hg := hg) hsIcc h1Icc τ
          ⟨hτ0, hτ⟩)
  exact tendsto_iff_dist_tendsto_zero.mpr hdistG

lemma exitTime_strictAntiOn_Ioo {g : ℝ → ℝ} (hg : HeatBudget g) :
    StrictAntiOn (exitTime g) (Ioo (1 : ℝ) R) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo (1 : ℝ) R)
  · intro x hx
    exact (exitTime_hasDerivAt hx hg).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (exitTime_hasDerivAt hx hg).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (exitEta_pos hx hg))
      (flowU_at_exit_pos hx hg)

lemma exitTime_tendsto_at_one {g : ℝ → ℝ} (hg : HeatBudget g) :
    Tendsto (exitTime g) (𝓝[>] (1 : ℝ)) (𝓝 (exitTime g 1)) := by
  let T1 : ℝ := exitTime g 1
  let S : Set ℝ := exitTime g '' Ioo (1 : ℝ) R
  have h1Icc : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
  have hT1pos : 0 < T1 := exitTime_pos_of_lt h1Icc hg (by norm_num [R])
  have hT1le : T1 ≤ Tmax := exitTime_le_Tmax_of_mem h1Icc hg
  have hne : (Ioo (1 : ℝ) R).Nonempty :=
    ⟨(1 + R) / 2, by constructor <;> norm_num [R]⟩
  have hanti : AntitoneOn (exitTime g) (Ioo (1 : ℝ) R) :=
    (exitTime_strictAntiOn_Ioo hg).antitoneOn
  have hSne : S.Nonempty := by
    rcases hne with ⟨s, hs⟩
    exact ⟨exitTime g s, s, hs, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Tmax, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    exact exitTime_le_Tmax_of_mem ⟨le_of_lt hs.1, le_of_lt hs.2⟩ hg
  have hLle : sSup S ≤ Tmax := csSup_le hSne (fun y hy => by
    rcases hy with ⟨s, hs, rfl⟩
    exact exitTime_le_Tmax_of_mem ⟨le_of_lt hs.1, le_of_lt hs.2⟩ hg)
  have hlim : Tendsto (exitTime g) (𝓝[>] (1 : ℝ)) (𝓝 (sSup S)) :=
    hanti.tendsto_nhdsWithin_Ioo_right hne hbdd
  have hLnonneg : 0 ≤ sSup S := by
    rcases hne with ⟨s, hs⟩
    have h0le : 0 ≤ exitTime g s :=
      exitTime_nonneg_of_mem ⟨le_of_lt hs.1, le_of_lt hs.2⟩ hg
    exact le_trans h0le (le_csSup hbdd ⟨s, hs, rfl⟩)
  have hLe : sSup S ≤ T1 := by
    by_contra hnot
    have hlt : T1 < sSup S := lt_of_not_ge hnot
    let T : ℝ := (T1 + sSup S) / 2
    have hT1T : T1 < T := by dsimp [T]; linarith
    have hTL : T < sSup S := by dsimp [T]; linarith
    have hTpos : 0 < T := lt_trans hT1pos hT1T
    have hTle : T ≤ Tmax := by linarith [hLle, hTL]
    have hev_gt : ∀ᶠ s in 𝓝[>] (1 : ℝ), T < exitTime g s :=
      (tendsto_order.1 hlim).1 T hTL
    have hcont : Tendsto (fun s : ℝ => (globalState g s T).1) (𝓝[>] (1 : ℝ))
        (𝓝 ((globalState g 1 T).1)) :=
      (continuous_fst.tendsto (globalState g 1 T)).comp
        (tendsto_globalState_right_one hg (le_of_lt hTpos) hTle)
    have hr1gt : R < (globalState g 1 T).1 :=
      globalState_r_gt_R_of_gt_exit h1Icc hg hT1T hTle
    have hev_Rlt : ∀ᶠ s in 𝓝[>] (1 : ℝ), R < (globalState g s T).1 :=
      (tendsto_order.1 hcont).1 R hr1gt
    have hev : ∀ᶠ s in 𝓝[>] (1 : ℝ),
        T < exitTime g s ∧ R < (globalState g s T).1 ∧ s ∈ Ioo (1 : ℝ) R :=
      hev_gt.and (hev_Rlt.and (Ioo_mem_nhdsGT one_lt_R))
    obtain ⟨s, hsT, hsR, hsIoo⟩ := hev.exists
    have hltR : (globalState g s T).1 < R :=
      globalState_r_lt_R_of_lt_exit ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩ hg
        (le_of_lt hTpos) hsT
    linarith
  have hGe : T1 ≤ sSup S := by
    by_contra hnot
    have hlt : sSup S < T1 := lt_of_not_ge hnot
    let T : ℝ := (sSup S + T1) / 2
    have hLT : sSup S < T := by dsimp [T]; linarith
    have hTT1 : T < T1 := by dsimp [T]; linarith
    have hTpos : 0 < T := lt_of_le_of_lt hLnonneg hLT
    have hTle : T ≤ Tmax := le_trans (le_of_lt hTT1) hT1le
    have hev_lt : ∀ᶠ s in 𝓝[>] (1 : ℝ), exitTime g s < T :=
      (tendsto_order.1 hlim).2 T hLT
    have hcont : Tendsto (fun s : ℝ => (globalState g s T).1) (𝓝[>] (1 : ℝ))
        (𝓝 ((globalState g 1 T).1)) :=
      (continuous_fst.tendsto (globalState g 1 T)).comp
        (tendsto_globalState_right_one hg (le_of_lt hTpos) hTle)
    have hr1lt : (globalState g 1 T).1 < R :=
      globalState_r_lt_R_of_lt_exit h1Icc hg (le_of_lt hTpos) hTT1
    have hev_Rlt : ∀ᶠ s in 𝓝[>] (1 : ℝ), (globalState g s T).1 < R :=
      (tendsto_order.1 hcont).2 R hr1lt
    have hev : ∀ᶠ s in 𝓝[>] (1 : ℝ),
        exitTime g s < T ∧ (globalState g s T).1 < R ∧ s ∈ Ioo (1 : ℝ) R :=
      hev_lt.and (hev_Rlt.and (Ioo_mem_nhdsGT one_lt_R))
    obtain ⟨s, hsT, hsR, hsIoo⟩ := hev.exists
    have hgtR : R < (globalState g s T).1 :=
      globalState_r_gt_R_of_gt_exit ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩ hg
        hsT hTle
    linarith
  have hEq : sSup S = T1 := le_antisymm hLe hGe
  rw [hEq] at hlim
  simpa [T1] using hlim

lemma exitTime_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (exitTime g) (Icc (1 : ℝ) R) := by
  have hRval : exitTime g R = 0 := exitTime_at_R hg
  have hR : ContinuousWithinAt (exitTime g) (Iio R) R := by
    change Tendsto (exitTime g) (𝓝[<] R) (𝓝 (exitTime g R))
    rw [hRval]
    exact exitTime_tendsto_at_R hg
  have hIicR : ContinuousWithinAt (exitTime g) (Iic R) R :=
    (continuousWithinAt_Iio_iff_Iic.mp hR)
  have h1 : ContinuousWithinAt (exitTime g) (Ioi (1 : ℝ)) 1 := by
    change Tendsto (exitTime g) (𝓝[>] (1 : ℝ)) (𝓝 (exitTime g 1))
    exact exitTime_tendsto_at_one hg
  have hIci1 : ContinuousWithinAt (exitTime g) (Ici (1 : ℝ)) 1 :=
    (continuousWithinAt_Ioi_iff_Ici.mp h1)
  intro x hx
  rcases lt_or_eq_of_le hx.1 with hx1 | hx1
  · rcases lt_or_eq_of_le hx.2 with hxR | hxR
    · exact (exitTime_hasDerivAt ⟨hx1, hxR⟩ hg).continuousAt.continuousWithinAt
    · subst hxR
      exact hIicR.mono (fun y hy => hy.2)
  · subst hx1
    exact hIci1.mono (fun y hy => hy.1)

lemma exitTime_strictAntiOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    StrictAntiOn (exitTime g) (Icc (1 : ℝ) R) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (1 : ℝ) R)
    (exitTime_continuousOn hg)
  intro x hx
  rw [interior_Icc] at hx
  rw [(exitTime_hasDerivAt hx hg).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (exitEta_pos hx hg))
    (flowU_at_exit_pos hx hg)

lemma exitTime_injOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    InjOn (exitTime g) (Icc (1 : ℝ) R) :=
  (exitTime_strictAntiOn hg).injOn

lemma exitTime_surjOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    SurjOn (exitTime g) (Icc (1 : ℝ) R) (Icc 0 (exitTime g 1)) := by
  intro t ht
  have hmem : t ∈ Icc (exitTime g R) (exitTime g 1) := by
    rw [exitTime_at_R hg]
    exact ht
  exact intermediate_value_Icc' (le_of_lt one_lt_R)
    (exitTime_continuousOn hg) hmem

/-! ### 由停留时间反演激波位置 -/

/-- 给定出口时刻 `t`，反演得到对应激波位置 `s`。 -/
noncomputable def shockFromTime (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Function.invFunOn (exitTime g) (Icc (1 : ℝ) R) t

lemma shockFromTime_mem {g : ℝ → ℝ} (hg : HeatBudget g) {t : ℝ}
    (ht : t ∈ Icc 0 (exitTime g 1)) :
    shockFromTime g t ∈ Icc (1 : ℝ) R :=
  (exitTime_surjOn hg).mapsTo_invFunOn ht

lemma exitTime_shockFromTime {g : ℝ → ℝ} (hg : HeatBudget g) {t : ℝ}
    (ht : t ∈ Icc 0 (exitTime g 1)) :
    exitTime g (shockFromTime g t) = t :=
  (exitTime_surjOn hg).rightInvOn_invFunOn ht

lemma shockFromTime_exitTime {g : ℝ → ℝ} (hg : HeatBudget g) {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) :
    shockFromTime g (exitTime g s) = s :=
  (exitTime_injOn hg).leftInvOn_invFunOn hs

lemma shockFromTime_zero {g : ℝ → ℝ} (hg : HeatBudget g) :
    shockFromTime g 0 = R := by
  have hsR : R ∈ Icc (1 : ℝ) R := ⟨by norm_num [R], le_rfl⟩
  have h := shockFromTime_exitTime (g := g) hg hsR
  rwa [exitTime_at_R hg] at h

lemma shockFromTime_tstar {g : ℝ → ℝ} (hg : HeatBudget g) :
    shockFromTime g (exitTime g 1) = 1 := by
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
  exact shockFromTime_exitTime hg h1

lemma shockFromTime_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (shockFromTime g) (Icc 0 (exitTime g 1)) := by
  intro t0 ht0
  let s0 : ℝ := shockFromTime g t0
  have hs0 : s0 ∈ Icc (1 : ℝ) R := shockFromTime_mem hg ht0
  have ht0_eq : exitTime g s0 = t0 := exitTime_shockFromTime hg ht0
  have hgoal : Tendsto (shockFromTime g) (𝓝[Icc 0 (exitTime g 1)] t0) (𝓝 s0) := by
    rw [tendsto_order]
    constructor
    · intro b hb
      by_cases hb1 : b < 1
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact lt_of_lt_of_le hb1 (shockFromTime_mem hg ht).1
      · push Not at hb1
        have hbR : b ≤ R := le_trans (le_of_lt hb) hs0.2
        have hb_mem : b ∈ Icc (1 : ℝ) R := ⟨hb1, hbR⟩
        have htb : t0 < exitTime g b := by
          rw [← ht0_eq]
          exact (exitTime_strictAntiOn hg).lt_iff_gt hs0 hb_mem |>.mpr hb
        let ε : ℝ := exitTime g b - t0
        have hε : 0 < ε := sub_pos.mpr htb
        have hmem : Ioo (t0 - ε / 2) (t0 + ε / 2) ∈ 𝓝 t0 :=
          Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htIcc
        have ht_lt : t < exitTime g b := by
          have hlt := ht.2
          dsimp [ε] at hlt
          linarith
        have ht_eq : exitTime g (shockFromTime g t) = t :=
          exitTime_shockFromTime hg htIcc
        exact ((exitTime_strictAntiOn hg).lt_iff_gt
          (shockFromTime_mem hg htIcc) hb_mem).mp (by rw [ht_eq]; exact ht_lt)
    · intro b hb
      by_cases hbR : R < b
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact lt_of_le_of_lt (shockFromTime_mem hg ht).2 hbR
      · push Not at hbR
        have hb1 : 1 ≤ b := le_trans hs0.1 (le_of_lt hb)
        have hb_mem : b ∈ Icc (1 : ℝ) R := ⟨hb1, hbR⟩
        have ht_b : exitTime g b < t0 := by
          rw [← ht0_eq]
          exact (exitTime_strictAntiOn hg).lt_iff_gt hb_mem hs0 |>.mpr hb
        let ε : ℝ := t0 - exitTime g b
        have hε : 0 < ε := sub_pos.mpr ht_b
        have hmem : Ioo (t0 - ε / 2) (t0 + ε / 2) ∈ 𝓝 t0 :=
          Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htIcc
        have ht_gt : exitTime g b < t := by
          have hlt := ht.1
          dsimp [ε] at hlt
          linarith
        have ht_eq : exitTime g (shockFromTime g t) = t :=
          exitTime_shockFromTime hg htIcc
        exact ((exitTime_strictAntiOn hg).lt_iff_gt hb_mem
          (shockFromTime_mem hg htIcc)).mp (by rw [ht_eq]; exact ht_gt)
  exact hgoal

/-! ### 出口状态与出口压力的连续性 -/

private lemma globalState_time_lipschitz {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g)
    {t1 t2 : ℝ} (ht1 : t1 ∈ Icc 0 Tmax) (ht2 : t2 ∈ Icc 0 Tmax) :
    dist (globalState g s t1) (globalState g s t2) ≤ 23 * |t1 - t2| := by
  have hmain : ∀ a b : ℝ, a ≤ b → a ∈ Icc 0 Tmax → b ∈ Icc 0 Tmax →
      ‖globalState g s b - globalState g s a‖ ≤ 23 * (b - a) := by
    intro a b hab ha hb
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := globalState g s) (f' := fun x => globalVec g x (globalState g s x))
      (a := a) (b := b) (C := 23)
      (fun x hx => by
        have hxmax : x ∈ Icc 0 Tmax := ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        exact (globalState_hasDerivWithinAt hs hg hxmax).mono
          (fun y hy => ⟨le_trans ha.1 hy.1, le_trans hy.2 hb.2⟩))
      (fun x hx => by
        have hxmax : x ∈ Icc 0 Tmax :=
          ⟨le_trans ha.1 hx.1, le_trans (le_of_lt hx.2) hb.2⟩
        exact globalVec_norm_le hg hxmax _)
      b ⟨hab, le_rfl⟩
    simpa [Real.norm_eq_abs] using h
  rcases le_total t1 t2 with hle | hle
  · have h := hmain t1 t2 hle ht1 ht2
    have habs : |t1 - t2| = t2 - t1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    rw [dist_comm, dist_eq_norm, habs]
    exact h
  · have h := hmain t2 t1 hle ht2 ht1
    have habs : |t1 - t2| = t1 - t2 := abs_of_nonneg (sub_nonneg.mpr hle)
    rw [dist_eq_norm, habs]
    exact h

lemma globalState_continuousOn_prod {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (fun p : ℝ × ℝ => globalState g p.1 p.2)
      (Icc (1 : ℝ) R ×ˢ Icc 0 Tmax) := by
  intro p0 hp0
  rcases p0 with ⟨s0, t0⟩
  rcases hp0 with ⟨hs0mem, ht0mem⟩
  let C : ℝ := Real.exp ((globalLip : ℝ) * Tmax)
  let P : Set (ℝ × ℝ) := Icc (1 : ℝ) R ×ˢ Icc 0 Tmax
  have hgoal : Tendsto (fun p : ℝ × ℝ => globalState g p.1 p.2)
      (𝓝[P] (s0, t0)) (𝓝 (globalState g s0 t0)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    let B : ℝ × ℝ → ℝ := fun p =>
      dist ((p.1, jUp p.1) : ℝ × ℝ) ((s0, jUp s0)) * C + 23 * |p.2 - t0|
    have hB : Tendsto B (𝓝[P] (s0, t0)) (𝓝 0) := by
      have hcont1 : ContinuousOn
          (fun p : ℝ × ℝ => dist ((p.1, jUp p.1) : ℝ × ℝ) ((s0, jUp s0))) P := by
        have hfst : ContinuousOn (fun p : ℝ × ℝ => p.1) P := continuous_fst.continuousOn
        have hj : ContinuousOn (fun p : ℝ × ℝ => jUp p.1) P :=
          jUp_continuousOn.comp hfst (fun p hp => hp.1)
        have hpairC : ContinuousOn
            (fun p : ℝ × ℝ => ((p.1, jUp p.1) : ℝ × ℝ)) P := hfst.prodMk hj
        have hpair2 : ContinuousOn (fun p : ℝ × ℝ =>
            (((p.1, jUp p.1) : ℝ × ℝ), ((s0, jUp s0) : ℝ × ℝ))) P :=
          hpairC.prodMk continuousOn_const
        exact continuous_dist.comp_continuousOn hpair2
      have h1 : Tendsto
          (fun p : ℝ × ℝ => dist ((p.1, jUp p.1) : ℝ × ℝ) ((s0, jUp s0)))
          (𝓝[P] (s0, t0)) (𝓝 0) := by
        have h := hcont1 (s0, t0) ⟨hs0mem, ht0mem⟩
        have hT : Tendsto
            (fun p : ℝ × ℝ => dist ((p.1, jUp p.1) : ℝ × ℝ) ((s0, jUp s0)))
            (𝓝[P] (s0, t0))
            (𝓝 (dist ((s0, jUp s0) : ℝ × ℝ) ((s0, jUp s0)))) := h
        simpa using hT
      have h2 : Tendsto (fun p : ℝ × ℝ => |p.2 - t0|) (𝓝[P] (s0, t0)) (𝓝 0) := by
        have hcont : ContinuousAt (fun p : ℝ × ℝ => |p.2 - t0|) (s0, t0) := by
          fun_prop
        have h := hcont.tendsto.mono_left
          (nhdsWithin_le_nhds (a := (s0, t0)) (s := P))
        simpa using h
      have h := (h1.mul_const C).add (h2.const_mul 23)
      simpa [B] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
    · filter_upwards with p
      exact dist_nonneg
    · filter_upwards [self_mem_nhdsWithin] with p hp
      rcases hp with ⟨hs, ht⟩
      have h1 := globalState_dist_le (g := g) (hg := hg) hs hs0mem p.2 ht
      have h2 := globalState_time_lipschitz hs0mem hg ht ht0mem
      have htri := dist_triangle (globalState g p.1 p.2)
        (globalState g s0 p.2) (globalState g s0 t0)
      calc
        dist (globalState g p.1 p.2) (globalState g s0 t0)
            ≤ dist (globalState g p.1 p.2) (globalState g s0 p.2) +
                dist (globalState g s0 p.2) (globalState g s0 t0) := htri
        _ ≤ B p := by
          dsimp [B, C]
          exact add_le_add h1 h2
  exact hgoal

lemma exitState_exitTime_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (fun s => exitState g s (exitTime g s)) (Icc (1 : ℝ) R) := by
  have hmap : MapsTo (fun s : ℝ => (s, exitTime g s)) (Icc (1 : ℝ) R)
      (Icc (1 : ℝ) R ×ˢ Icc 0 Tmax) := by
    intro s hs
    exact ⟨hs, ⟨exitTime_nonneg_of_mem hs hg, exitTime_le_Tmax_of_mem hs hg⟩⟩
  have hcurve : ContinuousOn (fun s : ℝ => (s, exitTime g s)) (Icc (1 : ℝ) R) :=
    continuousOn_id.prodMk (exitTime_continuousOn hg)
  have hcomp := (globalState_continuousOn_prod hg).comp hcurve hmap
  refine hcomp.congr (g := fun s => exitState g s (exitTime g s)) ?_
  intro s hs
  exact (globalState_eq_exitState hs hg (exitTime g s)
    ⟨exitTime_nonneg_of_mem hs hg, le_rfl⟩).symm

lemma outletJ_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (outletJ g) (Icc (1 : ℝ) R) := by
  have h := (exitState_exitTime_continuousOn hg).snd
  refine h.congr (g := outletJ g) ?_
  intro s _
  simp [outletJ, outletState, outletTime]

lemma outletH_mem_Hbox {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R)
    (hg : HeatBudget g) : outletH g s ∈ Hbox := by
  have h := Hfun_bounds hg (exitTime_nonneg_of_mem hs hg)
  simpa [outletH, outletTime, Hbox, hLo, hHi] using h

lemma outletJ_mem_Jbox {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R)
    (hg : HeatBudget g) : outletJ g s ∈ Jbox := by
  have h := outlet_bounds hs hg
  have hval : (343 / 100 : ℝ) < jHi := by norm_num [jHi]
  exact ⟨h.1, le_of_lt (lt_trans h.2.1 hval)⟩

lemma outletH_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (outletH g) (Icc (1 : ℝ) R) := by
  have hcomp := (Hfun_continuousOn hg (le_of_lt Tmax_pos)).comp
    (exitTime_continuousOn hg)
    (fun s hs => ⟨exitTime_nonneg_of_mem hs hg, exitTime_le_Tmax_of_mem hs hg⟩)
  refine hcomp.congr (g := outletH g) ?_
  intro s _
  simp [outletH, outletTime]

lemma outletU_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (outletU g) (Icc (1 : ℝ) R) := by
  have hJ := outletJ_continuousOn hg
  have hH := outletH_continuousOn hg
  have hpair : ContinuousOn (fun s => (outletJ g s, outletH g s)) (Icc (1 : ℝ) R) :=
    hJ.prodMk hH
  have hcomp := contDiffOn_uSmallPair.continuousOn.comp hpair
    (fun s hs => ⟨outletJ_mem_Jbox hs hg, outletH_mem_Hbox hs hg⟩)
  refine hcomp.congr (g := outletU g) ?_
  intro s _
  simp [outletU, uSmallPair]

lemma outletPressure_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (outletPressure g) (Icc (1 : ℝ) R) := by
  have hW : ContinuousOn (fun s => outletJ g s - outletU g s) (Icc (1 : ℝ) R) :=
    (outletJ_continuousOn hg).sub (outletU_continuousOn hg)
  have h : ContinuousOn (fun s => (m / R ^ 2) * (outletJ g s - outletU g s))
      (Icc (1 : ℝ) R) :=
    (continuousOn_const (c := m / R ^ 2)).mul hW
  refine h.congr (g := outletPressure g) ?_
  intro s _
  simp [outletPressure, outletW]

/-- 出口压力沿停留时间参数化的曲线 `t ↦ P(t)`。 -/
noncomputable def pressureProfile (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  outletPressure g (shockFromTime g t)

lemma pressureProfile_continuousOn {g : ℝ → ℝ} (hg : HeatBudget g) :
    ContinuousOn (pressureProfile g) (Icc 0 (exitTime g 1)) := by
  exact (outletPressure_continuousOn hg).comp (shockFromTime_continuousOn hg)
    (fun t ht => shockFromTime_mem hg ht)

lemma pressureProfile_zero {g : ℝ → ℝ} (hg : HeatBudget g) :
    pressureProfile g 0 = P_f := by
  unfold pressureProfile
  rw [shockFromTime_zero hg, outletPressure_at_R hg]

lemma pressureProfile_tstar {g : ℝ → ℝ} (hg : HeatBudget g) :
    pressureProfile g (exitTime g 1) = outletPressure g 1 := by
  simp [pressureProfile, shockFromTime_tstar hg]

/-! ### 反函数与条件化的压力导数 -/

lemma shockFromTime_mem_Ioo {g : ℝ → ℝ} (hg : HeatBudget g) {t0 : ℝ}
    (ht0 : t0 ∈ Ioo 0 (exitTime g 1)) :
    shockFromTime g t0 ∈ Ioo (1 : ℝ) R := by
  have ht0Icc : t0 ∈ Icc 0 (exitTime g 1) := ⟨le_of_lt ht0.1, le_of_lt ht0.2⟩
  have hs0mem := shockFromTime_mem hg ht0Icc
  have ht_eq := exitTime_shockFromTime hg ht0Icc
  constructor
  · rcases lt_or_eq_of_le hs0mem.1 with h | h
    · exact h
    · exfalso
      have hT : t0 = exitTime g 1 := by
        rw [← ht_eq, h.symm]
      linarith [ht0.2]
  · rcases lt_or_eq_of_le hs0mem.2 with h | h
    · exact h
    · exfalso
      have hT : t0 = 0 := by
        rw [← ht_eq, h, exitTime_at_R hg]
      linarith [ht0.1]

lemma shockFromTime_hasDerivAt {g : ℝ → ℝ} (hg : HeatBudget g)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo 0 (exitTime g 1)) :
    HasDerivAt (shockFromTime g)
      (-(outletU g (shockFromTime g t0)) / exitEta g (shockFromTime g t0)) t0 := by
  let s0 : ℝ := shockFromTime g t0
  have ht0Icc : t0 ∈ Icc 0 (exitTime g 1) := ⟨le_of_lt ht0.1, le_of_lt ht0.2⟩
  have hs0mem : s0 ∈ Icc (1 : ℝ) R := shockFromTime_mem hg ht0Icc
  have hs0 : s0 ∈ Ioo (1 : ℝ) R := shockFromTime_mem_Ioo hg ht0
  have hflowU : flowU g s0 (exitTime g s0) = outletU g s0 := by
    unfold flowU outletU outletJ outletH outletState outletTime
    rw [globalState_eq_exitState hs0mem hg (exitTime g s0)
      ⟨exitTime_nonneg_of_mem hs0mem hg, le_rfl⟩]
  have hUpos : 0 < outletU g s0 := by
    have h := (outlet_bounds hs0mem hg).2.2.2.1
    linarith
  let D : ℝ := -(exitEta g s0) / flowU g s0 (exitTime g s0)
  have hD : HasDerivAt (exitTime g) D s0 := exitTime_hasDerivAt hs0 hg
  have hDne : D ≠ 0 := by
    dsimp [D]
    exact div_ne_zero (ne_of_lt (neg_lt_zero.mpr (exitEta_pos hs0 hg)))
      (ne_of_gt (flowU_at_exit_pos hs0 hg))
  have hcont : ContinuousAt (shockFromTime g) t0 := by
    have hc := shockFromTime_continuousOn hg t0 ht0Icc
    exact hc.continuousAt (Icc_mem_nhds ht0.1 ht0.2)
  have hcomp : (exitTime g) ∘ (shockFromTime g) =ᶠ[𝓝 t0] id := by
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with t ht
    change exitTime g (shockFromTime g t) = t
    exact exitTime_shockFromTime hg ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have h := HasDerivAt.of_comp_left hcont hD (hasDerivAt_id t0) hDne hcomp
  have hDval : (1 : ℝ) / D = -(outletU g s0) / exitEta g s0 := by
    dsimp [D]
    rw [hflowU]
    have heta : exitEta g s0 ≠ 0 := (exitEta_pos hs0 hg).ne'
    have hUne : outletU g s0 ≠ 0 := hUpos.ne'
    field_simp [heta, hUne]
  simpa [hDval] using h

private lemma hasDerivAt_uSmall_comp {Jv Hv : ℝ → ℝ} {t J' H' : ℝ}
    (hJ : HasDerivAt Jv J' t) (hH : HasDerivAt Hv H' t)
    (hrad : 0 < (Jv t) ^ 2 - 4 * A * b * (Hv t)) :
    HasDerivAt (fun τ => uSmall (Jv τ) (Hv τ))
      (-(uSmall (Jv t) (Hv t) / dDisc (Jv t) (Hv t)) * J' +
        (b / dDisc (Jv t) (Hv t)) * H') t := by
  let Rfun : ℝ → ℝ :=
    (fun τ => Jv τ * Jv τ) - fun τ => (4 * A * b) * Hv τ
  have hR : HasDerivAt Rfun (2 * Jv t * J' - 4 * A * b * H') t := by
    have hsq : HasDerivAt (fun τ => Jv τ * Jv τ) (2 * Jv t * J') t := by
      have h := hJ.mul hJ
      exact h.congr_deriv (by ring)
    have hlin : HasDerivAt (fun τ => (4 * A * b) * Hv τ) ((4 * A * b) * H') t :=
      hH.const_mul (4 * A * b)
    have h := hsq.sub hlin
    have h' : HasDerivAt Rfun (2 * Jv t * J' - (4 * A * b) * H') t := h
    exact h'.congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun τ => Real.sqrt (Rfun τ))
      ((2 * Jv t * J' - 4 * A * b * H') / (2 * Real.sqrt (Rfun t))) t :=
    hR.sqrt (ne_of_gt (by
      have hval : Rfun t = (Jv t) ^ 2 - 4 * A * b * (Hv t) := by
        simp [Rfun, pow_two]
      rwa [hval]))
  have hnum : HasDerivAt (fun τ => Jv τ - Real.sqrt (Rfun τ))
      (J' - (2 * Jv t * J' - 4 * A * b * H') / (2 * Real.sqrt (Rfun t))) t :=
    hJ.sub hsqrt
  have hu := hnum.div_const (2 * A)
  have hfun : (fun τ => uSmall (Jv τ) (Hv τ)) =
      fun τ => (Jv τ - Real.sqrt (Rfun τ)) / (2 * A) := by
    funext τ
    simp [uSmall, dDisc, Rfun, pow_two]
  rw [hfun]
  refine hu.congr_deriv ?_
  have hdne : Real.sqrt (Rfun t) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by
      have hval : Rfun t = (Jv t) ^ 2 - 4 * A * b * (Hv t) := by
        simp [Rfun, pow_two]
      rwa [hval]))
  have hA : A ≠ 0 := by norm_num [A]
  have huval : uSmall (Jv t) (Hv t) = (Jv t - Real.sqrt (Rfun t)) / (2 * A) := by
    simp [uSmall, dDisc, Rfun, pow_two]
  have hdval : dDisc (Jv t) (Hv t) = Real.sqrt (Rfun t) := by
    simp [dDisc, Rfun, pow_two]
  rw [huval, hdval]
  field_simp [hA, hdne]
  ring

lemma outletH_comp_shock_hasDerivAt {g : ℝ → ℝ} (hg : HeatBudget g)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo 0 (exitTime g 1)) :
    HasDerivAt (fun t => outletH g (shockFromTime g t)) (g t0) t0 := by
  have hEq : (fun t => outletH g (shockFromTime g t)) =ᶠ[𝓝 t0] Hfun g := by
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with t ht
    simp [outletH, outletTime,
      exitTime_shockFromTime hg ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
  exact (Hfun_hasDerivAt hg ht0.1).congr_of_eventuallyEq hEq

/-- 出口处的 `F=2(J-u)/R`。 -/
def exitF (g : ℝ → ℝ) (s : ℝ) : ℝ := 2 * outletW g s / R

/-- 出口处的 `β=B_e/η_e`。 -/
def exitBeta (g : ℝ → ℝ) (s : ℝ) : ℝ := exitB g s / exitEta g s

/-- 出口处的 `Γ=(H+u²/2)(F-β)`。 -/
def exitGamma (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (outletH g s + (outletU g s) ^ 2 / 2) * (exitF g s - exitBeta g s)

/-- 压力导数公式的条件化接口。

唯一未证的分析前提是：`outletJ` 在出口参数 `s0=shockFromTime g t0` 处可微，
且导数恰为 `B_e-F_e η_e`（即“出口曲线的 `Y_e` 导数”）。一旦该前提给出，
下面的证明完全由链式法则、`uSmall` 的隐式微分与 `pressure_rate_identity` 得到论文公式。 -/
theorem pressureProfile_hasDerivAt_of_exitJ {g : ℝ → ℝ} (hg : HeatBudget g)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo 0 (exitTime g 1))
    (hJ : HasDerivAt (fun s => outletJ g s)
      (exitB g (shockFromTime g t0) - exitF g (shockFromTime g t0) *
        exitEta g (shockFromTime g t0))
      (shockFromTime g t0)) :
    HasDerivAt (pressureProfile g)
      (m * b /
          (R ^ 2 * dDisc (outletJ g (shockFromTime g t0))
            (outletH g (shockFromTime g t0))) *
        (exitGamma g (shockFromTime g t0) - g t0)) t0 := by
  let s0 : ℝ := shockFromTime g t0
  have ht0Icc : t0 ∈ Icc 0 (exitTime g 1) := ⟨le_of_lt ht0.1, le_of_lt ht0.2⟩
  have hs0mem : s0 ∈ Icc (1 : ℝ) R := shockFromTime_mem hg ht0Icc
  have hs0 : s0 ∈ Ioo (1 : ℝ) R := shockFromTime_mem_Ioo hg ht0
  have hJ' : HasDerivAt (fun s => outletJ g s)
      (exitB g s0 - exitF g s0 * exitEta g s0) s0 := hJ
  have hshock := shockFromTime_hasDerivAt hg ht0
  let u : ℝ := outletU g s0
  let H : ℝ := outletH g s0
  let J : ℝ := outletJ g s0
  let d : ℝ := dDisc J H
  let F : ℝ := exitF g s0
  let β : ℝ := exitBeta g s0
  let Jdot : ℝ := u * (F - β)
  let udot : ℝ := -(u / d) * Jdot + (b / d) * g t0
  let Pdot : ℝ := m / R ^ 2 * (Jdot - udot)
  let Je : ℝ → ℝ := fun t => outletJ g (shockFromTime g t)
  let He : ℝ → ℝ := fun t => outletH g (shockFromTime g t)
  let Ue : ℝ → ℝ := fun t => uSmall (Je t) (He t)
  have hu_pos : 0 < u := by
    have h := (outlet_bounds hs0mem hg).2.2.2.1
    dsimp [u]
    linarith
  have hd_pos : 0 < d := by
    have h := (outlet_bounds hs0mem hg).2.2.1
    dsimp [d, J, H]
    linarith
  have hJe_t : HasDerivAt Je Jdot t0 := by
    have h := hJ'.comp t0 hshock
    change HasDerivAt ((fun s => outletJ g s) ∘ shockFromTime g) Jdot t0
    refine h.congr_deriv ?_
    simp only [Jdot, F, β, exitF, exitBeta, u, s0]
    have heta : exitEta g (shockFromTime g t0) ≠ 0 := by
      have h := (exitEta_pos hs0 hg).ne'
      simpa [s0] using h
    field_simp [heta]
    ring
  have hHe_t : HasDerivAt He (g t0) t0 := outletH_comp_shock_hasDerivAt hg ht0
  have hJ0 : Je t0 = J := by simp [Je, J, s0]
  have hH0 : He t0 = H := by simp [He, H, s0]
  have hrad : 0 < J ^ 2 - 4 * A * b * H := by
    have h := radicand_pos_of_mem_Jbox (outletJ_mem_Jbox hs0mem hg)
      (outletH_mem_Hbox hs0mem hg)
    simpa [J, H] using h
  have hUe_t : HasDerivAt Ue udot t0 := by
    have h := hasDerivAt_uSmall_comp (Jv := Je) (Hv := He) (t := t0)
      (J' := Jdot) (H' := g t0) hJe_t hHe_t (by simpa [hJ0, hH0] using hrad)
    have hu0 : uSmall (Je t0) (He t0) = u := by
      rw [hJ0, hH0]
      rfl
    have hd0 : dDisc (Je t0) (He t0) = d := by
      rw [hJ0, hH0]
    rw [hu0, hd0] at h
    simpa [udot] using h
  let Pfun : ℝ → ℝ := fun t => m / R ^ 2 * (Je t - Ue t)
  have hPfun : HasDerivAt Pfun Pdot t0 := by
    have h := (hJe_t.sub hUe_t).const_mul (m / R ^ 2)
    simpa [Pfun, Pdot] using h
  have hprof : HasDerivAt (pressureProfile g) Pdot t0 := by
    have hfun : Pfun = pressureProfile g := by
      funext t
      simp [Pfun, pressureProfile, outletPressure, outletW, Je, He, Ue, outletU]
    rwa [hfun] at hPfun
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hRne : R ≠ 0 := ne_of_gt R_pos
  have hquad : A * u ^ 2 - J * u + b * H = 0 := by
    have h := smallRoot_satisfies_quadratic J H (le_of_lt hrad)
    simpa [u, J, H, outletU] using h
  have hrel : J = A * u + b * H / u := by
    field_simp [hu_ne]
    nlinarith [hquad]
  have hddef : d = J - 2 * A * u := by
    have h := (d_eq_J_sub_two_mul_A_u J H).symm
    simpa [d, u, J, H, outletU] using h
  have hrate := pressure_rate_identity u H J d F β (g t0) Jdot (g t0) udot
    (Jdot - udot) Pdot hu_ne hd_ne hRne hrel hddef rfl rfl rfl rfl rfl
  have hPdot_eq : Pdot =
      m * b /
          (R ^ 2 * dDisc (outletJ g (shockFromTime g t0))
            (outletH g (shockFromTime g t0))) *
        (exitGamma g (shockFromTime g t0) - g t0) := by
    simpa [exitGamma, exitF, exitBeta, d, J, H, u, F, β, s0] using hrate
  rwa [hPdot_eq] at hprof

end TransonicReaction
