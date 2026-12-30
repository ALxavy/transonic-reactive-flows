import TransonicVerification.Model.ExitCurve
import TransonicVerification.Model.ShortTimeBounds

/-!
# 引理 2.4 第二部分：阈值导数的条件化二阶变分接口

本模块把论文式 (2.4.12) 的二阶变分方程、出口阈值 `Γ` 及其导数
`Γ̇=(Ψ+u²)Λ²-Ψu(𝓛-E)` 写成显式的条件化接口。

与一阶变分不同，这里**不**从常数变易/参数流重新证明二阶可微性：
`SecondVariationData` 把 `E=β_s/η` 的存在性、初值与沿轨道方程作为显式前提；
`ExitGammaData` 再把出口曲线上一阶量 `J_e,β_e` 对初值 `s` 的导数作为前提。
一旦后续证明这些分析事实，即可实例化本文件的定理；本文件不隐藏这些缺口。
`|E(T)|<3` 也作为显式前提；本文件没有从二阶方程证明它。

主要声明：
* `psiVal`, `lambdaVal`, `gammaVal`, `gammaRate`：`Ψ,Λ,Γ,Γ̇` 的标量定义；
* `varLr`, `varLJ`：`𝓛` 对 `r,J` 的偏导（固定 `H,β`）；
* `SecondVariationData`：二阶变分方程 (2.4.12) 与初值 `E(s)=j''(s)`；
* `ExitGammaData`：出口曲线导数关系；
* `shortTime_gammaRate_bounds`：短时假设下 `0<Γ̇<90` 的纯标量界；
* `ExitGammaData.hasDerivAt_exitGammaProfile`：在上述接口下证明
  `d/dt Γ(t)=gammaRate …`；
* `ExitGammaData.shortTime_gammaDot_bounds`：导数公式、`0<Γ̇` 与 `Γ̇<90` 的合并形式。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

/-! ### 阈值与导数的标量定义 -/

/-- 论文中的 `Ψ=H+u²/2`。 -/
def psiVal (H u : ℝ) : ℝ := H + u ^ 2 / 2

/-- 论文中的 `Λ=F-β`。 -/
def lambdaVal (F β : ℝ) : ℝ := F - β

/-- 论文中的阈值 `Γ=ΨΛ`。 -/
def gammaVal (H u F β : ℝ) : ℝ := psiVal H u * lambdaVal F β

/-- 阈值导数公式 `Γ̇=(Ψ+u²)Λ²-Ψu(𝓛-E)`。 -/
def gammaRate (H u F β L E : ℝ) : ℝ :=
  (psiVal H u + u ^ 2) * (lambdaVal F β) ^ 2 - psiVal H u * u * (L - E)

/-- 出口曲线上按时间参数化的阈值
`t ↦ (H(t)+u(t)²/2)(F(t)-β(t))`，其中 `u(t)` 是出口状态的速度。 -/
noncomputable def exitGammaProfile (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  gammaVal (Hfun g t) (outletU g (shockFromTime g t))
    (exitF g (shockFromTime g t)) (exitBeta g (shockFromTime g t))

/-! ### `𝓛` 对 `r,J` 的偏导 -/

/-- `∂𝓛/∂r`（固定 `J,H,β`）。 -/
def varLr (r Jv Hv β : ℝ) : ℝ :=
  -varA1 r Jv Hv * β / r + 4 * varW Jv Hv / r ^ 3

/-- `∂𝓛/∂J`（固定 `r,H,β`），其中用到 `u_J=-u/d`、`d_J=J/d`。 -/
def varLJ (r Jv Hv β : ℝ) : ℝ :=
  -varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2) * β
    - 2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2
    - β ^ 2 * Jv / (dDisc Jv Hv) ^ 3

/-! ### 式 (2.4.12) 的二阶变分方程 -/

/-- 上游斜率对初值的二阶导数 `j''(s)`，即 `E(0)`。 -/
def jUpSecondDeriv (s : ℝ) : ℝ := deriv (fun x => deriv jUp x) s

/-- 二阶变分方程的右端（沿波后时间 `τ`）：
`u[(a₁+3β/d)E+𝓛_r+β𝓛_J-β𝓛/d]`。 -/
def secondVariationDot (r Jv Hv β E : ℝ) : ℝ :=
  uSmall Jv Hv *
    ((varA1 r Jv Hv + 3 * β / dDisc Jv Hv) * E + varLr r Jv Hv β
      + β * varLJ r Jv Hv β - β * varL r Jv Hv β / dDisc Jv Hv)

/-- 条件化的二阶变分数据：在一阶 `SensitivityData` 之上加入
`E` 的初值、连续性与式 (2.4.12)。`E` 在此由方程刻画；它与真实
`β_s/η` 的识别属于后续参数流工作，不在本结构内冒充已证。 -/
structure SecondVariationData (s T : ℝ) (g : ℝ → ℝ)
    (r J η B E : ℝ → ℝ) : Prop extends SensitivityData s T g r J η B where
  hE_cont : ContinuousOn E (Set.Icc 0 T)
  hE0 : E 0 = jUpSecondDeriv s
  hE_ode : ∀ τ ∈ Set.Ioo 0 T,
    HasDerivWithinAt E
      (secondVariationDot (r τ) (J τ) (Hfun g τ) (B τ / η τ) (E τ))
      (Set.Icc 0 T) τ

/-- 出口曲线上的条件化接口。

`hJderiv` 与 `hBetaderiv` 是论文中出口曲线一阶量的总导数：
`dJ_e/ds=B_e-F_e η_e`，`dβ_e/ds=η_e(E_e-𝓛_e)`。
最后一条把 `E_e=β_s/η` 的偏导数与 `β_τ=u𝓛` 合并成沿出口曲线的总导数。 -/
structure ExitGammaData (g : ℝ → ℝ) (s0 T : ℝ)
    (r J η B E : ℝ → ℝ) : Prop where
  hsecond : SecondVariationData s0 T g r J η B E
  hT : T = exitTime g s0
  hrT : r T = R
  hJeq : outletJ g s0 = J T
  hEtaEq : exitEta g s0 = η T
  hBEq : exitB g s0 = B T
  hJderiv : HasDerivAt (fun s => outletJ g s)
    (B T - varF (r T) (J T) (Hfun g T) * η T) s0
  hBetaderiv : HasDerivAt (fun s => exitBeta g s)
    (η T * (E T - varL (r T) (J T) (Hfun g T) (B T / η T))) s0

/-! ### `𝓛` 的显式偏导数 -/

lemma varL_hasDerivAt_r {r Jv Hv β : ℝ} (hr : r ≠ 0) (hd : 0 < dDisc Jv Hv) :
    HasDerivAt (fun x : ℝ => varL x Jv Hv β) (varLr r Jv Hv β) r := by
  have hdne : dDisc Jv Hv ≠ 0 := hd.ne'
  have h1 : HasDerivAt (fun x : ℝ => 2 * b * uSmall Jv Hv / (x * dDisc Jv Hv))
      (-(2 * b * uSmall Jv Hv) / (r ^ 2 * dDisc Jv Hv)) r := by
    have hden : HasDerivAt (fun x : ℝ => x * dDisc Jv Hv) (dDisc Jv Hv) r := by
      simpa using (hasDerivAt_id r).mul_const (dDisc Jv Hv)
    have h := (hasDerivAt_const r (2 * b * uSmall Jv Hv)).div hden
      (by simpa using mul_ne_zero hr hdne)
    refine h.congr_deriv ?_
    field_simp [hr, hdne]
    ring
  have h2 : HasDerivAt (fun x : ℝ => -2 * (Jv - uSmall Jv Hv) / x ^ 2)
      (4 * (Jv - uSmall Jv Hv) / r ^ 3) r := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    have h := (hasDerivAt_const r (-2 * (Jv - uSmall Jv Hv))).div hpow (pow_ne_zero 2 hr)
    refine h.congr_deriv ?_
    field_simp [hr]
    ring
  have hsum : HasDerivAt
      (fun x : ℝ => (2 * b * uSmall Jv Hv / (x * dDisc Jv Hv)) * β +
        (-2 * (Jv - uSmall Jv Hv) / x ^ 2) + β ^ 2 / dDisc Jv Hv)
      (-(2 * b * uSmall Jv Hv) / (r ^ 2 * dDisc Jv Hv) * β +
        4 * (Jv - uSmall Jv Hv) / r ^ 3) r := by
    exact ((h1.mul_const β).add h2).add_const (β ^ 2 / dDisc Jv Hv)
  have hfun : (fun x : ℝ => (2 * b * uSmall Jv Hv / (x * dDisc Jv Hv)) * β +
        (-2 * (Jv - uSmall Jv Hv) / x ^ 2) + β ^ 2 / dDisc Jv Hv) =
      fun x : ℝ => varL x Jv Hv β := by
    funext x
    unfold varL varA1 varW
    ring
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  unfold varLr varA1 varW
  field_simp [hr, hdne]

lemma varL_hasDerivAt_J {r Jv Hv β : ℝ} (hr : r ≠ 0)
    (hrad : 0 < Jv ^ 2 - 4 * A * b * Hv) :
    HasDerivAt (fun y : ℝ => varL r y Hv β) (varLJ r Jv Hv β) Jv := by
  have hdpos : 0 < dDisc Jv Hv := Real.sqrt_pos.mpr hrad
  have hdne : dDisc Jv Hv ≠ 0 := hdpos.ne'
  have hd := dDisc_hasDerivAt_J (J := Jv) (H := Hv) hrad
  have hu := uSmall_hasDerivAt_J (J := Jv) (H := Hv) hrad
  have ha1 : HasDerivAt (fun y : ℝ => varA1 r y Hv)
      (-varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2)) Jv := by
    have hnum : HasDerivAt (fun y : ℝ => 2 * b * uSmall y Hv)
        (2 * b * (-(uSmall Jv Hv / dDisc Jv Hv))) Jv :=
      hu.const_mul (2 * b)
    have hden : HasDerivAt (fun y : ℝ => r * dDisc y Hv)
        (r * (Jv / dDisc Jv Hv)) Jv :=
      hd.const_mul r
    have h := hnum.div hden (by simpa using mul_ne_zero hr hdne)
    refine h.congr_deriv ?_
    unfold varA1
    field_simp [hr, hdne]
    ring
  have hW : HasDerivAt (fun y : ℝ => varW y Hv)
      (1 + uSmall Jv Hv / dDisc Jv Hv) Jv := by
    have h := (hasDerivAt_id Jv).sub hu
    refine h.congr_deriv ?_
    ring
  have hterm2 : HasDerivAt (fun y : ℝ => -2 * varW y Hv / r ^ 2)
      (-2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2) Jv := by
    have h := hW.const_mul (-2 / r ^ 2)
    convert h using 1
    · ext y
      ring
    · ring
  have hinv : HasDerivAt (fun y : ℝ => (dDisc y Hv)⁻¹)
      (-(Jv / dDisc Jv Hv) / (dDisc Jv Hv) ^ 2) Jv :=
    hd.inv hdne
  have hterm3 : HasDerivAt (fun y : ℝ => β ^ 2 / dDisc y Hv)
      (-(β ^ 2 * Jv / (dDisc Jv Hv) ^ 3)) Jv := by
    have h := hinv.const_mul (β ^ 2)
    have hfun : (fun y : ℝ => β ^ 2 * (dDisc y Hv)⁻¹) =
        fun y : ℝ => β ^ 2 / dDisc y Hv := by
      funext y
      rw [div_eq_mul_inv]
    rw [hfun] at h
    refine h.congr_deriv ?_
    field_simp [hdne]
  have hsum : HasDerivAt
      (fun y : ℝ => varA1 r y Hv * β + (-2 * varW y Hv / r ^ 2 + β ^ 2 / dDisc y Hv))
      ((-varA1 r Jv Hv * (1 / dDisc Jv Hv + Jv / (dDisc Jv Hv) ^ 2)) * β +
        (-2 * (1 + uSmall Jv Hv / dDisc Jv Hv) / r ^ 2 +
          -(β ^ 2 * Jv / (dDisc Jv Hv) ^ 3))) Jv :=
    (ha1.mul_const β).add (hterm2.add hterm3)
  have hfun : (fun y : ℝ =>
        varA1 r y Hv * β + (-2 * varW y Hv / r ^ 2 + β ^ 2 / dDisc y Hv)) =
      fun y : ℝ => varL r y Hv β := by
    funext y
    unfold varL
    ring
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  unfold varLJ
  field_simp [hr, hdne]
  ring

/-! ### 短时假设下的标量界 -/

lemma SensitivityData.shortTime_u_bounds {s T : ℝ} {g : ℝ → ℝ}
    {r J η B : ℝ → ℝ} (h : SensitivityData s T g r J η B)
    (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    (62 / 100 : ℝ) < uSmall (J T) (Hfun g T) ∧
      uSmall (J T) (Hfun g T) < 77 / 100 := by
  have hJlo := h.J_T_gt_248_of_short hT_le hrT
  have hJhi := h.J_T_lt_260_of_short hT_le hrT
  have hH := Hfun_bounds h.hg h.hT
  have hbox := short_box_bounds hJlo hJhi hH.1 hH.2
  exact ⟨hbox.2.2.1, hbox.2.2.2.1⟩

lemma SensitivityData.shortTime_psi_bounds {s T : ℝ} {g : ℝ → ℝ}
    {r J η B : ℝ → ℝ} (h : SensitivityData s T g r J η B)
    (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    (9 / 2 : ℝ) < psiVal (Hfun g T) (uSmall (J T) (Hfun g T)) ∧
      psiVal (Hfun g T) (uSmall (J T) (Hfun g T)) < 26 / 5 := by
  have hJlo := h.J_T_gt_248_of_short hT_le hrT
  have hJhi := h.J_T_lt_260_of_short hT_le hrT
  have hH := Hfun_bounds h.hg h.hT
  have hbox := short_box_bounds hJlo hJhi hH.1 hH.2
  obtain ⟨_, _, hulo, huhi, _, _⟩ := hbox
  have hupos : 0 < uSmall (J T) (Hfun g T) := by linarith
  constructor
  · unfold psiVal
    have hsq : (62 / 100 : ℝ) ^ 2 < (uSmall (J T) (Hfun g T)) ^ 2 := by
      nlinarith
    nlinarith [hH.1, hsq]
  · unfold psiVal
    have hsq : (uSmall (J T) (Hfun g T)) ^ 2 < (77 / 100 : ℝ) ^ 2 := by
      nlinarith
    nlinarith [hH.2, hsq]

lemma SensitivityData.shortTime_varL_bounds {s T : ℝ} {g : ℝ → ℝ}
    {r J η B : ℝ → ℝ} (h : SensitivityData s T g r J η B)
    (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    -(24 / 5 : ℝ) < varL (r T) (J T) (Hfun g T) (B T / η T) ∧
      varL (r T) (J T) (Hfun g T) (B T / η T) < 0 := by
  have hTmem : T ∈ Set.Icc 0 T := ⟨h.hT, le_rfl⟩
  refine ⟨h.varL_gt_neg_24_over_5 hTmem (B T / η T), ?_⟩
  have hsgt := h.s_gt_123_of_short hT_le hrT
  have hβgt := h.beta_gt_31_of_short hT_le hrT
  have hβle := h.beta_le_48_of_gt_123 hsgt T hTmem
  have h48 := h.varL_lt_zero_at_48 (τ := T) hTmem
  have hLle : varL (r T) (J T) (Hfun g T) (B T / η T) ≤
      varL (r T) (J T) (Hfun g T) (48 / 100) := by
    rcases lt_or_eq_of_le hβle with hlt | heq
    · exact le_of_lt (h.varL_strictMonoOn_nonneg (τ := T) hTmem
        (β1 := B T / η T) (β2 := 48 / 100) (by linarith) hlt)
    · rw [heq]
  exact lt_of_le_of_lt hLle h48

/-! ### 纯标量的 `Γ̇` 上下界 -/

/-- 短时标量界：`0 < (Ψ+u²)Λ²-Ψu(𝓛-E) < 90`。

这里 `|E|<3` 是显式前提；`|E|<3` 本身来自二阶变分方程的比较估计，
本文件不把它作为已证结论。 -/
theorem shortTime_gammaRate_bounds {H u F β L E : ℝ}
    (hHlo : (9 / 2 : ℝ) ≤ H) (hHhi : H ≤ 49 / 10)
    (hulo : (62 / 100 : ℝ) < u) (huhi : u < 77 / 100)
    (hΛlo : (9 / 4 : ℝ) < lambdaVal F β)
    (hΛhi : lambdaVal F β < 143 / 50)
    (hLlo : -(24 / 5 : ℝ) < L) (hLhi : L < 0)
    (hE : |E| < 3) :
    0 < gammaRate H u F β L E ∧ gammaRate H u F β L E < 90 := by
  set Ψ : ℝ := psiVal H u with hΨdef
  set Λ : ℝ := lambdaVal F β with hΛdef
  have hΨlo : (9 / 2 : ℝ) < Ψ := by
    have hsq : 0 < u ^ 2 := by positivity
    unfold Ψ psiVal
    nlinarith [hHlo]
  have hΨhi : Ψ < 26 / 5 := by
    have hsq : u ^ 2 < (77 / 100 : ℝ) ^ 2 := by nlinarith
    unfold Ψ psiVal
    nlinarith [hHhi]
  have hΨpos : 0 < Ψ := by linarith
  have hΛpos : 0 < Λ := by linarith
  have hΛsqlo : (9 / 4 : ℝ) ^ 2 ≤ Λ ^ 2 := by nlinarith
  have hΛsqhi : Λ ^ 2 < 9 := by nlinarith
  have hu2 : u ^ 2 < (77 / 100 : ℝ) ^ 2 := by nlinarith
  have hE' := abs_lt.mp hE
  have hELlo : (-3 : ℝ) < E - L := by linarith
  have hELhi : E - L < 39 / 5 := by linarith
  have hΨu_pos : 0 < Ψ * u := mul_pos hΨpos (by linarith)
  have hΨu_lo : (9 / 2 : ℝ) * (62 / 100) < Ψ * u := by
    nlinarith [hΨlo, hulo, hΨpos]
  have hΨu_hi : Ψ * u < (26 / 5) * (77 / 100) := by
    nlinarith [hΨhi, huhi, hΨpos, show (0 : ℝ) < u by linarith]
  constructor
  · have hterm1 : (9 / 2 : ℝ) * (9 / 4) ^ 2 ≤ (Ψ + u ^ 2) * Λ ^ 2 := by
      have hpa : (9 / 2 : ℝ) ≤ Ψ + u ^ 2 := by
        have := sq_nonneg u
        linarith
      nlinarith [hpa, hΛsqlo, hΛpos]
    have hterm2 : (9 / 2 : ℝ) * (9 / 4) ^ 2 - (26 / 5) * (77 / 100) * 3 <
        (Ψ + u ^ 2) * Λ ^ 2 - Ψ * u * (L - E) := by
      have h1 : Ψ * u * (-3) < Ψ * u * (E - L) :=
        mul_lt_mul_of_pos_left hELlo hΨu_pos
      have h2 : -((26 / 5 : ℝ) * (77 / 100) * 3) < Ψ * u * (-3) := by
        nlinarith [hΨu_hi]
      nlinarith [hterm1, h1, h2]
    have hnum : (0 : ℝ) < (9 / 2) * (9 / 4) ^ 2 - (26 / 5) * (77 / 100) * 3 := by
      norm_num
    unfold gammaRate
    nlinarith [hterm2, hnum]
  · have hpa_hi : Ψ + u ^ 2 < 29 / 5 := by
      nlinarith [hΨhi, hu2]
    have hterm1 : (Ψ + u ^ 2) * Λ ^ 2 < (29 / 5 : ℝ) * 9 := by
      have hpa_pos : 0 < Ψ + u ^ 2 := by positivity
      nlinarith [hpa_hi, hΛsqhi, hpa_pos, hΛpos]
    have hterm2 : Ψ * u * (L - E) < (26 / 5 : ℝ) * (77 / 100) * (39 / 5) := by
      have h1 : Ψ * u * (L - E) < Ψ * u * (39 / 5) := by
        have : L - E < 39 / 5 := by linarith
        exact mul_lt_mul_of_pos_left this hΨu_pos
      have h2 : Ψ * u * (39 / 5) < ((26 / 5) * (77 / 100)) * (39 / 5) :=
        mul_lt_mul_of_pos_right hΨu_hi (by norm_num)
      linarith
    have hnum : (29 / 5 : ℝ) * 9 + (26 / 5) * (77 / 100) * (39 / 5) < 90 := by
      norm_num
    unfold gammaRate
    nlinarith [hterm1, hterm2, hnum]

/-! ### 阈值导数的链式法则内核 -/

lemma hasDerivAt_gammaVal {H u F β : ℝ → ℝ} {t H' u' F' β' : ℝ}
    (hH : HasDerivAt H H' t) (hU : HasDerivAt u u' t)
    (hF : HasDerivAt F F' t) (hB : HasDerivAt β β' t) :
    HasDerivAt (fun x => gammaVal (H x) (u x) (F x) (β x))
      ((H' + u t * u') * lambdaVal (F t) (β t) +
        psiVal (H t) (u t) * (F' - β')) t := by
  unfold gammaVal psiVal lambdaVal
  have hu2 : HasDerivAt (fun x => u x ^ 2 / 2) (u t * u') t := by
    have h := (hU.pow 2).div_const 2
    convert h using 1
    ring
  have hP : HasDerivAt (fun x => H x + u x ^ 2 / 2) (H' + u t * u') t :=
    hH.add hu2
  have hL : HasDerivAt (fun x => F x - β x) (F' - β') t := hF.sub hB
  have hprod := hP.mul hL
  convert hprod using 1

/-! ### 二阶变分数据的短时界 -/

theorem SecondVariationData.gammaRate_bounds_shortTime {s T : ℝ} {g : ℝ → ℝ}
    {r J η B E : ℝ → ℝ} (h : SecondVariationData s T g r J η B E)
    (hT_le : T ≤ 1 / 50) (hrT : r T = R) (hE : |E T| < 3) :
    0 < gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
        (varF (r T) (J T) (Hfun g T)) (B T / η T)
        (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T) ∧
      gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
        (varF (r T) (J T) (Hfun g T)) (B T / η T)
        (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T) < 90 := by
  have hS := h.toSensitivityData
  have hH := Hfun_bounds hS.hg hS.hT
  have hu := hS.shortTime_u_bounds hT_le hrT
  have hΛ := hS.Lambda_short_bounds hT_le hrT
  have hL := hS.shortTime_varL_bounds hT_le hrT
  exact shortTime_gammaRate_bounds hH.1 hH.2 hu.1 hu.2 hΛ.1 hΛ.2 hL.1 hL.2 hE

/-! ### 出口接口的基本推论 -/

lemma ExitGammaData.T_pos {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) : 0 < T := by
  have hS := hD.hsecond.toSensitivityData
  rw [hD.hT]
  exact exitTime_pos_of_mem_Ioo hS.hs hS.hg

lemma ExitGammaData.T_mem_Ioo {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) :
    T ∈ Set.Ioo 0 (exitTime g 1) := by
  have hS := hD.hsecond.toSensitivityData
  have hs0Icc : s0 ∈ Set.Icc (1 : ℝ) R := ⟨le_of_lt hS.hs.1, le_of_lt hS.hs.2⟩
  have h1Icc : (1 : ℝ) ∈ Set.Icc (1 : ℝ) R := ⟨le_rfl, by norm_num [R]⟩
  have hlt : exitTime g s0 < exitTime g 1 :=
    exitTime_strictAntiOn hS.hg h1Icc hs0Icc hS.hs.1
  refine ⟨?_, ?_⟩
  · rw [hD.hT]
    exact exitTime_pos_of_mem_Ioo hS.hs hS.hg
  · rw [hD.hT]
    exact hlt

lemma ExitGammaData.eta_pos {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) : 0 < η T := by
  have hTpos := hD.T_pos
  exact hD.hsecond.toSensitivityData.eta_pos ⟨le_of_lt hTpos, le_rfl⟩

lemma ExitGammaData.u_pos {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) : 0 < uSmall (J T) (Hfun g T) := by
  have hTpos := hD.T_pos
  exact hD.hsecond.toSensitivityData.u_pos ⟨le_of_lt hTpos, le_rfl⟩

lemma ExitGammaData.outletH_eq {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) : outletH g s0 = Hfun g T := by
  unfold outletH outletTime
  rw [← hD.hT]

lemma ExitGammaData.outletU_eq {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) :
    outletU g s0 = uSmall (J T) (Hfun g T) := by
  change uSmall (outletJ g s0) (outletH g s0) = uSmall (J T) (Hfun g T)
  rw [hD.hJeq, hD.outletH_eq]

lemma ExitGammaData.exitF_eq {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) :
    exitF g s0 = varF (r T) (J T) (Hfun g T) := by
  unfold exitF outletW varF
  rw [hD.outletU_eq, hD.hJeq, hD.hrT]

lemma ExitGammaData.exitBeta_eq {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) :
    exitBeta g s0 = B T / η T := by
  unfold exitBeta
  rw [hD.hBEq, hD.hEtaEq]

lemma ExitGammaData.exitGamma_eq {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) :
    exitGamma g s0 =
      gammaVal (Hfun g T) (outletU g s0) (exitF g s0) (exitBeta g s0) := by
  unfold exitGamma outletH outletTime gammaVal psiVal lambdaVal
  rw [← hD.hT]

lemma ExitGammaData.shockFromTime_T {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) : shockFromTime g T = s0 := by
  have hS := hD.hsecond.toSensitivityData
  rw [hD.hT]
  exact shockFromTime_exitTime hS.hg ⟨le_of_lt hS.hs.1, le_of_lt hS.hs.2⟩

lemma ExitGammaData.flowU_eq {g : ℝ → ℝ} {s0 T : ℝ} {r J η B E : ℝ → ℝ}
    (hD : ExitGammaData g s0 T r J η B E) :
    flowU g s0 T = uSmall (J T) (Hfun g T) := by
  have hS := hD.hsecond.toSensitivityData
  have hs0Icc : s0 ∈ Set.Icc (1 : ℝ) R :=
    ⟨le_of_lt hS.hs.1, le_of_lt hS.hs.2⟩
  have hTpos := hD.T_pos
  have hglobal := globalState_eq_exitState hs0Icc hS.hg T
    ⟨le_of_lt hTpos, le_of_eq hD.hT⟩
  have hJval : (exitState g s0 T).2 = J T := by
    have h := hD.hJeq
    simp only [outletJ, outletState, outletTime] at h
    rw [← hD.hT] at h
    exact h
  unfold flowU
  rw [hglobal, hJval]

lemma hasDerivAt_uSmall_comp_exit {Jv Hv : ℝ → ℝ} {t J' H' : ℝ}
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

/-! ### 出口阈值导数公式 -/


/-! ### 二阶变分接口中的标量代数 -/

lemma outletU_rate_eq {u δ Ψ Λ : ℝ} (hδ : δ ≠ 0)
    (hkey : u * (δ + u) = b * Ψ) :
    -(u / δ) * (u * Λ) + (b / δ) * (Ψ * Λ) = u * Λ := by
  field_simp [hδ]
  have hkeyΛ : (u * (δ + u)) * Λ = (b * Ψ) * Λ := by rw [hkey]
  nlinarith [hkeyΛ]

/-! ### 出口曲线上一阶量的导数 -/

/-- 沿出口曲线（以波后时间 `t` 为参数），`J_e` 的导数为
`u(F-β)=uΛ`。 -/
theorem ExitGammaData.hasDerivAt_outletJ_shock {g : ℝ → ℝ} {s0 T : ℝ}
    {r J η B E : ℝ → ℝ} (hD : ExitGammaData g s0 T r J η B E) :
    HasDerivAt (fun t => outletJ g (shockFromTime g t))
      (uSmall (J T) (Hfun g T) * lambdaVal (exitF g s0) (exitBeta g s0)) T := by
  have hS := hD.hsecond.toSensitivityData
  have hTmem := hD.T_mem_Ioo
  let u : ℝ := uSmall (J T) (Hfun g T)
  let F : ℝ := exitF g s0
  let β : ℝ := exitBeta g s0
  let Λ : ℝ := lambdaVal F β
  have hUeq : outletU g s0 = u := by simpa [u] using hD.outletU_eq
  have hFeq : varF (r T) (J T) (Hfun g T) = F := by
    simpa [F] using hD.exitF_eq.symm
  have hβeq : β = B T / η T := by simpa [β] using hD.exitBeta_eq
  have hJ_s : HasDerivAt (fun s => outletJ g s) (B T - F * η T) s0 := by
    have h := hD.hJderiv
    rw [hFeq] at h
    exact h
  have hshock := shockFromTime_hasDerivAt (g := g) (t0 := T) hS.hg hTmem
  have hshock' : HasDerivAt (shockFromTime g) (-(outletU g s0) / exitEta g s0) T := by
    have h := hshock
    rw [hD.shockFromTime_T] at h
    exact h
  have hJe_t0 := HasDerivAt.comp_of_eq (h := shockFromTime g) (x := T)
    hJ_s hshock' hD.shockFromTime_T.symm
  have hJdot_val :
      (B T - F * η T) * (-(outletU g s0) / exitEta g s0) = u * Λ := by
    unfold Λ lambdaVal
    rw [hUeq, hD.hEtaEq, hβeq]
    have hηne : η T ≠ 0 := hD.eta_pos.ne'
    field_simp [hηne]
    ring
  exact hJe_t0.congr_deriv hJdot_val

lemma ExitGammaData.hasDerivAt_shockFromTime {g : ℝ → ℝ} {s0 T : ℝ}
    {r J η B E : ℝ → ℝ} (hD : ExitGammaData g s0 T r J η B E) :
    HasDerivAt (shockFromTime g) (-(outletU g s0) / exitEta g s0) T := by
  have h := shockFromTime_hasDerivAt (g := g) (t0 := T)
    hD.hsecond.toSensitivityData.hg hD.T_mem_Ioo
  have h' := h
  rw [hD.shockFromTime_T] at h'
  exact h'

/-- 沿出口曲线，当 `g(T)=Γ(s0)` 时 `u_e` 与 `J_e` 同导数 `uΛ`。 -/
theorem ExitGammaData.hasDerivAt_outletU_shock {g : ℝ → ℝ} {s0 T : ℝ}
    {r J η B E : ℝ → ℝ} (hD : ExitGammaData g s0 T r J η B E)
    (hg : g T = exitGamma g s0) :
    HasDerivAt (fun t => outletU g (shockFromTime g t))
      (uSmall (J T) (Hfun g T) * lambdaVal (exitF g s0) (exitBeta g s0)) T := by
  have hS := hD.hsecond.toSensitivityData
  have hTpos := hD.T_pos
  have hTmem := hD.T_mem_Ioo
  let u : ℝ := uSmall (J T) (Hfun g T)
  let H : ℝ := Hfun g T
  let F : ℝ := exitF g s0
  let β : ℝ := exitBeta g s0
  let δ : ℝ := dDisc (J T) H
  let Λ : ℝ := lambdaVal F β
  let Ψ : ℝ := psiVal H u
  have hdpos : 0 < δ := by
    have h := hS.d_pos (τ := T) ⟨le_of_lt hTpos, le_rfl⟩
    simpa [δ, H] using h
  have hrad : 0 < (J T) ^ 2 - 4 * A * b * H := by
    have h := hdpos
    unfold δ dDisc at h
    exact Real.sqrt_pos.mp h
  have hδne : δ ≠ 0 := hdpos.ne'
  have hUeq : outletU g s0 = u := by simpa [u] using hD.outletU_eq
  have hg' : g T = gammaVal H u F β := by
    have h := hg
    rw [hD.exitGamma_eq] at h
    simpa [H, u, F, β, hUeq] using h
  have hg'' : g T = Ψ * Λ := by
    simpa [gammaVal, Ψ, Λ] using hg'
  have hHfun_deriv : HasDerivAt (Hfun g) (g T) T := Hfun_hasDerivAt hS.hg hTpos
  have hJe_t : HasDerivAt (fun t => outletJ g (shockFromTime g t)) (u * Λ) T :=
    hD.hasDerivAt_outletJ_shock
  have hJeT : outletJ g (shockFromTime g T) = J T := by
    rw [hD.shockFromTime_T]
    exact hD.hJeq
  have hrad' : 0 < (outletJ g (shockFromTime g T)) ^ 2 - 4 * A * b * (Hfun g T) := by
    simpa [hJeT] using hrad
  have hUhelper := hasDerivAt_uSmall_comp_exit
    (Jv := fun t => outletJ g (shockFromTime g t)) (Hv := Hfun g)
    (t := T) (J' := u * Λ) (H' := g T) hJe_t hHfun_deriv hrad'
  have hUhelper' : HasDerivAt
      (fun t => uSmall (outletJ g (shockFromTime g t)) (Hfun g t))
      (-(u / δ) * (u * Λ) + (b / δ) * (g T)) T := by
    have h := hUhelper
    simp only [hJeT] at h
    simpa [u, δ, H] using h
  have heqU : (fun t => outletU g (shockFromTime g t)) =ᶠ[𝓝 T]
      fun t => uSmall (outletJ g (shockFromTime g t)) (Hfun g t) := by
    filter_upwards [Ioo_mem_nhds hTmem.1 hTmem.2] with t ht
    have hmem : t ∈ Set.Icc 0 (exitTime g 1) :=
      ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have htime : exitTime g (shockFromTime g t) = t :=
      exitTime_shockFromTime hS.hg hmem
    change uSmall (outletJ g (shockFromTime g t)) (outletH g (shockFromTime g t)) =
      uSmall (outletJ g (shockFromTime g t)) (Hfun g t)
    unfold outletH outletTime
    rw [htime]
  have hUe_t0 : HasDerivAt (fun t => outletU g (shockFromTime g t))
      (-(u / δ) * (u * Λ) + (b / δ) * (g T)) T :=
    hUhelper'.congr_of_eventuallyEq heqU
  have hquad : A * u ^ 2 - J T * u + b * H = 0 := by
    simpa [u, H] using smallRoot_satisfies_quadratic (J T) (Hfun g T) (le_of_lt hrad)
  have hu_pos : 0 < u := hD.u_pos
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hrel : J T = A * u + b * H / u := by
    field_simp [hu_ne]
    nlinarith [hquad]
  have hddef : δ = J T - 2 * A * u := by
    simpa [δ, u, H] using (d_eq_J_sub_two_mul_A_u (J T) (Hfun g T)).symm
  have hkey : u * (δ + u) = b * Ψ := by
    have h := u_mul_d_add_u_of_J u H (J T) δ hu_ne hrel hddef
    simpa [Ψ, psiVal] using h
  have hudot_val : -(u / δ) * (u * Λ) + (b / δ) * (g T) = u * Λ := by
    rw [hg'']
    exact outletU_rate_eq hδne hkey
  exact hUe_t0.congr_deriv hudot_val

lemma gammaRate_eq_of_intersection {H u F β L E gT : ℝ}
    (hg : gT = gammaVal H u F β) :
    (gT + u * (u * lambdaVal F β)) * lambdaVal F β +
      psiVal H u * (0 - u * (L - E)) = gammaRate H u F β L E := by
  have h := hg
  unfold gammaVal psiVal lambdaVal at h
  unfold gammaRate psiVal lambdaVal
  rw [h]
  ring

/-- 沿出口曲线，`β_e` 的导数 `u(𝓛-E)`。 -/
theorem ExitGammaData.hasDerivAt_exitBeta_shock {g : ℝ → ℝ} {s0 T : ℝ}
    {r J η B E : ℝ → ℝ} (hD : ExitGammaData g s0 T r J η B E) :
    HasDerivAt (fun t => exitBeta g (shockFromTime g t))
      (uSmall (J T) (Hfun g T) *
        (varL (r T) (J T) (Hfun g T) (B T / η T) - E T)) T := by
  have hshock := hD.hasDerivAt_shockFromTime
  have hcomp := HasDerivAt.comp_of_eq (h := shockFromTime g) (x := T)
    hD.hBetaderiv hshock hD.shockFromTime_T.symm
  have hval :
      (η T * (E T - varL (r T) (J T) (Hfun g T) (B T / η T))) *
          (-(outletU g s0) / exitEta g s0) =
        uSmall (J T) (Hfun g T) *
          (varL (r T) (J T) (Hfun g T) (B T / η T) - E T) := by
    rw [hD.outletU_eq, hD.hEtaEq]
    have hηne : η T ≠ 0 := hD.eta_pos.ne'
    field_simp [hηne]
    ring
  exact hcomp.congr_deriv hval

/-- 当 `g(T)=Γ(s0)` 时，出口曲线上的 `F=2(J-u)/R` 导数为零。 -/
theorem ExitGammaData.hasDerivAt_exitF_shock {g : ℝ → ℝ} {s0 T : ℝ}
    {r J η B E : ℝ → ℝ} (hD : ExitGammaData g s0 T r J η B E)
    (hg : g T = exitGamma g s0) :
    HasDerivAt (fun t => exitF g (shockFromTime g t)) 0 T := by
  have hsub := (hD.hasDerivAt_outletJ_shock).sub (hD.hasDerivAt_outletU_shock hg)
  have h := (hsub.const_mul 2).div_const R
  have hfun : (fun t => 2 * (outletJ g (shockFromTime g t) -
      outletU g (shockFromTime g t)) / R) =
      fun t => exitF g (shockFromTime g t) := by
    funext t
    unfold exitF outletW
    ring
  simp only [Pi.sub_apply] at h
  rw [hfun] at h
  exact h.congr_deriv (by ring)

/-- 当 `g(T)=Γ(s0)` 时，沿出口曲线 `W=J-u` 的导数为零，
等价于 `u_e` 与 `J_e` 同导数 `uΛ`。 -/
theorem ExitGammaData.hasDerivAt_outletW_shock {g : ℝ → ℝ} {s0 T : ℝ}
    {r J η B E : ℝ → ℝ} (hD : ExitGammaData g s0 T r J η B E)
    (hg : g T = exitGamma g s0) :
    HasDerivAt (fun t => outletW g (shockFromTime g t)) 0 T := by
  have hsub := (hD.hasDerivAt_outletJ_shock).sub (hD.hasDerivAt_outletU_shock hg)
  have h' : HasDerivAt (fun t => outletJ g (shockFromTime g t) -
      outletU g (shockFromTime g t)) _ T := hsub
  have hfun : (fun t => outletJ g (shockFromTime g t) -
      outletU g (shockFromTime g t)) =
      fun t => outletW g (shockFromTime g t) := by
    funext t
    rfl
  rw [hfun] at h'
  exact h'.congr_deriv (by ring)

/-! ### 出口阈值导数公式 -/

/-- 在出口交点 `g(T)=Γ(s0)` 处，阈值沿时间参数曲线的导数满足论文式
`Γ̇=(Ψ+u²)Λ²-Ψu(𝓛-E)`。

这里 `J_e,β_e` 对 `s` 的导数由 `ExitGammaData` 显式给出。 -/
theorem ExitGammaData.hasDerivAt_exitGammaProfile {g : ℝ → ℝ} {s0 T : ℝ}
    {r J η B E : ℝ → ℝ} (hD : ExitGammaData g s0 T r J η B E)
    (hg : g T = exitGamma g s0) :
    HasDerivAt (exitGammaProfile g)
      (gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
        (exitF g s0) (exitBeta g s0)
        (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T)) T := by
  have hS := hD.hsecond.toSensitivityData
  have hTpos := hD.T_pos
  let u : ℝ := uSmall (J T) (Hfun g T)
  let H : ℝ := Hfun g T
  let F : ℝ := exitF g s0
  let β : ℝ := exitBeta g s0
  let L : ℝ := varL (r T) (J T) H (B T / η T)
  let Λ : ℝ := lambdaVal F β
  let Ψ : ℝ := psiVal H u
  have hUeq : outletU g s0 = u := by simpa [u] using hD.outletU_eq
  have hg' : g T = gammaVal H u F β := by
    have h := hg
    rw [hD.exitGamma_eq] at h
    simpa [H, u, F, β, hUeq] using h
  have hHfun_deriv : HasDerivAt (Hfun g) (g T) T := Hfun_hasDerivAt hS.hg hTpos
  have hUe_t : HasDerivAt (fun t => outletU g (shockFromTime g t)) (u * Λ) T :=
    hD.hasDerivAt_outletU_shock hg
  have hF_t : HasDerivAt (fun t => exitF g (shockFromTime g t)) 0 T :=
    hD.hasDerivAt_exitF_shock hg
  have hβ_t : HasDerivAt (fun t => exitBeta g (shockFromTime g t))
      (u * (L - E T)) T :=
    hD.hasDerivAt_exitBeta_shock
  have hγ := hasDerivAt_gammaVal (H := fun t => Hfun g t)
    (u := fun t => outletU g (shockFromTime g t))
    (F := fun t => exitF g (shockFromTime g t))
    (β := fun t => exitBeta g (shockFromTime g t))
    (t := T) (H' := g T) (u' := u * Λ) (F' := 0) (β' := u * (L - E T))
    hHfun_deriv hUe_t hF_t hβ_t
  refine hγ.congr_deriv ?_
  have hUT : outletU g (shockFromTime g T) = u := by
    rw [hD.shockFromTime_T]
    exact hUeq
  have hFT : exitF g (shockFromTime g T) = F := by rw [hD.shockFromTime_T]
  have hβT : exitBeta g (shockFromTime g T) = β := by rw [hD.shockFromTime_T]
  have hHT : Hfun g T = H := rfl
  rw [hUT, hFT, hβT, hHT]
  exact gammaRate_eq_of_intersection (H := H) (u := u) (F := F) (β := β)
    (L := L) (E := E T) hg'

lemma exitGammaProfile_eq_exitGamma {g : ℝ → ℝ} (hg : HeatBudget g) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (exitTime g 1)) :
    exitGammaProfile g t = exitGamma g (shockFromTime g t) := by
  have htime : exitTime g (shockFromTime g t) = t := exitTime_shockFromTime hg ht
  unfold exitGammaProfile exitGamma outletH outletTime gammaVal psiVal lambdaVal
  rw [htime]

theorem ExitGammaData.hasDerivAt_exitGamma_comp {g : ℝ → ℝ} {s0 T : ℝ}
    {r J η B E : ℝ → ℝ} (hD : ExitGammaData g s0 T r J η B E)
    (hg : g T = exitGamma g s0) :
    HasDerivAt (fun t => exitGamma g (shockFromTime g t))
      (gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
        (exitF g s0) (exitBeta g s0)
        (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T)) T := by
  have hS := hD.hsecond.toSensitivityData
  have hTmem := hD.T_mem_Ioo
  have hEq : exitGammaProfile g =ᶠ[𝓝 T]
      fun t => exitGamma g (shockFromTime g t) := by
    filter_upwards [Ioo_mem_nhds hTmem.1 hTmem.2] with t ht
    exact exitGammaProfile_eq_exitGamma hS.hg ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  exact (hD.hasDerivAt_exitGammaProfile hg).congr_of_eventuallyEq hEq.symm

/-- 引理 2.4 第二部分的条件化合并形式：
在短时假设、`|E(T)|<3` 及交点条件 `g(T)=Γ(s0)` 下，
出口阈值曲线的导数满足 `0<Γ̇<90`。 -/
theorem ExitGammaData.shortTime_gammaDot_bounds {g : ℝ → ℝ} {s0 T : ℝ}
    {r J η B E : ℝ → ℝ} (hD : ExitGammaData g s0 T r J η B E)
    (hT_le : T ≤ 1 / 50) (hE : |E T| < 3)
    (hg : g T = exitGamma g s0) :
    HasDerivAt (exitGammaProfile g)
        (gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
          (exitF g s0) (exitBeta g s0)
          (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T)) T ∧
      0 < gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
          (exitF g s0) (exitBeta g s0)
          (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T) ∧
        gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
          (exitF g s0) (exitBeta g s0)
          (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T) < 90 := by
  have hb := hD.hsecond.gammaRate_bounds_shortTime hT_le hD.hrT hE
  have hrate := hD.hasDerivAt_exitGammaProfile hg
  refine ⟨hrate, ?_, ?_⟩
  · rw [hD.exitF_eq, hD.exitBeta_eq]
    exact hb.1
  · rw [hD.exitF_eq, hD.exitBeta_eq]
    exact hb.2

/-- 直接以 `exitGamma g (shockFromTime g t)` 写出的短时合并形式。 -/
theorem ExitGammaData.shortTime_exitGamma_bounds {g : ℝ → ℝ} {s0 T : ℝ}
    {r J η B E : ℝ → ℝ} (hD : ExitGammaData g s0 T r J η B E)
    (hT_le : T ≤ 1 / 50) (hE : |E T| < 3)
    (hg : g T = exitGamma g s0) :
    HasDerivAt (fun t => exitGamma g (shockFromTime g t))
        (gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
          (exitF g s0) (exitBeta g s0)
          (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T)) T ∧
      0 < gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
          (exitF g s0) (exitBeta g s0)
          (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T) ∧
        gammaRate (Hfun g T) (uSmall (J T) (Hfun g T))
          (exitF g s0) (exitBeta g s0)
          (varL (r T) (J T) (Hfun g T) (B T / η T)) (E T) < 90 := by
  have hb := hD.hsecond.gammaRate_bounds_shortTime hT_le hD.hrT hE
  have hrate := hD.hasDerivAt_exitGamma_comp hg
  refine ⟨hrate, ?_, ?_⟩
  · rw [hD.exitF_eq, hD.exitBeta_eq]
    exact hb.1
  · rw [hD.exitF_eq, hD.exitBeta_eq]
    exact hb.2

end TransonicReaction
