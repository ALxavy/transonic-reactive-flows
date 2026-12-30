import TransonicVerification.Model.VariationBounds
import TransonicVerification.Model.StateBounds

/-!
# 短时（近出口）交点的阈值导数估计

本模块对应论文引理 2.4 的前半部分：在 `SensitivityData s T g r J η B` 且
`T≤1/50`、`r T=R` 的前提下，证明出口处
`237/1000<a<316/1000` 与 `10<Γ<153/10`。

核心是先用中值定理得到 `R-s≤0.87 T≤0.0174`，从而 `s>1.23`；
再在 `J∈(2.48,2.60)`、`H∈[4.5,4.9]` 的小盒上估计 `d,u,W,F`，
结合更紧的 `β` 界完成计算。
-/

noncomputable section

namespace TransonicReaction

open Real Set Filter
open scoped Topology

/-! ### 短时几何 -/

lemma SensitivityData.T_pos_of_rT_eq_R {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hrT : r T = R) : 0 < T := by
  rcases lt_or_eq_of_le h.hT with hpos | heq
  · exact hpos
  · exfalso
    rw [← heq, h.hpost.hr0] at hrT
    linarith [h.hs.2]

/-- 由 `r' = u < 0.87` 与中值定理，`R-s ≤ 0.87 T`。 -/
lemma SensitivityData.R_sub_s_le_of_rT {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hrT : r T = R) :
    R - s ≤ (87 / 100 : ℝ) * T := by
  have hcont : ContinuousOn r (Set.Icc 0 T) := h.hpost.hr_cont
  have hdiff : DifferentiableOn ℝ r (interior (Set.Icc 0 T)) := by
    intro x hx
    rw [interior_Icc] at hx
    have hxIco : x ∈ Set.Ico 0 T := ⟨le_of_lt hx.1, hx.2⟩
    have hrd : HasDerivAt r (uSmall (J x) (Hfun g x)) x :=
      (h.hpost.hr_ode x hxIco).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact hrd.differentiableAt.differentiableWithinAt
  have hderivle : ∀ x ∈ interior (Set.Icc 0 T), deriv r x ≤ 87 / 100 := by
    intro x hx
    rw [interior_Icc] at hx
    have hxIco : x ∈ Set.Ico 0 T := ⟨le_of_lt hx.1, hx.2⟩
    have hrd : HasDerivAt r (uSmall (J x) (Hfun g x)) x :=
      (h.hpost.hr_ode x hxIco).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    rw [hrd.deriv]
    exact le_of_lt (h.u_lt ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hmain := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le
    hcont hdiff hderivle 0 ⟨le_rfl, h.hT⟩ T ⟨h.hT, le_rfl⟩ h.hT
  rw [h.hpost.hr0, hrT] at hmain
  simpa using hmain

lemma SensitivityData.R_sub_s_le_short {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    R - s ≤ 87 / 5000 := by
  have h1 := h.R_sub_s_le_of_rT hrT
  have h2 : (87 / 100 : ℝ) * T ≤ (87 / 100) * (1 / 50) :=
    mul_le_mul_of_nonneg_left hT_le (by norm_num)
  have hR : R = 5 / 4 := rfl
  rw [hR] at h1 ⊢
  linarith

lemma SensitivityData.s_gt_123_of_short {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    (123 / 100 : ℝ) < s := by
  have hRs := h.R_sub_s_le_short hT_le hrT
  have hRval : (123 / 100 : ℝ) < R - 87 / 5000 := by norm_num [R]
  linarith

/-! ### 上游导数的短时加细 -/

/-- `r>1.23` 时上游解 `Uup r > 11/5`。 -/
lemma Uup_gt_11_over_5_of_gt_123 {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) R)
    (hrgt : 123 / 100 < r) : (11 / 5 : ℝ) < Uup r := by
  have hU := Uup_mem hr
  have h2mem : (11 / 5 : ℝ) ∈ Set.Icc (2 : ℝ) (Real.sqrt 5) := by
    constructor
    · norm_num
    · have h5 := sqrt5_bounds.1
      linarith
  have hrpos : 0 < r := by linarith [hr.1]
  have hpow : (123 / 100 : ℝ) ^ 4 < r ^ 4 :=
    pow_lt_pow_left₀ hrgt (by norm_num) (by norm_num)
  have hfrac : (4 : ℝ) / r ^ 4 < 4 / (123 / 100) ^ 4 := by
    rw [div_lt_div_iff₀ (pow_pos hrpos 4) (by norm_num : (0 : ℝ) < (123 / 100) ^ 4)]
    nlinarith [hpow]
  have hF0 : (4 : ℝ) / (123 / 100) ^ 4 < F0 (11 / 5) := by norm_num [F0]
  have hFlt : F0 (Uup r) < F0 (11 / 5) := by
    rw [Uup_spec hr]
    linarith
  exact (F0_strictAntiOn.lt_iff_gt hU h2mem).mp hFlt

/-- `r∈(1,R)` 且 `r>1.23` 时 `jUp'(r)<0.48`。 -/
lemma jUp_deriv_lt_48_of_gt_123 {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) R)
    (hrgt : 123 / 100 < r) : deriv jUp r < 48 / 100 := by
  have hrIcc : r ∈ Set.Icc (1 : ℝ) R := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
  have hUgt : (11 / 5 : ℝ) < Uup r := Uup_gt_11_over_5_of_gt_123 hrIcc hrgt
  have hU := Uup_mem_Ioo_of_mem_Ioo hr
  rw [(jUp_hasDerivAt hr).deriv]
  have hγ : gamma = 7 / 5 := rfl
  have hformula :
      2 * ((9 - (Uup r) ^ 2) / 5) / (gamma * r * Uup r) =
        2 * (9 - (Uup r) ^ 2) / (7 * r * Uup r) := by
    rw [hγ]
    field_simp
  rw [hformula]
  have hrpos : 0 < r := by linarith [hr.1]
  have hUpos : 0 < Uup r := by linarith [hU.1]
  have hden : 0 < 7 * r * Uup r := by positivity
  rw [div_lt_iff₀ hden]
  have hnum : 2 * (9 - (Uup r) ^ 2) < 832 / 100 := by nlinarith [hUgt]
  have hRU : (123 / 100 : ℝ) * (11 / 5) < r * Uup r := by
    have h1 : (123 / 100 : ℝ) * (11 / 5) < r * (11 / 5) :=
      mul_lt_mul_of_pos_right hrgt (by norm_num)
    have h2 : r * (11 / 5) < r * Uup r := mul_lt_mul_of_pos_left hUgt hrpos
    linarith
  have hscaled : ((48 / 100 : ℝ) * 7) * ((123 / 100) * (11 / 5)) <
      ((48 / 100 : ℝ) * 7) * (r * Uup r) :=
    mul_lt_mul_of_pos_left hRU (by norm_num)
  have hrat : (832 / 100 : ℝ) < ((48 / 100 : ℝ) * 7) * ((123 / 100) * (11 / 5)) := by
    norm_num
  nlinarith [hnum, hscaled, hrat]

/-- 短时假设下 `jUp s > 2.48`。 -/
lemma jUp_gt_248_of_short {s : ℝ} (hs : s ∈ Set.Ioo (1 : ℝ) R)
    (hsgt : (123 / 100 : ℝ) < s) (hRs : R - s ≤ 87 / 5000) :
    (248 / 100 : ℝ) < jUp s := by
  have hcont : ContinuousOn jUp (Set.Icc s R) :=
    jUp_continuousOn.mono (fun x hx => ⟨le_trans hs.1.le hx.1, hx.2⟩)
  have hdiff : DifferentiableOn ℝ jUp (interior (Set.Icc s R)) := by
    intro x hx
    rw [interior_Icc] at hx
    have hxIoo : x ∈ Set.Ioo (1 : ℝ) R := ⟨lt_trans hs.1 hx.1, hx.2⟩
    exact (jUp_hasDerivAt hxIoo).differentiableAt.differentiableWithinAt
  have hderivle : ∀ x ∈ interior (Set.Icc s R), deriv jUp x ≤ 48 / 100 := by
    intro x hx
    rw [interior_Icc] at hx
    have hxIoo : x ∈ Set.Ioo (1 : ℝ) R := ⟨lt_trans hs.1 hx.1, hx.2⟩
    have hxgt : (123 / 100 : ℝ) < x := lt_trans hsgt hx.1
    exact le_of_lt (jUp_deriv_lt_48_of_gt_123 hxIoo hxgt)
  have h := (convex_Icc s R).image_sub_le_mul_sub_of_deriv_le
    hcont hdiff hderivle s ⟨le_rfl, le_of_lt hs.2⟩ R ⟨le_of_lt hs.2, le_rfl⟩ (le_of_lt hs.2)
  have hRval : (248 / 100 : ℝ) < jUp R - (48 / 100) * (87 / 5000) := by
    rw [jUp_at_R]
    have hsqrt := sqrt5_bounds.1
    nlinarith [hsqrt]
  have hRsub : (48 / 100 : ℝ) * (R - s) ≤ (48 / 100) * (87 / 5000) :=
    mul_le_mul_of_nonneg_left hRs (by norm_num)
  linarith

/-! ### `J(T)` 的小盒估计 -/

lemma SensitivityData.J_monotoneOn {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) :
    MonotoneOn J (Set.Icc 0 T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
  · exact h.hpost.hJ_cont
  · intro x hx
    rw [interior_Icc] at hx
    have hxIco : x ∈ Set.Ico 0 T := ⟨le_of_lt hx.1, hx.2⟩
    have hJd : HasDerivAt J
        (2 * uSmall (J x) (Hfun g x) * (J x - uSmall (J x) (Hfun g x)) / r x) x :=
      (h.hpost.hJ_ode x hxIco).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact hJd.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hxIcc : x ∈ Set.Icc 0 T := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hxIco : x ∈ Set.Ico 0 T := ⟨le_of_lt hx.1, hx.2⟩
    have hJd : HasDerivAt J
        (2 * uSmall (J x) (Hfun g x) * (J x - uSmall (J x) (Hfun g x)) / r x) x :=
      (h.hpost.hJ_ode x hxIco).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    rw [hJd.deriv]
    have hu := h.u_pos hxIcc
    have hW : 0 < J x - uSmall (J x) (Hfun g x) := by
      have := h.W_gt hxIcc
      unfold varW at this
      linarith
    have hr := h.r_pos hxIcc
    positivity

lemma SensitivityData.jUp_s_le_J_T {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) : jUp s ≤ J T := by
  have hmono := h.J_monotoneOn
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, h.hT⟩
  have hT : T ∈ Set.Icc 0 T := ⟨h.hT, le_rfl⟩
  have hle := hmono h0 hT h.hT
  rw [h.hpost.hJ0] at hle
  exact hle

lemma SensitivityData.J_T_gt_248_of_short {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    (248 / 100 : ℝ) < J T := by
  have hJge := h.jUp_s_le_J_T
  have hsgt := h.s_gt_123_of_short hT_le hrT
  have hRs := h.R_sub_s_le_short hT_le hrT
  have hJs := jUp_gt_248_of_short h.hs hsgt hRs
  linarith

lemma SensitivityData.J_T_lt_260_of_short {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    J T < 260 / 100 := by
  have hsgt := h.s_gt_123_of_short hT_le hrT
  have hanti := h.J_div_r_sq_antitone
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, h.hT⟩
  have hT : T ∈ Set.Icc 0 T := ⟨h.hT, le_rfl⟩
  have hle : J T / (r T) ^ 2 ≤ J 0 / (r 0) ^ 2 := hanti h0 hT h.hT
  rw [hrT, h.hpost.hr0, h.hpost.hJ0] at hle
  have hsmem : s ∈ Set.Icc (1 : ℝ) R := ⟨le_of_lt h.hs.1, le_of_lt h.hs.2⟩
  have hRmem : R ∈ Set.Icc (1 : ℝ) R := ⟨by norm_num [R], le_rfl⟩
  have hJsR : jUp s ≤ jUp R := le_of_lt (jUp_strictMonoOn hsmem hRmem h.hs.2)
  have hspos : 0 < s := by linarith [h.hs.1]
  have hfrac1 : jUp s / s ^ 2 ≤ jUp R / s ^ 2 :=
    div_le_div_of_nonneg_right hJsR (le_of_lt (pow_pos hspos 2))
  have hupRpos : 0 < jUp R := lt_of_lt_of_le jOne_pos (jUp_ge_jOne hRmem)
  have hs2gt : (123 / 100 : ℝ) ^ 2 < s ^ 2 := by
    have h1 : (123 / 100 : ℝ) < s := hsgt
    nlinarith [hspos]
  have hfrac2 : jUp R / s ^ 2 < jUp R / (123 / 100) ^ 2 := by
    rw [div_lt_div_iff₀ (pow_pos hspos 2) (by norm_num : (0 : ℝ) < (123 / 100) ^ 2)]
    nlinarith [hs2gt, hupRpos]
  have hle' : J T / R ^ 2 ≤ jUp R / (123 / 100) ^ 2 :=
    le_trans hle (le_trans hfrac1 (le_of_lt hfrac2))
  have hR2pos : 0 < R ^ 2 := pow_pos R_pos 2
  have hmul : (J T / R ^ 2) * R ^ 2 ≤ (jUp R / (123 / 100) ^ 2) * R ^ 2 :=
    mul_le_mul_of_nonneg_right hle' (le_of_lt hR2pos)
  have hleft : (J T / R ^ 2) * R ^ 2 = J T := by field_simp [hR2pos.ne']
  rw [hleft] at hmul
  have hRbound : (jUp R / (123 / 100) ^ 2) * R ^ 2 < 260 / 100 := by
    rw [jUp_at_R]
    have hsqrt := sqrt5_bounds.2
    norm_num [R]
    nlinarith [hsqrt]
  linarith

/-! ### 出口处更紧的 `β` 界 -/

/-- 当 `0≤β₁<β₂` 时，`𝓛` 关于 `β` 严格递增。 -/
lemma SensitivityData.varL_strictMonoOn_nonneg {s T : ℝ} {g : ℝ → ℝ}
    {r J η B : ℝ → ℝ} (h : SensitivityData s T g r J η B) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 T) {β1 β2 : ℝ} (hβ1 : 0 ≤ β1) (hβ12 : β1 < β2) :
    varL (r τ) (J τ) (Hfun g τ) β1 < varL (r τ) (J τ) (Hfun g τ) β2 := by
  have hr : 0 < r τ := h.r_pos hτ
  have hd : 0 < dDisc (J τ) (Hfun g τ) := h.d_pos hτ
  have ha1 : 0 < varA1 (r τ) (J τ) (Hfun g τ) := h.a1_pos hτ
  have hdiff : varL (r τ) (J τ) (Hfun g τ) β2 -
        varL (r τ) (J τ) (Hfun g τ) β1 =
      (β2 - β1) * (varA1 (r τ) (J τ) (Hfun g τ) +
        (β1 + β2) / dDisc (J τ) (Hfun g τ)) := by
    unfold varL
    field_simp [hr.ne', hd.ne']
    ring
  have hpos : 0 < (β2 - β1) *
      (varA1 (r τ) (J τ) (Hfun g τ) +
        (β1 + β2) / dDisc (J τ) (Hfun g τ)) := by
    apply mul_pos (by linarith)
    exact add_pos ha1 (div_pos (by linarith) hd)
  linarith

/-- 当 `β=48/100` 时 `𝓛<0`。 -/
lemma SensitivityData.varL_lt_zero_at_48 {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    varL (r τ) (J τ) (Hfun g τ) (48 / 100) < 0 := by
  have hmono := h.varL_strictMonoOn_nonneg hτ (β1 := 48 / 100) (β2 := 5 / 7)
    (by norm_num) (by norm_num)
  have h57 := h.varL_lt_zero_at_five_sevenths hτ
  linarith

/-- 若 `s>1.23`，则整段上 `β≤48/100`。 -/
lemma SensitivityData.beta_le_48_of_gt_123 {s T : ℝ} {g : ℝ → ℝ}
    {r J η B : ℝ → ℝ} (h : SensitivityData s T g r J η B)
    (hsgt : (123 / 100 : ℝ) < s) :
    ∀ τ ∈ Set.Icc 0 T, B τ / η τ ≤ 48 / 100 := by
  have hcont : ContinuousOn (fun t => B t / η t) (Set.Icc 0 T) :=
    h.hB_cont.div h.heta_cont (fun t ht => (h.eta_pos ht).ne')
  have hderiv : ∀ x ∈ Set.Ioo 0 T, HasDerivAt (fun t => B t / η t)
      (uSmall (J x) (Hfun g x) *
        varL (r x) (J x) (Hfun g x) (B x / η x)) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc 0 T := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    exact h.beta_hasDerivAt hx (h.eta_pos hxIcc).ne'
  have h0 : (fun t => B t / η t) 0 < 48 / 100 := by
    change B 0 / η 0 < 48 / 100
    rw [h.hB0, h.heta0, div_one]
    exact jUp_deriv_lt_48_of_gt_123 h.hs hsgt
  have hneg : ∀ x ∈ Set.Ioo 0 T, (fun t => B t / η t) x = 48 / 100 →
      (uSmall (J x) (Hfun g x) *
        varL (r x) (J x) (Hfun g x) (B x / η x)) < 0 := by
    intro x hx hxeq
    have hxIcc : x ∈ Set.Icc 0 T := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hL := h.varL_lt_zero_at_48 hxIcc
    have hxeq' : B x / η x = 48 / 100 := hxeq
    rw [hxeq']
    exact mul_neg_of_pos_of_neg (h.u_pos hxIcc) hL
  exact le_const_of_deriv_neg_at_eq (T := T) (c := 48 / 100) hcont hderiv h0 hneg

/-- 短时假设下出口处 `β>31/100`。 -/
lemma SensitivityData.beta_gt_31_of_short {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    (31 / 100 : ℝ) < B T / η T := by
  have hTpos : 0 < T := h.T_pos_of_rT_eq_R hrT
  have hRs : R - s ≤ 87 / 5000 := h.R_sub_s_le_short hT_le hrT
  let Gβ : ℝ → ℝ := fun t => B t / η t + (24 / 5 : ℝ) * (r t - s)
  have hcontG : ContinuousOn Gβ (Set.Icc 0 T) := by
    have hratio : ContinuousOn (fun t => B t / η t) (Set.Icc 0 T) :=
      h.hB_cont.div h.heta_cont (fun t ht => (h.eta_pos ht).ne')
    exact hratio.add (continuousOn_const.mul (h.hpost.hr_cont.sub continuousOn_const))
  have hderivG : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Gβ
      (uSmall (J t) (Hfun g t) *
        (varL (r t) (J t) (Hfun g t) (B t / η t) + 24 / 5)) t := by
    intro t ht
    have htIcc : t ∈ Set.Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hβd := h.beta_hasDerivAt ht (h.eta_pos htIcc).ne'
    have hrd : HasDerivAt r (uSmall (J t) (Hfun g t)) t :=
      (h.hpost.hr_ode t ⟨le_of_lt ht.1, ht.2⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hGd := hβd.add ((hrd.sub_const s).const_mul (24 / 5 : ℝ))
    convert hGd using 1
    ring
  have hGstrict : StrictMonoOn Gβ (Set.Icc 0 T) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T) hcontG
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderivG t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htIcc : t ∈ Set.Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hu := h.u_pos htIcc
      have hL := h.varL_gt_neg_24_over_5 htIcc (B t / η t)
      exact mul_pos hu (by linarith)
  have hGlt : Gβ 0 < Gβ T :=
    hGstrict ⟨le_rfl, le_of_lt hTpos⟩ ⟨le_of_lt hTpos, le_rfl⟩ hTpos
  have hGlt' : B 0 / η 0 < B T / η T + (24 / 5 : ℝ) * (R - s) := by
    simpa [Gβ, h.hpost.hr0, hrT] using hGlt
  have h0 := (h.beta_zero_bounds).1
  have hsub : (24 / 5 : ℝ) * (R - s) ≤ (24 / 5) * (87 / 5000) :=
    mul_le_mul_of_nonneg_left hRs (by norm_num)
  have hrat : (31 / 100 : ℝ) < 51 / 125 - (24 / 5) * (87 / 5000) := by norm_num
  linarith

/-! ### 小盒上的标量估计 -/

/-- 在 `J∈(2.48,2.60)`、`H∈[4.5,4.9]` 的小盒上估计 `d,u,W`。 -/
lemma short_box_bounds {Jv Hv : ℝ} (hJlo : (248 / 100 : ℝ) < Jv)
    (hJhi : Jv < 260 / 100) (hHlo : (9 / 2 : ℝ) ≤ Hv) (hHhi : Hv ≤ 49 / 10) :
    (116 / 100 : ℝ) < dDisc Jv Hv ∧ dDisc Jv Hv < 154 / 100 ∧
      (62 / 100 : ℝ) < uSmall Jv Hv ∧ uSmall Jv Hv < 77 / 100 ∧
      (171 / 100 : ℝ) < Jv - uSmall Jv Hv ∧
        Jv - uSmall Jv Hv < 198 / 100 := by
  have hJpos : 0 < Jv := by linarith
  have hJge : jOne ≤ Jv := by
    have hj : jOne < 248 / 100 := by norm_num [jOne]
    linarith
  have hcoef : 4 * A * b = 48 / 49 := by norm_num [A, b]
  have hradlo : (116 / 100 : ℝ) ^ 2 < Jv ^ 2 - 4 * A * b * Hv := by
    have hJsq : (248 / 100 : ℝ) ^ 2 < Jv ^ 2 := by nlinarith [hJlo, hJpos]
    have hterm : 4 * A * b * Hv ≤ 24 / 5 := by
      rw [hcoef]
      nlinarith [hHhi]
    have hrat : (116 / 100 : ℝ) ^ 2 < (248 / 100) ^ 2 - 24 / 5 := by norm_num
    nlinarith [hJsq, hterm, hrat]
  have hradhi : Jv ^ 2 - 4 * A * b * Hv < (154 / 100 : ℝ) ^ 2 := by
    have hJsq : Jv ^ 2 < (260 / 100 : ℝ) ^ 2 := by nlinarith [hJhi, hJpos]
    have hterm : (216 / 49 : ℝ) ≤ 4 * A * b * Hv := by
      rw [hcoef]
      nlinarith [hHlo]
    have hrat : (260 / 100 : ℝ) ^ 2 - 216 / 49 < (154 / 100) ^ 2 := by norm_num
    nlinarith [hJsq, hterm, hrat]
  have hdlo : (116 / 100 : ℝ) < dDisc Jv Hv := by
    unfold dDisc
    exact lt_sqrt_of_sq_lt hradlo
  have hdhi : dDisc Jv Hv < (154 / 100 : ℝ) := by
    unfold dDisc
    exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 154 / 100)).2 hradhi
  have hu_eq := uSmall_eq_rational (Jv := Jv) (Hv := Hv) hJge hHhi
  have hden_lo : (364 / 100 : ℝ) < Jv + dDisc Jv Hv := by linarith [hJlo, hdlo]
  have hden_hi : Jv + dDisc Jv Hv < 414 / 100 := by linarith [hJhi, hdhi]
  have hdenpos : 0 < Jv + dDisc Jv Hv := by linarith
  have hnum_lo : (18 / 7 : ℝ) ≤ 2 * b * Hv := by
    rw [show b = 2 / 7 by norm_num [b]]
    nlinarith [hHlo]
  have hnum_hi : 2 * b * Hv ≤ (14 / 5 : ℝ) := by
    rw [show b = 2 / 7 by norm_num [b]]
    nlinarith [hHhi]
  have hu_lo : (62 / 100 : ℝ) < uSmall Jv Hv := by
    rw [hu_eq]
    rw [lt_div_iff₀ hdenpos]
    have h1 : (62 / 100 : ℝ) * (Jv + dDisc Jv Hv) <
        (62 / 100) * (414 / 100) :=
      mul_lt_mul_of_pos_left hden_hi (by norm_num)
    have hrat : (62 / 100 : ℝ) * (414 / 100) < 18 / 7 := by norm_num
    linarith
  have hu_hi : uSmall Jv Hv < 77 / 100 := by
    rw [hu_eq]
    rw [div_lt_iff₀ hdenpos]
    have h1 : (77 / 100 : ℝ) * (364 / 100) <
        (77 / 100) * (Jv + dDisc Jv Hv) :=
      mul_lt_mul_of_pos_left hden_lo (by norm_num)
    have hrat : (14 / 5 : ℝ) < (77 / 100) * (364 / 100) := by norm_num
    linarith
  have hWlo : (171 / 100 : ℝ) < Jv - uSmall Jv Hv := by linarith [hJlo, hu_hi]
  have hWhi : Jv - uSmall Jv Hv < 198 / 100 := by linarith [hJhi, hu_lo]
  exact ⟨hdlo, hdhi, hu_lo, hu_hi, hWlo, hWhi⟩

/-- 出口处 `F=2W/r` 的短时盒界 `(2.73,3.17)`。 -/
lemma SensitivityData.short_F_bounds {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    (273 / 100 : ℝ) < varF (r T) (J T) (Hfun g T) ∧
      varF (r T) (J T) (Hfun g T) < 317 / 100 := by
  have hJlo := h.J_T_gt_248_of_short hT_le hrT
  have hJhi := h.J_T_lt_260_of_short hT_le hrT
  have hH := Hfun_bounds h.hg h.hT
  have hbox := short_box_bounds hJlo hJhi hH.1 hH.2
  obtain ⟨hdlo, hdhi, hulo, huhi, hWlo, hWhi⟩ := hbox
  constructor
  · unfold varF
    rw [hrT, show R = (5 / 4 : ℝ) by norm_num [R]]
    norm_num
    nlinarith [hWlo]
  · unfold varF
    rw [hrT, show R = (5 / 4 : ℝ) by norm_num [R]]
    norm_num
    nlinarith [hWhi]

/-- 出口处 `Λ=F-β` 的短时盒界 `(9/4,143/50)`。 -/
lemma SensitivityData.Lambda_short_bounds {s T : ℝ} {g : ℝ → ℝ}
    {r J η B : ℝ → ℝ} (h : SensitivityData s T g r J η B)
    (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    (9 / 4 : ℝ) < varF (r T) (J T) (Hfun g T) - B T / η T ∧
      varF (r T) (J T) (Hfun g T) - B T / η T < 143 / 50 := by
  have hF := h.short_F_bounds hT_le hrT
  have hsgt := h.s_gt_123_of_short hT_le hrT
  have hβu : B T / η T ≤ 48 / 100 :=
    h.beta_le_48_of_gt_123 hsgt T ⟨h.hT, le_rfl⟩
  have hβl : (31 / 100 : ℝ) < B T / η T := h.beta_gt_31_of_short hT_le hrT
  constructor <;> linarith

/-! ### 引理 2.4 前半部分 -/

/-- 出口处 `a=m b/(R² d)` 满足 `237/1000<a<316/1000`。 -/
theorem shortTime_a_bounds {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    (237 / 1000 : ℝ) < m * b / (R ^ 2 * dDisc (J T) (Hfun g T)) ∧
      m * b / (R ^ 2 * dDisc (J T) (Hfun g T)) < 316 / 1000 := by
  have hJlo := h.J_T_gt_248_of_short hT_le hrT
  have hJhi := h.J_T_lt_260_of_short hT_le hrT
  have hH := Hfun_bounds h.hg h.hT
  have hbox := short_box_bounds hJlo hJhi hH.1 hH.2
  obtain ⟨hdlo, hdhi, hulo, huhi, hWlo, hWhi⟩ := hbox
  have hdpos : 0 < dDisc (J T) (Hfun g T) := lt_trans (by norm_num) hdlo
  have hdenpos : 0 < R ^ 2 * dDisc (J T) (Hfun g T) :=
    mul_pos (pow_pos R_pos 2) hdpos
  have hprod_lo : R ^ 2 * (116 / 100 : ℝ) < R ^ 2 * dDisc (J T) (Hfun g T) :=
    mul_lt_mul_of_pos_left hdlo (pow_pos R_pos 2)
  have hprod_hi : R ^ 2 * dDisc (J T) (Hfun g T) < R ^ 2 * (154 / 100 : ℝ) :=
    mul_lt_mul_of_pos_left hdhi (pow_pos R_pos 2)
  constructor
  · rw [lt_div_iff₀ hdenpos]
    have hrat : (237 / 1000 : ℝ) * (R ^ 2 * (154 / 100)) < m * b := by
      norm_num [R, m, b]
    have hmul : (237 / 1000 : ℝ) * (R ^ 2 * dDisc (J T) (Hfun g T)) <
        (237 / 1000) * (R ^ 2 * (154 / 100)) :=
      mul_lt_mul_of_pos_left hprod_hi (by norm_num)
    linarith
  · rw [div_lt_iff₀ hdenpos]
    have hrat : m * b < (316 / 1000 : ℝ) * (R ^ 2 * (116 / 100)) := by
      norm_num [R, m, b]
    have hmul : (316 / 1000 : ℝ) * (R ^ 2 * (116 / 100)) <
        (316 / 1000) * (R ^ 2 * dDisc (J T) (Hfun g T)) :=
      mul_lt_mul_of_pos_left hprod_lo (by norm_num)
    linarith

/-- 出口处 `Γ` 满足 `10<Γ<153/10`。 -/
theorem shortTime_Gamma_bounds {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    (10 : ℝ) <
        (Hfun g T + uSmall (J T) (Hfun g T) ^ 2 / 2) *
          (varF (r T) (J T) (Hfun g T) - B T / η T) ∧
      (Hfun g T + uSmall (J T) (Hfun g T) ^ 2 / 2) *
          (varF (r T) (J T) (Hfun g T) - B T / η T) < 153 / 10 := by
  have hJlo := h.J_T_gt_248_of_short hT_le hrT
  have hJhi := h.J_T_lt_260_of_short hT_le hrT
  have hH := Hfun_bounds h.hg h.hT
  have hbox := short_box_bounds hJlo hJhi hH.1 hH.2
  obtain ⟨hdlo, hdhi, hulo, huhi, hWlo, hWhi⟩ := hbox
  have hΛ := h.Lambda_short_bounds hT_le hrT
  have hupos : 0 < uSmall (J T) (Hfun g T) := h.u_pos ⟨h.hT, le_rfl⟩
  let Ψ : ℝ := Hfun g T + uSmall (J T) (Hfun g T) ^ 2 / 2
  let Λ : ℝ := varF (r T) (J T) (Hfun g T) - B T / η T
  have hΨlo : (9 / 2 : ℝ) ≤ Ψ := by
    have hsq : 0 ≤ uSmall (J T) (Hfun g T) ^ 2 := sq_nonneg _
    dsimp [Ψ]
    nlinarith [hH.1, hsq]
  have hΨhi : Ψ < 26 / 5 := by
    have hsq : uSmall (J T) (Hfun g T) ^ 2 < (77 / 100 : ℝ) ^ 2 := by
      nlinarith [hupos, huhi]
    dsimp [Ψ]
    nlinarith [hH.2, hsq]
  have hΨpos : 0 < Ψ := lt_of_lt_of_le (by norm_num) hΨlo
  have hΛlo : (9 / 4 : ℝ) < Λ := hΛ.1
  have hΛhi : Λ < 143 / 50 := hΛ.2
  constructor
  · have h1 : (9 / 2 : ℝ) * (9 / 4) ≤ Ψ * (9 / 4) :=
      mul_le_mul_of_nonneg_right hΨlo (by norm_num)
    have h2 : Ψ * (9 / 4) < Ψ * Λ := mul_lt_mul_of_pos_left hΛlo hΨpos
    have hrat : (10 : ℝ) < (9 / 2 : ℝ) * (9 / 4) := by norm_num
    dsimp [Ψ, Λ] at h1 h2 ⊢
    linarith
  · have h1 : Ψ * Λ < Ψ * (143 / 50) := mul_lt_mul_of_pos_left hΛhi hΨpos
    have h2 : Ψ * (143 / 50) < (26 / 5 : ℝ) * (143 / 50) :=
      mul_lt_mul_of_pos_right hΨhi (by norm_num)
    have hrat : (26 / 5 : ℝ) * (143 / 50) < 153 / 10 := by norm_num
    dsimp [Ψ, Λ] at h1 h2 ⊢
    linarith

/-- 引理 2.4 前半部分合并形式。 -/
theorem shortTime_bounds {s T : ℝ} {g : ℝ → ℝ} {r J η B : ℝ → ℝ}
    (h : SensitivityData s T g r J η B) (hT_le : T ≤ 1 / 50) (hrT : r T = R) :
    ((237 / 1000 : ℝ) < m * b / (R ^ 2 * dDisc (J T) (Hfun g T)) ∧
        m * b / (R ^ 2 * dDisc (J T) (Hfun g T)) < 316 / 1000) ∧
      ((10 : ℝ) <
          (Hfun g T + uSmall (J T) (Hfun g T) ^ 2 / 2) *
            (varF (r T) (J T) (Hfun g T) - B T / η T) ∧
        (Hfun g T + uSmall (J T) (Hfun g T) ^ 2 / 2) *
            (varF (r T) (J T) (Hfun g T) - B T / η T) < 153 / 10) :=
  ⟨shortTime_a_bounds h hT_le hrT, shortTime_Gamma_bounds h hT_le hrT⟩

end TransonicReaction
