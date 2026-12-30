import TransonicVerification.Model.Upstream

/-!
# 上游支的导数

本模块在 `(1,R)` 上证明 `Uup` 与 `jUp` 的一阶导数闭式，并给出
`jUp` 导数的正值性，供后续微分比较使用。
-/

noncomputable section

namespace TransonicReaction

open Real Filter

open scoped Topology

/-- `r∈(1,R)` 时上游解 `Uup r` 落在开区间 `(2,√5)`。 -/
lemma Uup_mem_Ioo_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) R) :
    Uup r ∈ Set.Ioo (2 : ℝ) (Real.sqrt 5) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) R := by
    constructor <;> norm_num [R]
  have hrIcc : r ∈ Set.Icc (1 : ℝ) R := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
  have hRmem : R ∈ Set.Icc (1 : ℝ) R := by
    constructor <;> norm_num [R]
  have hlt1 : Uup 1 < Uup r := Uup_strictMonoOn h1 hrIcc hr.1
  have hlt2 : Uup r < Uup R := Uup_strictMonoOn hrIcc hRmem hr.2
  rw [Uup_at_one] at hlt1
  rw [Uup_at_R] at hlt2
  exact ⟨hlt1, hlt2⟩

/-- `r∈(1,R)` 时 `Uup` 的一阶导数闭式。 -/
lemma Uup_hasDerivAt {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) R) :
    HasDerivAt Uup
      (2 * Uup r * (9 - (Uup r) ^ 2) /
        (3 * r * (2 * (Uup r) ^ 2 - 3))) r := by
  set U0 := Uup r
  have hU0 : U0 ∈ Set.Ioo (2 : ℝ) (Real.sqrt 5) := Uup_mem_Ioo_of_mem_Ioo hr
  have hrIcc : r ∈ Set.Icc (1 : ℝ) R := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
  have hrpos : 0 < r := by linarith [hr.1]
  have hspec : F0 U0 = 4 / r ^ 4 := Uup_spec hrIcc
  have hUpow : U0 ^ 2 < 5 := by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpow : U0 ^ 2 < (Real.sqrt 5) ^ 2 :=
      pow_lt_pow_left₀ hU0.2 (by linarith [hU0.1]) (by norm_num)
    simpa [h5] using hpow
  have hUne : U0 ≠ 0 := by linarith [hU0.1]
  have hApos : 0 < (9 - U0 ^ 2) / 5 := by nlinarith
  have h9ne : 9 - U0 ^ 2 ≠ 0 := by nlinarith
  have h32neg : 3 - 2 * U0 ^ 2 < 0 := by nlinarith [hU0.1]
  have h23pos : 0 < 2 * U0 ^ 2 - 3 := by nlinarith [hU0.1]
  have h32ne : 3 - 2 * U0 ^ 2 ≠ 0 := ne_of_lt h32neg
  have h23ne : 2 * U0 ^ 2 - 3 ≠ 0 := ne_of_gt h23pos
  have h32ne' : 3 - U0 ^ 2 * 2 ≠ 0 := by
    intro h
    apply h32ne
    linarith
  have h23ne' : U0 ^ 2 * 2 - 3 ≠ 0 := by
    intro h
    apply h23ne
    linarith
  have hpoly : ((9 - U0 ^ 2) / 5) ^ 5 * U0 ^ 2 * r ^ 4 = 4 := by
    have h := congrArg (fun x : ℝ => x * r ^ 4) hspec
    unfold F0 at h
    rw [div_mul_cancel₀ _ (pow_ne_zero 4 hrpos.ne')] at h
    exact h
  let d0 : ℝ := ((9 - U0 ^ 2) / 5) ^ 4 * (6 * U0 * (3 - 2 * U0 ^ 2) / 5)
  have hF0deriv : HasDerivAt F0 d0 U0 := by
    simpa [d0] using F0_hasDerivAt U0
  have hcont : ContDiffAt ℝ 1 F0 U0 := by
    unfold F0
    fun_prop
  have hstrict : HasStrictDerivAt F0 d0 U0 :=
    hcont.hasStrictDerivAt hF0deriv one_ne_zero
  have hd0ne : d0 ≠ 0 := by
    intro h
    have hneg := F0_deriv_neg hU0
    rw [hF0deriv.deriv, h] at hneg
    exact lt_irrefl 0 hneg
  let g : ℝ → ℝ := hstrict.localInverse F0 d0 U0 hd0ne
  have hg_strict : HasStrictDerivAt g d0⁻¹ (F0 U0) := by
    simpa [g] using hstrict.to_localInverse hd0ne
  have hg_deriv : HasDerivAt g d0⁻¹ (F0 U0) := hg_strict.hasDerivAt
  have hg_cont : ContinuousAt g (F0 U0) := hg_deriv.continuousAt
  have hy_cont : ContinuousAt (fun r' : ℝ => 4 / r' ^ 4) r := by
    have hpow : ContinuousAt (fun r' : ℝ => r' ^ 4) r := by fun_prop
    exact continuousAt_const.div hpow (pow_ne_zero 4 hrpos.ne')
  have hy_tend : Tendsto (fun r' : ℝ => 4 / r' ^ 4) (𝓝 r) (𝓝 (F0 U0)) := by
    rw [hspec]
    exact hy_cont.tendsto
  have hright : ∀ᶠ y in 𝓝 (F0 U0), F0 (g y) = y :=
    hstrict.eventually_right_inverse hd0ne
  have hg_image : g (F0 U0) = U0 :=
    (hstrict.eventually_left_inverse hd0ne).self_of_nhds
  have hmem : ∀ᶠ r' in 𝓝 r, g (4 / r' ^ 4) ∈ Set.Ioo (2 : ℝ) (Real.sqrt 5) := by
    have hcomp : Tendsto (fun r' : ℝ => g (4 / r' ^ 4)) (𝓝 r) (𝓝 U0) := by
      have h0 : Tendsto (g ∘ fun r' : ℝ => 4 / r' ^ 4) (𝓝 r) (𝓝 (g (F0 U0))) :=
        hg_cont.tendsto.comp hy_tend
      simpa [Function.comp_def, hg_image] using h0
    exact hcomp.eventually (isOpen_Ioo.mem_nhds hU0)
  have hFg : ∀ᶠ r' in 𝓝 r, F0 (g (4 / r' ^ 4)) = 4 / r' ^ 4 :=
    hy_tend.eventually hright
  have hr_event : ∀ᶠ r' in 𝓝 r, r' ∈ Set.Icc (1 : ℝ) R :=
    mem_of_superset (isOpen_Ioo.mem_nhds hr) (fun _ hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have heq : Uup =ᶠ[𝓝 r] fun r' => g (4 / r' ^ 4) := by
    filter_upwards [hr_event, hmem, hFg] with r' hr' hmem' hFg'
    exact Uup_eq_of hr' ⟨le_of_lt hmem'.1, le_of_lt hmem'.2⟩ hFg'
  have hy_deriv : HasDerivAt (fun r' : ℝ => 4 / r' ^ 4) (-(16 / r ^ 5)) r := by
    have hpow : HasDerivAt (fun r' : ℝ => r' ^ 4) (4 * r ^ 3) r := by
      simpa using (hasDerivAt_pow 4 r)
    have hconst : HasDerivAt (fun _ : ℝ => (4 : ℝ)) 0 r := hasDerivAt_const r 4
    have hdiv := hconst.div hpow (pow_ne_zero 4 hrpos.ne')
    convert hdiv using 1
    field_simp [hrpos.ne']
    ring
  have hcomp : HasDerivAt (fun r' : ℝ => g (4 / r' ^ 4))
      (d0⁻¹ * (-(16 / r ^ 5))) r := by
    have hg_at : HasDerivAt g d0⁻¹ (4 / r ^ 4) := by
      simpa [hspec] using hg_deriv
    simpa [Function.comp_def] using hg_at.comp r hy_deriv
  have hUup_deriv : HasDerivAt Uup (d0⁻¹ * (-(16 / r ^ 5))) r :=
    hcomp.congr_of_eventuallyEq heq
  refine hUup_deriv.congr_deriv ?_
  unfold d0
  field_simp [hrpos.ne', hUne, hApos.ne', h9ne, h32ne', h23ne']
  field_simp [h32ne', h23ne']
  nlinarith [hpoly]

/-- `r∈(1,R)` 时 `Uup` 连续。 -/
lemma Uup_continuousAt {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) R) : ContinuousAt Uup r :=
  (Uup_hasDerivAt hr).continuousAt

/-- `j` 在非零点的导数。 -/
lemma j_hasDerivAt {U : ℝ} (hU : U ≠ 0) :
    HasDerivAt j (A - b * (9 / 2) / U ^ 2) U := by
  have h1 : HasDerivAt (fun x : ℝ => A * x) A U := by
    simpa using (hasDerivAt_id U).const_mul A
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-((U ^ 2)⁻¹)) U := hasDerivAt_inv hU
  have h2 : HasDerivAt (fun x : ℝ => b * (9 / 2) / x)
      (b * (9 / 2) * -((U ^ 2)⁻¹)) U := by
    have h := hinv.const_mul (b * (9 / 2))
    simpa [div_eq_mul_inv] using h
  have hsum := h1.add h2
  convert hsum using 1
  · ext x
    simp [j, div_eq_mul_inv]
  · field_simp [hU]
    ring

/-- `r∈(1,R)` 时 `jUp` 的一阶导数闭式。 -/
lemma jUp_hasDerivAt {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) R) :
    HasDerivAt jUp
      (2 * ((9 - (Uup r) ^ 2) / 5) / (gamma * r * Uup r)) r := by
  have hU : Uup r ∈ Set.Ioo (2 : ℝ) (Real.sqrt 5) := Uup_mem_Ioo_of_mem_Ioo hr
  have hrpos : 0 < r := by linarith [hr.1]
  have hUne : Uup r ≠ 0 := by linarith [hU.1]
  have hUpow : (Uup r) ^ 2 < 5 := by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpow : (Uup r) ^ 2 < (Real.sqrt 5) ^ 2 :=
      pow_lt_pow_left₀ hU.2 (by linarith [hU.1]) (by norm_num)
    simpa [h5] using hpow
  have h23ne : 2 * (Uup r) ^ 2 - 3 ≠ 0 := by
    have hpos : 0 < 2 * (Uup r) ^ 2 - 3 := by nlinarith [hU.1]
    exact ne_of_gt hpos
  have h23ne' : (Uup r) ^ 2 * 2 - 3 ≠ 0 := by
    intro h
    apply h23ne
    linarith
  have hU2ne : (Uup r) ^ 2 ≠ 0 := pow_ne_zero 2 hUne
  have hj := j_hasDerivAt hUne
  have hUup := Uup_hasDerivAt hr
  have hcomp := hj.comp r hUup
  have hcomp' : HasDerivAt jUp
      ((6 / 7 - 9 / 7 / (Uup r) ^ 2) *
        (2 * Uup r * (9 - (Uup r) ^ 2) /
          (3 * r * (2 * (Uup r) ^ 2 - 3)))) r := by
    change HasDerivAt (fun x : ℝ => j (Uup x))
      ((6 / 7 - 9 / 7 / (Uup r) ^ 2) *
        (2 * Uup r * (9 - (Uup r) ^ 2) /
          (3 * r * (2 * (Uup r) ^ 2 - 3)))) r
    simpa [Function.comp_def] using hcomp
  refine hcomp'.congr_deriv ?_
  unfold gamma
  field_simp [hrpos.ne', hUne, hU2ne, h23ne, h23ne']
  ring

/-- `jUp` 的导数可写成 `2(jUp-Uup)/r`。 -/
lemma jUp_deriv_eq {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) R) :
    deriv jUp r = 2 * (jUp r - Uup r) / r := by
  rw [(jUp_hasDerivAt hr).deriv]
  have hU : Uup r ∈ Set.Ioo (2 : ℝ) (Real.sqrt 5) := Uup_mem_Ioo_of_mem_Ioo hr
  have hrpos : 0 < r := by linarith [hr.1]
  have hUne : Uup r ≠ 0 := by linarith [hU.1]
  unfold jUp j A b gamma
  field_simp [hrpos.ne', hUne]
  ring

/-- `r∈(1,R)` 时 `jUp` 的导数为正。 -/
lemma jUp_deriv_pos {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) R) :
    0 < deriv jUp r := by
  rw [(jUp_hasDerivAt hr).deriv]
  have hU : Uup r ∈ Set.Ioo (2 : ℝ) (Real.sqrt 5) := Uup_mem_Ioo_of_mem_Ioo hr
  have hrpos : 0 < r := by linarith [hr.1]
  have hUpos : 0 < Uup r := by linarith [hU.1]
  have hUpow : (Uup r) ^ 2 < 5 := by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpow : (Uup r) ^ 2 < (Real.sqrt 5) ^ 2 :=
      pow_lt_pow_left₀ hU.2 (by linarith [hU.1]) (by norm_num)
    simpa [h5] using hpow
  have hnum : 0 < 9 - (Uup r) ^ 2 := by linarith
  have hgamma : 0 < gamma := by norm_num [gamma]
  positivity

end TransonicReaction
