import TransonicVerification.Model.UpstreamDeriv

/-!
# 上游支的端点连续性与比较估计

本模块补齐 `Uup` 与 `jUp` 在闭区间 `[1,R]` 端点处的连续性，并证明
`Kfun r = ((jUp r)^2 - b * (9/2)) / r^4` 在 `[1,R]` 上连续且单调不增，
从而得到积分比较所需的代数估计。
-/

noncomputable section

namespace TransonicReaction

open Real Filter

open scoped Topology

lemma one_lt_R : (1 : ℝ) < R := by
  norm_num [R]

/-- 上游支在左端点 `1` 的右极限为 `2`。 -/
lemma Uup_tendsto_one : Tendsto Uup (𝓝[>] (1 : ℝ)) (𝓝 2) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [Ioo_mem_nhdsGT (one_lt_R : (1 : ℝ) < R)] with r hrIoo
    have hUmem := Uup_mem (r := r) ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
    linarith [hUmem.1, hb]
  · intro b hb
    by_cases hbR : Real.sqrt 5 < b
    · filter_upwards [Ioo_mem_nhdsGT (one_lt_R : (1 : ℝ) < R)] with r hrIoo
      have hUmem := Uup_mem (r := r) ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
      linarith [hUmem.2, hbR]
    · have hbRle : b ≤ Real.sqrt 5 := le_of_not_gt hbR
      let c : ℝ := (2 + b) / 2
      have hc2 : (2 : ℝ) < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hc_sqrt : c < Real.sqrt 5 := by dsimp [c]; linarith
      have hcIcc : c ∈ Set.Icc (2 : ℝ) (Real.sqrt 5) :=
        ⟨le_of_lt hc2, le_of_lt hc_sqrt⟩
      have hFc_lt : F0 c < 4 := by
        have hanti := F0_strictAntiOn
          (show (2 : ℝ) ∈ Set.Icc (2 : ℝ) (Real.sqrt 5) from
            ⟨le_rfl, two_le_sqrt_five⟩) hcIcc hc2
        rwa [F0_at_two] at hanti
      have hy_tend : Tendsto (fun r : ℝ => 4 / r ^ 4) (𝓝 (1 : ℝ)) (𝓝 4) := by
        have hcont : ContinuousAt (fun r : ℝ => 4 / r ^ 4) (1 : ℝ) := by
          have hpow : ContinuousAt (fun r : ℝ => r ^ 4) (1 : ℝ) := by fun_prop
          exact continuousAt_const.div hpow (pow_ne_zero 4 (by norm_num : (1 : ℝ) ≠ 0))
        simpa using hcont.tendsto
      have hy_lt : ∀ᶠ r in 𝓝 (1 : ℝ), F0 c < 4 / r ^ 4 :=
        (tendsto_order.1 hy_tend).1 (F0 c) hFc_lt
      have hy_lt' : ∀ᶠ r in 𝓝[>] (1 : ℝ), F0 c < 4 / r ^ 4 :=
        hy_lt.filter_mono nhdsWithin_le_nhds
      filter_upwards [hy_lt', Ioo_mem_nhdsGT (one_lt_R : (1 : ℝ) < R)] with r hy_lt hrIoo
      by_contra hnot
      have hb_le_U : b ≤ Uup r := le_of_not_gt hnot
      have hc_lt_U : c < Uup r := lt_of_lt_of_le hcb hb_le_U
      have hUmem := Uup_mem (r := r) ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
      have hFU_lt_Fc : F0 (Uup r) < F0 c := F0_strictAntiOn hcIcc hUmem hc_lt_U
      have hFU_eq : F0 (Uup r) = 4 / r ^ 4 :=
        Uup_spec ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
      linarith

/-- 上游支在右端点 `R` 的左极限为 `√5`。 -/
lemma Uup_tendsto_R : Tendsto Uup (𝓝[<] R) (𝓝 (Real.sqrt 5)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    by_cases hb2 : b < 2
    · filter_upwards [Ioo_mem_nhdsLT (one_lt_R : (1 : ℝ) < R)] with r hrIoo
      have hUmem := Uup_mem (r := r) ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
      linarith [hUmem.1, hb2]
    · have hb2le : (2 : ℝ) ≤ b := le_of_not_gt hb2
      let c : ℝ := (b + Real.sqrt 5) / 2
      have hbc : b < c := by dsimp [c]; linarith
      have hc_sqrt : c < Real.sqrt 5 := by dsimp [c]; linarith
      have hc2 : (2 : ℝ) < c := by linarith [hb2le, two_le_sqrt_five]
      have hcIcc : c ∈ Set.Icc (2 : ℝ) (Real.sqrt 5) :=
        ⟨le_of_lt hc2, le_of_lt hc_sqrt⟩
      have hsqrtIcc : Real.sqrt 5 ∈ Set.Icc (2 : ℝ) (Real.sqrt 5) :=
        ⟨two_le_sqrt_five, le_rfl⟩
      have hFc_gt : F0 (Real.sqrt 5) < F0 c :=
        F0_strictAntiOn hcIcc hsqrtIcc hc_sqrt
      have hRpos : (0 : ℝ) < R := by norm_num [R]
      have hy_tend : Tendsto (fun r : ℝ => 4 / r ^ 4) (𝓝 R) (𝓝 (F0 (Real.sqrt 5))) := by
        have hcont : ContinuousAt (fun r : ℝ => 4 / r ^ 4) R := by
          have hpow : ContinuousAt (fun r : ℝ => r ^ 4) R := by fun_prop
          exact continuousAt_const.div hpow (pow_ne_zero 4 hRpos.ne')
        have hyR : 4 / R ^ 4 = F0 (Real.sqrt 5) := by
          rw [F0_at_sqrt_five]
          norm_num [R]
        rw [← hyR]
        exact hcont.tendsto
      have hy_lt : ∀ᶠ r in 𝓝 R, 4 / r ^ 4 < F0 c :=
        (tendsto_order.1 hy_tend).2 (F0 c) hFc_gt
      have hy_lt' : ∀ᶠ r in 𝓝[<] R, 4 / r ^ 4 < F0 c :=
        hy_lt.filter_mono nhdsWithin_le_nhds
      filter_upwards [hy_lt', Ioo_mem_nhdsLT (one_lt_R : (1 : ℝ) < R)] with r hy_lt hrIoo
      by_contra hnot
      have hU_le_b : Uup r ≤ b := le_of_not_gt hnot
      have hU_lt_c : Uup r < c := lt_of_le_of_lt hU_le_b hbc
      have hUmem := Uup_mem (r := r) ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
      have hFc_lt_U : F0 c < F0 (Uup r) := F0_strictAntiOn hUmem hcIcc hU_lt_c
      have hFU_eq : F0 (Uup r) = 4 / r ^ 4 :=
        Uup_spec ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
      linarith
  · intro b hb
    filter_upwards [Ioo_mem_nhdsLT (one_lt_R : (1 : ℝ) < R)] with r hrIoo
    have hUmem := Uup_mem (r := r) ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
    linarith [hUmem.2, hb]

/-- 上游支在闭区间 `[1,R]` 上连续。 -/
lemma Uup_continuousOn : ContinuousOn Uup (Set.Icc (1 : ℝ) R) := by
  intro x hx
  rcases lt_or_eq_of_le hx.1 with h1x | hx1
  · rcases lt_or_eq_of_le hx.2 with hxR | hxR
    · exact (Uup_continuousAt ⟨h1x, hxR⟩).continuousWithinAt
    · subst hxR
      have hct : ContinuousWithinAt Uup (Set.Iio R) R := by
        change Tendsto Uup (𝓝[Set.Iio R] R) (𝓝 (Uup R))
        rw [Uup_at_R]
        exact Uup_tendsto_R
      exact (continuousWithinAt_Iio_iff_Iic.mp hct).mono (fun y hy => hy.2)
  · subst hx1
    have hct : ContinuousWithinAt Uup (Set.Ioi (1 : ℝ)) 1 := by
      change Tendsto Uup (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝 (Uup 1))
      rw [Uup_at_one]
      exact Uup_tendsto_one
    exact (continuousWithinAt_Ioi_iff_Ici.mp hct).mono (fun y hy => hy.1)

/-- `j` 在 `[2,√5]` 上连续（该区间不含零点）。 -/
lemma j_continuousOn_Icc : ContinuousOn j (Set.Icc (2 : ℝ) (Real.sqrt 5)) := by
  intro U hU
  have hUne : U ≠ 0 := by linarith [hU.1]
  exact (j_hasDerivAt hUne).continuousAt.continuousWithinAt

/-- `jUp` 在闭区间 `[1,R]` 上连续。 -/
lemma jUp_continuousOn : ContinuousOn jUp (Set.Icc (1 : ℝ) R) := by
  change ContinuousOn (fun x : ℝ => j (Uup x)) (Set.Icc (1 : ℝ) R)
  exact j_continuousOn_Icc.comp' Uup_continuousOn (fun r hr => Uup_mem hr)

/-- 积分比较中出现的辅助函数。 -/
def Kfun (r : ℝ) : ℝ := ((jUp r) ^ 2 - b * (9 / 2)) / r ^ 4

lemma Kfun_continuousOn : ContinuousOn Kfun (Set.Icc (1 : ℝ) R) := by
  intro r hr
  have hrpos : 0 < r := by linarith [hr.1]
  have hj : ContinuousWithinAt jUp (Set.Icc (1 : ℝ) R) r :=
    jUp_continuousOn.continuousWithinAt hr
  have hnum : ContinuousWithinAt (fun x : ℝ => (jUp x) ^ 2 - b * (9 / 2))
      (Set.Icc (1 : ℝ) R) r :=
    (hj.pow 2).sub continuousWithinAt_const
  have hden : ContinuousWithinAt (fun x : ℝ => x ^ 4) (Set.Icc (1 : ℝ) R) r :=
    continuousWithinAt_id.pow 4
  have hquot := hnum.div hden (pow_ne_zero 4 hrpos.ne')
  change ContinuousWithinAt (fun x : ℝ => ((jUp x) ^ 2 - b * (9 / 2)) / x ^ 4)
    (Set.Icc (1 : ℝ) R) r
  exact hquot

/-- `r∈(1,R)` 时 `Kfun` 的导数闭式。 -/
lemma Kfun_hasDerivAt {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) R) :
    HasDerivAt Kfun (-(24 / 7 : ℝ) * (Uup r) ^ 2 / r ^ 5) r := by
  have hrpos : 0 < r := by linarith [hr.1]
  have hU : Uup r ∈ Set.Ioo (2 : ℝ) (Real.sqrt 5) := Uup_mem_Ioo_of_mem_Ioo hr
  have hUne : Uup r ≠ 0 := by linarith [hU.1]
  have hJ := jUp_hasDerivAt hr
  have hnum : HasDerivAt (fun x : ℝ => (jUp x) ^ 2 - b * (9 / 2))
      (2 * jUp r * (2 * ((9 - (Uup r) ^ 2) / 5) / (gamma * r * Uup r))) r := by
    simpa using (hJ.pow 2).sub_const (b * (9 / 2))
  have hden : HasDerivAt (fun x : ℝ => x ^ 4) (4 * r ^ 3) r := by
    simpa using (hasDerivAt_pow 4 r)
  have hquot := hnum.div hden (pow_ne_zero 4 hrpos.ne')
  have hK : HasDerivAt Kfun
      (((2 * jUp r * (2 * ((9 - (Uup r) ^ 2) / 5) / (gamma * r * Uup r))) * r ^ 4
        - ((jUp r) ^ 2 - b * (9 / 2)) * (4 * r ^ 3)) / (r ^ 4) ^ 2) r := by
    change HasDerivAt (fun x : ℝ => ((jUp x) ^ 2 - b * (9 / 2)) / x ^ 4)
      (((2 * jUp r * (2 * ((9 - (Uup r) ^ 2) / 5) / (gamma * r * Uup r))) * r ^ 4
        - ((jUp r) ^ 2 - b * (9 / 2)) * (4 * r ^ 3)) / (r ^ 4) ^ 2) r
    exact hquot
  refine hK.congr_deriv ?_
  unfold jUp j A b gamma
  field_simp [hrpos.ne', hUne]
  ring

/-- `Kfun` 在 `[1,R]` 上单调不增。 -/
lemma Kfun_antitoneOn : AntitoneOn Kfun (Set.Icc (1 : ℝ) R) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun r : ℝ => -(24 / 7 : ℝ) * (Uup r) ^ 2 / r ^ 5)
    (convex_Icc (1 : ℝ) R) Kfun_continuousOn ?_ ?_
  · intro r hr
    rw [interior_Icc] at hr
    exact (Kfun_hasDerivAt hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    have hrpos : 0 < r := by linarith [hr.1]
    have hnum : -(24 / 7 : ℝ) * (Uup r) ^ 2 ≤ 0 := by
      have hsq : 0 ≤ (Uup r) ^ 2 := sq_nonneg _
      nlinarith
    have hden : 0 ≤ r ^ 5 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum hden

/-- 积分比较所用的上游代数估计。 -/
lemma jUp_sq_sub_le {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) R) :
    (jUp r) ^ 2 - b * (9 / 2) ≤ (jOne ^ 2 - b * (9 / 2)) * r ^ 4 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) R := by
    constructor <;> norm_num [R]
  have hKle : Kfun r ≤ Kfun 1 := Kfun_antitoneOn h1 hr hr.1
  unfold Kfun at hKle
  simp only [jUp_one, one_pow, div_one] at hKle
  have hrpos : 0 < r ^ 4 := by
    have hr' : 0 < r := by linarith [hr.1]
    positivity
  rw [div_le_iff₀ hrpos] at hKle
  exact hKle

end TransonicReaction
