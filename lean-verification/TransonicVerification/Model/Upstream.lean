import TransonicVerification.Model.StateBounds

/-!
# 上游无反应等熵支 `j(r)`

本模块证明式 (2.2.3) 的上游支存在唯一，并定义 `U(r)` 与 `j(r)=j(U(r))`。
`U(r)` 是 `[2,√5]` 上函数
`F0(U)=((9-U²)/5)^5 U²`
的唯一反函数分支，满足 `F0(U(r)) r^4 = 4`。
-/

noncomputable section

namespace TransonicReaction

open Real

/-- 式 (2.2.3) 消去密度后的上游函数（未乘 `r^4`）。 -/
def F0 (U : ℝ) : ℝ := ((9 - U ^ 2) / 5) ^ 5 * U ^ 2

lemma F0_continuous : Continuous F0 := by
  unfold F0
  fun_prop

lemma F0_at_two : F0 2 = 4 := by
  norm_num [F0]

lemma two_le_sqrt_five : (2 : ℝ) ≤ Real.sqrt 5 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

lemma F0_at_sqrt_five : F0 (Real.sqrt 5) = 1024 / 625 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold F0
  rw [h5]
  norm_num

lemma F0_hasDerivAt (U : ℝ) :
    HasDerivAt F0 (((9 - U ^ 2) / 5) ^ 4 * (6 * U * (3 - 2 * U ^ 2) / 5)) U := by
  unfold F0
  have hbase : HasDerivAt (fun x : ℝ => (9 - x ^ 2) / 5) (-(2 * U) / 5) U := by
    have hx : HasDerivAt (fun x : ℝ => x ^ 2) (2 * U) U := by
      simpa using (hasDerivAt_pow 2 U)
    have h9 : HasDerivAt (fun x : ℝ => 9 - x ^ 2) (-(2 * U)) U := by
      have hsub := (hasDerivAt_const U (9 : ℝ)).sub hx
      rw [show (fun x : ℝ => 9) - (fun x : ℝ => x ^ 2) =
        (fun x : ℝ => 9 - x ^ 2) from rfl] at hsub
      simpa using hsub
    have hdiv := h9.div_const 5
    convert hdiv using 1
  have hpow : HasDerivAt (fun x : ℝ => ((9 - x ^ 2) / 5) ^ 5)
      (5 * ((9 - U ^ 2) / 5) ^ 4 * (-(2 * U) / 5)) U :=
    hbase.pow 5
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * U) U := by
    simpa using (hasDerivAt_pow 2 U)
  have hprod := hpow.mul hsq
  convert hprod using 1
  ring

lemma F0_deriv_neg {U : ℝ} (hU : U ∈ Set.Ioo (2 : ℝ) (Real.sqrt 5)) :
    deriv F0 U < 0 := by
  have h2 : 2 < U := hU.1
  have hUpos : 0 < U := by linarith
  have hsq : U ^ 2 < 5 := by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hU5 : U < Real.sqrt 5 := hU.2
    have hpow : U ^ 2 < (Real.sqrt 5) ^ 2 :=
      pow_lt_pow_left₀ hU5 (by linarith) (by norm_num)
    simpa [h5] using hpow
  have hg : 0 < (9 - U ^ 2) / 5 := by nlinarith
  have hterm : 3 - 2 * U ^ 2 < 0 := by nlinarith
  have hneg : 6 * U * (3 - 2 * U ^ 2) / 5 < 0 := by
    have hpos : 0 < 6 * U / 5 := by positivity
    have := mul_neg_of_pos_of_neg hpos hterm
    convert this using 1
    ring
  rw [(F0_hasDerivAt U).deriv]
  exact mul_neg_of_pos_of_neg (pow_pos hg 4) hneg

lemma F0_strictAntiOn : StrictAntiOn F0 (Set.Icc (2 : ℝ) (Real.sqrt 5)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) F0_continuous.continuousOn
  intro U hU
  rw [interior_Icc] at hU
  exact F0_deriv_neg hU

lemma upstream_value_mem {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) R) :
    4 / r ^ 4 ∈ Set.Icc (1024 / 625 : ℝ) 4 := by
  have hr1 : 1 ≤ r := hr.1
  have hrR : r ≤ 5 / 4 := by simpa [R] using hr.2
  have hrpos : 0 < r := by linarith
  have hpowpos : 0 < r ^ 4 := by positivity
  have hpow_le : r ^ 4 ≤ (5 / 4 : ℝ) ^ 4 := by
    exact pow_le_pow_left₀ (by linarith) hrR 4
  have hpow_ge : (1 : ℝ) ^ 4 ≤ r ^ 4 := by
    exact pow_le_pow_left₀ (by norm_num) hr1 4
  constructor
  · rw [le_div_iff₀ hpowpos]
    norm_num
    nlinarith
  · rw [div_le_iff₀ hpowpos]
    nlinarith

/-- 对每个 `r∈[1,R]`，上游等熵方程有唯一解 `U∈[2,√5]`。 -/
lemma upstream_exists_unique (r : ℝ) (hr : r ∈ Set.Icc (1 : ℝ) R) :
    ∃! U : ℝ, U ∈ Set.Icc (2 : ℝ) (Real.sqrt 5) ∧ F0 U = 4 / r ^ 4 := by
  have hymem := upstream_value_mem hr
  have hrange : 4 / r ^ 4 ∈ F0 '' Set.Icc (2 : ℝ) (Real.sqrt 5) := by
    apply (intermediate_value_Icc' (a := (2 : ℝ)) (b := Real.sqrt 5)
      two_le_sqrt_five F0_continuous.continuousOn)
    rw [F0_at_sqrt_five, F0_at_two]
    exact hymem
  rcases hrange with ⟨U, hUmem, hFU⟩
  refine ⟨U, ⟨hUmem, hFU⟩, ?_⟩
  intro V hV
  apply F0_strictAntiOn.injOn hV.1 hUmem
  rw [hV.2, hFU]

/-- 选择上游解支；在 `[1,R]` 外取默认值 2，性质不依赖该延拓。 -/
noncomputable def Uup (r : ℝ) : ℝ :=
  if hr : r ∈ Set.Icc (1 : ℝ) R then
    Classical.choose (upstream_exists_unique r hr)
  else 2

lemma Uup_mem {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) R) :
    Uup r ∈ Set.Icc (2 : ℝ) (Real.sqrt 5) := by
  unfold Uup
  rw [dite_eq_left hr]
  exact (Classical.choose_spec (upstream_exists_unique r hr)).1.1

lemma Uup_spec {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) R) :
    F0 (Uup r) = 4 / r ^ 4 := by
  unfold Uup
  rw [dite_eq_left hr]
  exact (Classical.choose_spec (upstream_exists_unique r hr)).1.2

lemma Uup_eq_of {r U : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) R)
    (hU : U ∈ Set.Icc (2 : ℝ) (Real.sqrt 5)) (hFU : F0 U = 4 / r ^ 4) :
    Uup r = U := by
  have hspec := (Classical.choose_spec (upstream_exists_unique r hr))
  unfold Uup
  rw [dite_eq_left hr]
  exact (hspec.2 U ⟨hU, hFU⟩).symm

lemma Uup_strictMonoOn : StrictMonoOn Uup (Set.Icc (1 : ℝ) R) := by
  intro r1 hr1 r2 hr2 h12
  have hU1 := Uup_mem hr1
  have hU2 := Uup_mem hr2
  have hr1pos : 0 < r1 := by linarith [hr1.1]
  have hr2pos : 0 < r2 := by linarith [hr2.1]
  have hpow : r1 ^ 4 < r2 ^ 4 := pow_lt_pow_left₀ h12 (by linarith) (by norm_num)
  have hy : 4 / r2 ^ 4 < 4 / r1 ^ 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hFlt : F0 (Uup r2) < F0 (Uup r1) := by
    rw [Uup_spec hr2, Uup_spec hr1]
    exact hy
  exact (F0_strictAntiOn.lt_iff_gt hU2 hU1).mp hFlt

lemma Uup_at_one : Uup 1 = 2 := by
  apply Uup_eq_of (r := 1)
  · norm_num [R]
  · constructor
    · norm_num
    · exact two_le_sqrt_five
  · rw [F0_at_two]
    norm_num [R]

lemma Uup_at_R : Uup R = Real.sqrt 5 := by
  apply Uup_eq_of (r := R)
  · constructor <;> norm_num [R]
  · constructor
    · have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hnonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      nlinarith
    · exact le_rfl
  · rw [F0_at_sqrt_five]
    norm_num [R]

/-- 上游等熵支 `j(r)=j(U(r))`。 -/
def jUp (r : ℝ) : ℝ := j (Uup r)

lemma j_strictMono_of_two_le {U V : ℝ} (hU : 2 ≤ U) (hUV : U < V) :
    j U < j V := by
  have hVpos : 0 < V := by linarith
  have hUpos : 0 < U := by linarith
  have hneg : 0 < 6 * U * V - 9 := by nlinarith
  have hdiff : j V - j U = (V - U) * (6 * U * V - 9) / (7 * U * V) := by
    unfold j A b
    field_simp [hUpos.ne', hVpos.ne']
    ring
  have hpos : 0 < j V - j U := by
    rw [hdiff]
    positivity
  linarith

lemma jUp_ge_jOne {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) R) :
    jOne ≤ jUp r := by
  have hU := Uup_mem hr
  have hU2 : 2 ≤ Uup r := hU.1
  by_cases heq : Uup r = 2
  · unfold jUp
    rw [heq]
    rw [show j 2 = jOne by rw [j_one]; rfl]
  · have hlt : 2 < Uup r := lt_of_le_of_ne hU2 (Ne.symm heq)
    have h := j_strictMono_of_two_le (le_refl (2 : ℝ)) hlt
    have h2 : j 2 = jOne := by rw [j_one]; rfl
    unfold jUp
    linarith

lemma jUp_one : jUp 1 = jOne := by
  unfold jUp jOne
  rw [Uup_at_one]
  exact j_one

lemma jUp_at_R : jUp R = 39 * Real.sqrt 5 / 35 := by
  unfold jUp
  rw [Uup_at_R]
  exact j_at_R

lemma jUp_strictMonoOn : StrictMonoOn jUp (Set.Icc (1 : ℝ) R) := by
  intro r1 hr1 r2 hr2 h12
  have hU := Uup_strictMonoOn hr1 hr2 h12
  have hU1 := Uup_mem hr1
  exact j_strictMono_of_two_le hU1.1 hU

end TransonicReaction
