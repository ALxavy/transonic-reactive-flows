import TransonicVerification.Analysis.AnalyticODE

/-!
# 通用解析 ODE 流示例

例子检查局部解析、非自治非线性、变化初值、双侧时间以及无穷维路径空间。
-/

noncomputable section

namespace TransonicReaction

open Filter Set
open scoped Topology

private def localNonlinearField (p : ℝ × ℝ) : ℝ :=
  if |p.1| < 1 ∧ |p.2| < 1 then p.1 + p.2 ^ 2 else 0

private theorem localNonlinearField_analyticAt :
    AnalyticAt ℝ localNonlinearField (0 : ℝ × ℝ) := by
  have hpoly : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1 + p.2 ^ 2) 0 :=
    analyticAt_fst.fun_add (analyticAt_snd.fun_pow 2)
  apply hpoly.congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (by norm_num : (0 : ℝ) < 1)] with p hp
  have hp' : ‖p‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hp
  have ht : |p.1| < 1 := by
    simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans_lt hp'
  have hx : |p.2| < 1 := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le p).trans_lt hp'
  simp [localNonlinearField, ht, hx]

example :
    ∃ φ : ℝ × ℝ → ℝ,
      AnalyticAt ℝ φ (0, 0) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), φ (x, 0) = x) ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)),
        HasDerivAt (fun t => φ (p.1, t)) (localNonlinearField (p.2, φ p)) p.2) := by
  obtain ⟨φ, ha, _, hi, hd, _⟩ :=
    exists_analyticODEFlow_unique localNonlinearField 0 0 (by
      have hzero : ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := by simp
      rw [hzero]
      exact localNonlinearField_analyticAt)
  exact ⟨φ, ha, hi, hd⟩

private theorem explicitTimeSolution_hasDerivAt (x t₀ t : ℝ) :
    HasDerivAt (fun s : ℝ => x + (s ^ 2 - t₀ ^ 2) / 2) t t := by
  have hd := ((((hasDerivAt_id t).pow 2).sub_const (t₀ ^ 2)).div_const (2 : ℝ)).const_add x
  convert hd using 1 <;> simp [id_eq]

/-- 非自治方程 `y' = t` 的流在初始时间两侧与显式解一致。 -/
example (t₀ : ℝ) :
    ∃ φ : ℝ × ℝ → ℝ,
      AnalyticAt ℝ φ (0, t₀) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), φ (x, t₀) = x) ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), t₀),
        HasDerivAt (fun t => φ (p.1, t)) p.2 p.2) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), ∃ ε > 0, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        φ (x, t) = x + (t ^ 2 - t₀ ^ 2) / 2) := by
  have hF : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (t₀, 0) := analyticAt_fst
  obtain ⟨φ, ha, _, hi, hd, hu⟩ :=
    exists_analyticODEFlow_unique (fun p : ℝ × ℝ => p.1) t₀ 0 hF
  refine ⟨φ, ha, hi, hd, ?_⟩
  filter_upwards [hu] with x hx
  have hinit : x + (t₀ ^ 2 - t₀ ^ 2) / 2 = x := by ring
  have hode : ∀ᶠ t in 𝓝 t₀,
      HasDerivAt (fun s : ℝ => x + (s ^ 2 - t₀ ^ 2) / 2) t t :=
    Filter.Eventually.of_forall (explicitTimeSolution_hasDerivAt x t₀)
  have heq := (hx (fun t => x + (t ^ 2 - t₀ ^ 2) / 2) hinit hode).symm
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp heq
  refine ⟨ε, hε, ?_⟩
  intro t ht
  apply hball
  have hmem : t ∈ Metric.ball t₀ ε := by
    rw [Real.ball_eq_Ioo]
    exact ht
  exact hmem

/-- 状态空间本身可以是无限维连续路径 Banach 空间。 -/
example :
    ∃ φ : AnalyticODEPath ℝ × ℝ → AnalyticODEPath ℝ,
      AnalyticAt ℝ φ (0, 0) ∧
      (∀ᶠ x in 𝓝 (0 : AnalyticODEPath ℝ), φ (x, 0) = x) ∧
      (∀ᶠ p in 𝓝 ((0 : AnalyticODEPath ℝ), (0 : ℝ)),
        HasDerivAt (fun t => φ (p.1, t)) (φ p) p.2) := by
  have hF : AnalyticAt ℝ (fun p : ℝ × AnalyticODEPath ℝ => p.2) (0, 0) :=
    analyticAt_snd
  obtain ⟨φ, ha, _, hi, hd, _⟩ :=
    exists_analyticODEFlow_unique (fun p : ℝ × AnalyticODEPath ℝ => p.2) 0 0 hF
  exact ⟨φ, ha, hi, hd⟩

end TransonicReaction
