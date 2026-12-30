import Mathlib

/-!
# 实 Banach 空间上的局部解析 ODE 流

本模块构造路径空间上的 Picard 积分方程，并证明仅在基点附近解析的
非自治向量场存在对初值和时间联合解析的局部流及局部唯一性。
-/

noncomputable section

namespace TransonicReaction

open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval ENNReal ContDiff

/-- 包含零和一的固定归一化时间区间。 -/
abbrev AnalyticODEInterval := Set.Icc (-(2 : ℝ)) 2

section Extend

variable {E : Type*} [TopologicalSpace E]

/-- 通过端点投影将区间上的连续路径延拓到实轴。 -/
def analyticODEPathExtend (f : C(AnalyticODEInterval, E)) (t : ℝ) : E :=
  f (Set.projIcc (-(2 : ℝ)) 2 (by norm_num) t)

theorem continuous_analyticODEPathExtend (f : C(AnalyticODEInterval, E)) :
    Continuous (analyticODEPathExtend f) :=
  f.continuous.comp continuous_projIcc

@[simp] theorem analyticODEPathExtend_of_mem (f : C(AnalyticODEInterval, E))
    (t : AnalyticODEInterval) : analyticODEPathExtend f t = f t := by
  simp [analyticODEPathExtend]

end Extend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- 从零出发的变上限积分，仍为归一化区间上的连续路径。 -/
def analyticODEPrimitivePath (f : C(AnalyticODEInterval, E)) :
    C(AnalyticODEInterval, E) :=
  ⟨fun t => ∫ u in (0 : ℝ)..(t : ℝ), analyticODEPathExtend f u,
    (differentiable_integral_of_continuous (continuous_analyticODEPathExtend f)).continuous.comp
      continuous_subtypeVal⟩

@[simp] theorem analyticODEPrimitivePath_apply
    (f : C(AnalyticODEInterval, E)) (t : AnalyticODEInterval) :
    analyticODEPrimitivePath f t =
      ∫ u in (0 : ℝ)..(t : ℝ), analyticODEPathExtend f u := rfl

theorem norm_analyticODEPrimitivePath_le (f : C(AnalyticODEInterval, E)) :
    ‖analyticODEPrimitivePath f‖ ≤ 2 * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  have ht : |(t : ℝ)| ≤ 2 := abs_le.mpr ⟨t.2.1, t.2.2⟩
  calc
    ‖analyticODEPrimitivePath f t‖
        ≤ ‖f‖ * |(t : ℝ)| := by
          simpa using
            (norm_integral_le_of_norm_le_const
              (a := (0 : ℝ)) (b := (t : ℝ))
              (f := analyticODEPathExtend f) (C := ‖f‖)
              (fun u _ => f.norm_coe_le_norm _))
    _ ≤ ‖f‖ * 2 := mul_le_mul_of_nonneg_left ht (norm_nonneg f)
    _ = 2 * ‖f‖ := mul_comm _ _

private def analyticODEPrimitiveLinear :
    C(AnalyticODEInterval, E) →ₗ[ℝ] C(AnalyticODEInterval, E) where
  toFun := analyticODEPrimitivePath
  map_add' f g := by
    ext t
    change (∫ u in (0 : ℝ)..(t : ℝ),
      (analyticODEPathExtend f u + analyticODEPathExtend g u)) = _
    rw [integral_add
      ((continuous_analyticODEPathExtend f).intervalIntegrable _ _)
      ((continuous_analyticODEPathExtend g).intervalIntegrable _ _)]
    rfl
  map_smul' c f := by
    ext t
    change (∫ u in (0 : ℝ)..(t : ℝ), c • analyticODEPathExtend f u) = _
    rw [intervalIntegral.integral_smul]
    rfl

/-- 变上限积分是路径 Banach 空间上的有界线性算子。 -/
def analyticODEPrimitive :
    C(AnalyticODEInterval, E) →L[ℝ] C(AnalyticODEInterval, E) :=
  analyticODEPrimitiveLinear.mkContinuous 2 norm_analyticODEPrimitivePath_le

@[simp] theorem analyticODEPrimitive_apply
    (f : C(AnalyticODEInterval, E)) (t : AnalyticODEInterval) :
    analyticODEPrimitive f t =
      ∫ u in (0 : ℝ)..(t : ℝ), analyticODEPathExtend f u := rfl

theorem norm_analyticODEPrimitive_le :
    ‖(analyticODEPrimitive (E := E))‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le (analyticODEPrimitiveLinear (E := E)) (by norm_num)
    norm_analyticODEPrimitivePath_le

section MultilinearLift

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def analyticODEMultilinearPath {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y)
    (v : Fin n → C(AnalyticODEInterval, X)) : C(AnalyticODEInterval, Y) :=
  ⟨fun t => p (fun i => v i t),
    p.cont.comp (continuous_pi fun i => (v i).continuous)⟩

private theorem norm_analyticODEMultilinearPath_le {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y)
    (v : Fin n → C(AnalyticODEInterval, X)) :
    ‖analyticODEMultilinearPath p v‖ ≤ ‖p‖ * ∏ i, ‖v i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  exact p.le_opNorm_mul_prod_of_le (fun i => (v i).norm_coe_le_norm t)

private def analyticODEMultilinearPathLinear {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y) :
    (Fin n → C(AnalyticODEInterval, X)) →ₘₗ[ℝ] C(AnalyticODEInterval, Y) where
  toFun := analyticODEMultilinearPath p
  map_update_add' v i x y := by
    ext t
    change p ((fun f : C(AnalyticODEInterval, X) => f t) ∘
        Function.update v i (x + y)) =
      p ((fun f : C(AnalyticODEInterval, X) => f t) ∘ Function.update v i x) +
        p ((fun f : C(AnalyticODEInterval, X) => f t) ∘ Function.update v i y)
    simp only [Function.comp_update, add_apply, p.map_update_add]
  map_update_smul' v i c x := by
    ext t
    change p ((fun f : C(AnalyticODEInterval, X) => f t) ∘
        Function.update v i (c • x)) =
      c • p ((fun f : C(AnalyticODEInterval, X) => f t) ∘ Function.update v i x)
    simp only [Function.comp_update, smul_apply, p.map_update_smul]

/-- 将连续多重线性映射逐点提升为路径空间上的连续多重线性映射。 -/
def analyticODEMultilinearLift {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => C(AnalyticODEInterval, X))
      C(AnalyticODEInterval, Y) :=
  (analyticODEMultilinearPathLinear p).mkContinuous ‖p‖
    (norm_analyticODEMultilinearPath_le p)

@[simp] theorem analyticODEMultilinearLift_apply {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y)
    (v : Fin n → C(AnalyticODEInterval, X)) (t : AnalyticODEInterval) :
    analyticODEMultilinearLift p v t = p (fun i => v i t) := rfl

theorem norm_analyticODEMultilinearLift_le {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y) :
    ‖analyticODEMultilinearLift p‖ ≤ ‖p‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg p)
    (norm_analyticODEMultilinearPath_le p)

/-- 逐项提升向量值幂级数，不降低收敛半径。 -/
def analyticODEPathSeries (p : FormalMultilinearSeries ℝ X Y) :
    FormalMultilinearSeries ℝ C(AnalyticODEInterval, X) C(AnalyticODEInterval, Y) :=
  fun n => analyticODEMultilinearLift (p n)

theorem radius_le_analyticODEPathSeries (p : FormalMultilinearSeries ℝ X Y) :
    p.radius ≤ (analyticODEPathSeries p).radius :=
  FormalMultilinearSeries.radius_le_of_le (fun n => norm_analyticODEMultilinearLift_le (p n))

variable [CompleteSpace Y]

theorem analyticODEPathSeries_sum_apply (p : FormalMultilinearSeries ℝ X Y)
    {z : C(AnalyticODEInterval, X)}
    (hz : z ∈ Metric.eball (0 : C(AnalyticODEInterval, X)) p.radius)
    (t : AnalyticODEInterval) :
    (analyticODEPathSeries p).sum z t = p.sum (z t) := by
  have hz' : z ∈ Metric.eball (0 : C(AnalyticODEInterval, X))
      (analyticODEPathSeries p).radius := by
    rw [mem_eball_zero_iff] at hz ⊢
    exact hz.trans_le (radius_le_analyticODEPathSeries p)
  have hs := (analyticODEPathSeries p).summable hz'
  simpa [FormalMultilinearSeries.sum, analyticODEPathSeries] using tsum_apply hs t

theorem analyticODEPathSeries_analyticAt (p : FormalMultilinearSeries ℝ X Y)
    (hp : 0 < p.radius) :
    AnalyticAt ℝ (analyticODEPathSeries p).sum 0 :=
  ((analyticODEPathSeries p).hasFPowerSeriesOnBall
    (hp.trans_le (radius_le_analyticODEPathSeries p))).analyticAt

theorem analyticODEPathSeries_eq_of_hasFPowerSeriesOnBall
    {f : X → Y} {p : FormalMultilinearSeries ℝ X Y} {a : X} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f p a r)
    {z : C(AnalyticODEInterval, X)}
    (hz : z ∈ Metric.eball (0 : C(AnalyticODEInterval, X)) r)
    (t : AnalyticODEInterval) :
    (analyticODEPathSeries p).sum z t = f (a + z t) := by
  have hz' : z ∈ Metric.eball (0 : C(AnalyticODEInterval, X)) p.radius := by
    rw [mem_eball_zero_iff] at hz ⊢
    exact hz.trans_le h.r_le
  rw [analyticODEPathSeries_sum_apply p hz' t]
  symm
  apply h.sum
  rw [mem_eball_zero_iff] at hz ⊢
  have hnorm : (‖z t‖₊ : ℝ≥0∞) ≤ (‖z‖₊ : ℝ≥0∞) := by
    exact_mod_cast z.norm_coe_le_norm t
  exact hnorm.trans_lt hz

/-- 局部解析映射可逐点提升为路径空间上的局部解析映射。 -/
theorem exists_analyticODEPathLift {f : X → Y} {a : X}
    (hf : AnalyticAt ℝ f a) :
    ∃ g : C(AnalyticODEInterval, X) → C(AnalyticODEInterval, Y),
      AnalyticAt ℝ g 0 ∧
      ∀ᶠ z in 𝓝 (0 : C(AnalyticODEInterval, X)), ∀ t, g z t = f (a + z t) := by
  rcases hf with ⟨p, r, hp⟩
  refine ⟨(analyticODEPathSeries p).sum,
    analyticODEPathSeries_analyticAt p (hp.r_pos.trans_le hp.r_le), ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : C(AnalyticODEInterval, X)) hp.r_pos] with z hz
  exact fun t => analyticODEPathSeries_eq_of_hasFPowerSeriesOnBall hp hz t

end MultilinearLift

section Picard

abbrev AnalyticODEPath (E : Type*) [TopologicalSpace E] := C(AnalyticODEInterval, E)

/-- 归一化时间路径。 -/
def analyticODETimePath : AnalyticODEPath ℝ :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- 归一化区间中的时间一。 -/
def analyticODEOne : AnalyticODEInterval := ⟨1, by norm_num⟩

/-- 将时间步长与状态路径组成向量场的增量路径。 -/
def analyticODEInput :
    (ℝ × AnalyticODEPath E) →L[ℝ] AnalyticODEPath (ℝ × E) :=
  ((ContinuousLinearMap.inl ℝ ℝ E).compLeftContinuous ℝ AnalyticODEInterval).comp
      ((ContinuousLinearMap.toSpanSingleton ℝ analyticODETimePath).comp
        (ContinuousLinearMap.fst ℝ ℝ (AnalyticODEPath E))) +
    ((ContinuousLinearMap.inr ℝ ℝ E).compLeftContinuous ℝ AnalyticODEInterval).comp
      (ContinuousLinearMap.snd ℝ ℝ (AnalyticODEPath E))

omit [CompleteSpace E] in
@[simp] theorem analyticODEInput_apply
    (h : ℝ) (y : AnalyticODEPath E) (t : AnalyticODEInterval) :
    analyticODEInput (h, y) t = (h * t, y t) := by
  simp [analyticODEInput, analyticODETimePath, smul_eq_mul]

/-- 归一化 Picard 方程的残差；参数为初值增量与时间步长。 -/
def analyticODEPicard
    (g : AnalyticODEPath (ℝ × E) → AnalyticODEPath E)
    (v : (E × ℝ) × AnalyticODEPath E) : AnalyticODEPath E :=
  v.2 - (ContinuousLinearMap.const ℝ AnalyticODEInterval) v.1.1 -
    v.1.2 • analyticODEPrimitive (g (analyticODEInput (v.1.2, v.2)))

theorem analyticODEPicard_analyticAt
    (g : AnalyticODEPath (ℝ × E) → AnalyticODEPath E)
    (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (analyticODEPicard g) 0 := by
  have hfst : AnalyticAt ℝ
      (fun v : (E × ℝ) × AnalyticODEPath E => v.1) 0 := analyticAt_fst
  have hsnd : AnalyticAt ℝ
      (fun v : (E × ℝ) × AnalyticODEPath E => v.2) 0 := analyticAt_snd
  have hx : AnalyticAt ℝ
      (fun v : (E × ℝ) × AnalyticODEPath E => v.1.1) 0 :=
    analyticAt_fst.fun_comp hfst
  have hh : AnalyticAt ℝ
      (fun v : (E × ℝ) × AnalyticODEPath E => v.1.2) 0 :=
    analyticAt_snd.fun_comp hfst
  have hinput : AnalyticAt ℝ
      (fun v : (E × ℝ) × AnalyticODEPath E => analyticODEInput (v.1.2, v.2)) 0 := by
    exact (analyticODEInput.analyticAt _).fun_comp (hh.prod hsnd)
  have hcomp : AnalyticAt ℝ
      (fun v : (E × ℝ) × AnalyticODEPath E =>
        g (analyticODEInput (v.1.2, v.2))) 0 :=
    hg.fun_comp_of_eq hinput (by
      change analyticODEInput (0 : ℝ × AnalyticODEPath E) = 0
      exact map_zero _)
  have hintegral : AnalyticAt ℝ
      (fun v : (E × ℝ) × AnalyticODEPath E =>
        analyticODEPrimitive (g (analyticODEInput (v.1.2, v.2)))) 0 :=
    (analyticODEPrimitive.analyticAt _).fun_comp hcomp
  have hconst : AnalyticAt ℝ
      (fun v : (E × ℝ) × AnalyticODEPath E =>
        (ContinuousLinearMap.const ℝ AnalyticODEInterval) v.1.1) 0 :=
    ((ContinuousLinearMap.const ℝ AnalyticODEInterval).analyticAt _).fun_comp hx
  change AnalyticAt ℝ (fun v : (E × ℝ) × AnalyticODEPath E =>
    v.2 - (ContinuousLinearMap.const ℝ AnalyticODEInterval) v.1.1 -
      v.1.2 • analyticODEPrimitive (g (analyticODEInput (v.1.2, v.2)))) 0
  exact (hsnd.fun_sub hconst).fun_sub (hh.fun_smul hintegral)

@[simp] theorem analyticODEPicard_zero_parameters
    (g : AnalyticODEPath (ℝ × E) → AnalyticODEPath E) (y : AnalyticODEPath E) :
    analyticODEPicard g (0, y) = y := by
  simp [analyticODEPicard]

@[simp] theorem analyticODEPicard_zero
    (g : AnalyticODEPath (ℝ × E) → AnalyticODEPath E) :
    analyticODEPicard g 0 = 0 := by
  change analyticODEPicard g ((0 : E × ℝ), (0 : AnalyticODEPath E)) = 0
  exact analyticODEPicard_zero_parameters g 0

/-- 归一化 Picard 方程在零步长处有唯一的局部解析路径解。 -/
theorem exists_analyticODEPicard
    (g : AnalyticODEPath (ℝ × E) → AnalyticODEPath E)
    (hg : AnalyticAt ℝ g 0) :
    ∃ u : E × ℝ → AnalyticODEPath E,
      AnalyticAt ℝ u 0 ∧ u 0 = 0 ∧
      (∀ᶠ p in 𝓝 (0 : E × ℝ), analyticODEPicard g (p, u p) = 0) ∧
      (∀ᶠ v in 𝓝 (0 : (E × ℝ) × AnalyticODEPath E),
        analyticODEPicard g v = 0 ↔ u v.1 = v.2) := by
  let cdf : ContDiffAt ℝ ω (analyticODEPicard g)
      (0 : (E × ℝ) × AnalyticODEPath E) :=
    (analyticODEPicard_analyticAt g hg).contDiffAt
  have hderiv :
      (fderiv ℝ (analyticODEPicard g) 0 ∘L
        ContinuousLinearMap.inr ℝ (E × ℝ) (AnalyticODEPath E)) =
          ContinuousLinearMap.id ℝ (AnalyticODEPath E) := by
    have hpoint : HasFDerivAt (analyticODEPicard g) (fderiv ℝ (analyticODEPicard g) 0)
        ((ContinuousLinearMap.inr ℝ (E × ℝ) (AnalyticODEPath E)) 0) := by
      simpa only [map_zero] using (cdf.hasStrictFDerivAt_fderiv (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt
        (fun y : AnalyticODEPath E => analyticODEPicard g (0, y))
        (fderiv ℝ (analyticODEPicard g) 0 ∘L
          ContinuousLinearMap.inr ℝ (E × ℝ) (AnalyticODEPath E)) 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.inr_apply] using
        hpoint.comp 0 (ContinuousLinearMap.inr ℝ (E × ℝ) (AnalyticODEPath E)).hasFDerivAt
    have hid : HasFDerivAt
        (fun y : AnalyticODEPath E => analyticODEPicard g (0, y))
        (ContinuousLinearMap.id ℝ (AnalyticODEPath E)) 0 := by
      have hfun : (fun y : AnalyticODEPath E => analyticODEPicard g (0, y)) = id := by
        funext y
        exact analyticODEPicard_zero_parameters g y
      rw [hfun]
      exact hasFDerivAt_id (0 : AnalyticODEPath E)
    exact hcomp.unique hid
  have hinv :
      (fderiv ℝ (analyticODEPicard g) 0 ∘L
        ContinuousLinearMap.inr ℝ (E × ℝ) (AnalyticODEPath E)).IsInvertible := by
    rw [hderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ (AnalyticODEPath E), rfl⟩
  refine ⟨cdf.implicitFunction (by simp) hinv, ?_, ?_, ?_, ?_⟩
  · exact (cdf.contDiffAt_implicitFunction (by simp) hinv).analyticAt
  · simpa using cdf.implicitFunction_apply_self (by simp) hinv
  · simpa only [analyticODEPicard_zero, Prod.fst_zero] using
      cdf.eventually_apply_implicitFunction (by simp) hinv
  · simpa only [analyticODEPicard_zero] using
      cdf.eventually_apply_eq_iff_implicitFunction (by simp) hinv

/-- 将归一化区间按模不超过一的系数缩放到自身。 -/
def analyticODETimeScale (c : ℝ) (hc : |c| ≤ 1) :
    C(AnalyticODEInterval, AnalyticODEInterval) where
  toFun t := ⟨c * t, by
    have ht : |(t : ℝ)| ≤ 2 := abs_le.mpr ⟨t.2.1, t.2.2⟩
    have hb : |c * (t : ℝ)| ≤ 2 := by
      calc
        |c * (t : ℝ)| = |c| * |(t : ℝ)| := abs_mul _ _
        _ ≤ 1 * 2 := mul_le_mul hc ht (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    exact abs_le.mp hb⟩
  continuous_toFun := by fun_prop

/-- 归一化路径的时间缩放。 -/
def analyticODEPathScale (c : ℝ) (hc : |c| ≤ 1) (y : AnalyticODEPath E) :
    AnalyticODEPath E :=
  y.comp (analyticODETimeScale c hc)

omit [CompleteSpace E] [NormedSpace ℝ E] in
@[simp] theorem analyticODEPathScale_apply (c : ℝ) (hc : |c| ≤ 1)
    (y : AnalyticODEPath E) (t : AnalyticODEInterval) :
    analyticODEPathScale c hc y t = y (analyticODETimeScale c hc t) := rfl

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem norm_analyticODEPathScale_le (c : ℝ) (hc : |c| ≤ 1)
    (y : AnalyticODEPath E) :
    ‖analyticODEPathScale c hc y‖ ≤ ‖y‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg y)).2
  intro t
  exact y.norm_coe_le_norm _

omit [CompleteSpace E] in
theorem analyticODEInput_scale (c : ℝ) (hc : |c| ≤ 1)
    (h : ℝ) (y : AnalyticODEPath E) :
    analyticODEInput (h * c, analyticODEPathScale c hc y) =
      analyticODEPathScale c hc (analyticODEInput (h, y)) := by
  ext t : 1
  simp [analyticODETimeScale, mul_assoc]

/-- 时间缩放与变上限积分的精确换元公式。 -/
theorem analyticODEPrimitive_scale (c : ℝ) (hc : |c| ≤ 1)
    (y : AnalyticODEPath E) :
    analyticODEPathScale c hc (analyticODEPrimitive y) =
      c • analyticODEPrimitive (analyticODEPathScale c hc y) := by
  ext t
  change (∫ u in (0 : ℝ)..(c * (t : ℝ)), analyticODEPathExtend y u) =
    c • ∫ u in (0 : ℝ)..(t : ℝ),
      analyticODEPathExtend (analyticODEPathScale c hc y) u
  have hint :
      (∫ u in (0 : ℝ)..(t : ℝ), analyticODEPathExtend (analyticODEPathScale c hc y) u) =
        ∫ u in (0 : ℝ)..(t : ℝ), analyticODEPathExtend y (c * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hui : u ∈ AnalyticODEInterval :=
      uIcc_subset_Icc (by norm_num) t.2 hu
    have hci : c * u ∈ AnalyticODEInterval :=
      (analyticODETimeScale c hc ⟨u, hui⟩).2
    simp [analyticODEPathExtend, analyticODEPathScale, analyticODETimeScale,
      Set.projIcc_of_mem, hui, hci]
  rw [hint]
  simpa only [mul_zero] using
    (intervalIntegral.smul_integral_comp_mul_left (analyticODEPathExtend y)
      (a := (0 : ℝ)) (b := (t : ℝ)) c).symm

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem analyticODEPathScale_one (c : ℝ) (hc : |c| ≤ 1)
    (y : AnalyticODEPath E) :
    analyticODEPathScale c hc y analyticODEOne = analyticODEPathExtend y c := by
  have hci : c ∈ AnalyticODEInterval := by
    have hc' : |c| ≤ 2 := hc.trans (by norm_num)
    exact abs_le.mp hc'
  simp [analyticODEPathScale, analyticODETimeScale, analyticODEOne,
    analyticODEPathExtend, Set.projIcc_of_mem _ hci]

/-- Picard 积分恒等式在归一化区间内部给出双侧导数。 -/
theorem analyticODEPathExtend_hasDerivAt (x : E) (h : ℝ)
    (y w : AnalyticODEPath E)
    (hy : y = (ContinuousLinearMap.const ℝ AnalyticODEInterval) x +
      h • analyticODEPrimitive w)
    {s : ℝ} (hs : s ∈ Ioo (-(2 : ℝ)) 2) :
    HasDerivAt (analyticODEPathExtend y) (h • analyticODEPathExtend w s) s := by
  have hd : HasDerivAt
      (fun r : ℝ => x + h • ∫ v in (0 : ℝ)..r, analyticODEPathExtend w v)
      (h • analyticODEPathExtend w s) s :=
    ((continuous_analyticODEPathExtend w).integral_hasStrictDerivAt 0 s).hasDerivAt.const_smul h
      |>.const_add x
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
  have heq := congrArg (fun p : AnalyticODEPath E => p ⟨r, hr⟩) hy
  simpa [analyticODEPathExtend, Set.projIcc_of_mem _ hr] using heq

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem analyticODEPathLift_scale
    (F : ℝ × E → E) (a : ℝ × E)
    (g : AnalyticODEPath (ℝ × E) → AnalyticODEPath E)
    (c : ℝ) (hc : |c| ≤ 1) (z : AnalyticODEPath (ℝ × E))
    (hz : ∀ t, g z t = F (a + z t))
    (hcz : ∀ t, g (analyticODEPathScale c hc z) t =
      F (a + analyticODEPathScale c hc z t)) :
    g (analyticODEPathScale c hc z) = analyticODEPathScale c hc (g z) := by
  ext t : 1
  calc
    g (analyticODEPathScale c hc z) t =
        F (a + analyticODEPathScale c hc z t) := hcz t
    _ = F (a + z (analyticODETimeScale c hc t)) := rfl
    _ = g z (analyticODETimeScale c hc t) := (hz _).symm
    _ = analyticODEPathScale c hc (g z) t := rfl

theorem analyticODEPicard_scale
    (g : AnalyticODEPath (ℝ × E) → AnalyticODEPath E)
    (c : ℝ) (hc : |c| ≤ 1) (x : E) (h : ℝ) (y : AnalyticODEPath E)
    (hg : g (analyticODEPathScale c hc (analyticODEInput (h, y))) =
      analyticODEPathScale c hc (g (analyticODEInput (h, y))))
    (hy : analyticODEPicard g ((x, h), y) = 0) :
    analyticODEPicard g ((x, h * c), analyticODEPathScale c hc y) = 0 := by
  have hres :
      analyticODEPathScale c hc (analyticODEPicard g ((x, h), y)) =
        analyticODEPicard g ((x, h * c), analyticODEPathScale c hc y) := by
    ext t : 1
    have hprim := congrArg (fun p : AnalyticODEPath E => p t)
      (analyticODEPrimitive_scale c hc (g (analyticODEInput (h, y))))
    simp only [analyticODEPathScale_apply, smul_apply] at hprim
    simp only [analyticODEPathScale_apply, analyticODEPicard, sub_apply,
      ContinuousLinearMap.const_apply_apply, smul_apply, analyticODEInput_scale, hg]
    rw [hprim, smul_smul]
  rw [← hres, hy]
  ext t
  simp

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem norm_analyticODE_scaled_pair_le
    (p : E × ℝ) (y : AnalyticODEPath E) (c : ℝ) (hc : |c| ≤ 1) :
    ‖((p.1, p.2 * c), analyticODEPathScale c hc y)‖ ≤ ‖(p, y)‖ := by
  have hc' : ‖c‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hc
  have hmul : ‖p.2 * c‖ ≤ ‖p.2‖ := by
    calc
      ‖p.2 * c‖ = ‖p.2‖ * ‖c‖ := norm_mul _ _
      _ ≤ ‖p.2‖ * 1 := mul_le_mul_of_nonneg_left hc' (norm_nonneg _)
      _ = ‖p.2‖ := mul_one _
  simp only [Prod.norm_def]
  exact max_le_max (max_le_max le_rfl hmul) (norm_analyticODEPathScale_le c hc y)

/-- 局部 Picard 解在所有模不超过一的时间缩放下相容。 -/
theorem analyticODEPicard_local_scaling
    (F : ℝ × E → E) (a : ℝ × E)
    (g : AnalyticODEPath (ℝ × E) → AnalyticODEPath E)
    (u : E × ℝ → AnalyticODEPath E)
    (hg : ∀ᶠ z in 𝓝 (0 : AnalyticODEPath (ℝ × E)), ∀ t, g z t = F (a + z t))
    (hu : ContinuousAt u 0) (hu0 : u 0 = 0)
    (hsol : ∀ᶠ p in 𝓝 (0 : E × ℝ), analyticODEPicard g (p, u p) = 0)
    (huniq : ∀ᶠ v in 𝓝 (0 : (E × ℝ) × AnalyticODEPath E),
      analyticODEPicard g v = 0 ↔ u v.1 = v.2) :
    ∀ᶠ p in 𝓝 (0 : E × ℝ), ∀ (c : ℝ) (hc : |c| ≤ 1),
      u (p.1, p.2 * c) = analyticODEPathScale c hc (u p) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp huniq
  obtain ⟨η, hη, hgball⟩ := Metric.eventually_nhds_iff.mp hg
  have hpair : ∀ᶠ p in 𝓝 (0 : E × ℝ), ‖(p, u p)‖ < ε := by
    have hzero : ((0 : E × ℝ), u 0) = (0 : (E × ℝ) × AnalyticODEPath E) := by
      simp [hu0]
    have htarget : Metric.ball (0 : (E × ℝ) × AnalyticODEPath E) ε ∈
        𝓝 ((0 : E × ℝ), u 0) := by
      rw [hzero]
      exact Metric.ball_mem_nhds 0 hε
    have ht : ∀ᶠ p in 𝓝 (0 : E × ℝ),
        (p, u p) ∈ Metric.ball (0 : (E × ℝ) × AnalyticODEPath E) ε :=
      (continuousAt_id.prodMk hu).tendsto htarget
    filter_upwards [ht] with p hp
    simpa only [Metric.mem_ball, dist_zero_right] using hp
  have hinput : ∀ᶠ p in 𝓝 (0 : E × ℝ),
      ‖analyticODEInput (p.2, u p)‖ < η := by
    have hcont : ContinuousAt
        (fun p : E × ℝ => analyticODEInput (p.2, u p)) 0 :=
      analyticODEInput.continuous.continuousAt.comp (continuousAt_snd.prodMk hu)
    have hzero : analyticODEInput ((0 : ℝ), u 0) = 0 := by
      rw [hu0]
      change analyticODEInput (0 : ℝ × AnalyticODEPath E) = 0
      exact map_zero _
    have htarget : Metric.ball (0 : AnalyticODEPath (ℝ × E)) η ∈
        𝓝 (analyticODEInput ((0 : ℝ), u 0)) := by
      rw [hzero]
      exact Metric.ball_mem_nhds 0 hη
    have ht : ∀ᶠ p in 𝓝 (0 : E × ℝ),
        analyticODEInput (p.2, u p) ∈ Metric.ball (0 : AnalyticODEPath (ℝ × E)) η :=
      hcont.tendsto (by simpa only [Prod.snd_zero] using htarget)
    filter_upwards [ht] with p hp
    simpa only [Metric.mem_ball, dist_zero_right] using hp
  filter_upwards [hsol, hpair, hinput] with p hsolp hpairp hinputp c hc
  let z := analyticODEInput (p.2, u p)
  have hz : z ∈ Metric.ball (0 : AnalyticODEPath (ℝ × E)) η := by
    simpa only [Metric.mem_ball, dist_zero_right] using hinputp
  have hcz : analyticODEPathScale c hc z ∈
      Metric.ball (0 : AnalyticODEPath (ℝ × E)) η := by
    simp only [Metric.mem_ball, dist_zero_right]
    exact (norm_analyticODEPathScale_le c hc z).trans_lt hinputp
  have hcomm := analyticODEPathLift_scale F a g c hc z (hgball hz) (hgball hcz)
  have hscaled : ((p.1, p.2 * c), analyticODEPathScale c hc (u p)) ∈
      Metric.ball (0 : (E × ℝ) × AnalyticODEPath E) ε := by
    simp only [Metric.mem_ball, dist_zero_right]
    exact (norm_analyticODE_scaled_pair_le p (u p) c hc).trans_lt hpairp
  apply (hball hscaled).mp
  exact analyticODEPicard_scale g c hc p.1 p.2 (u p) hcomm hsolp

/-- 从归一化 Picard 解得到以真实时间增量为变量的双侧 ODE。 -/
theorem analyticODEPicard_hasDerivAt
    (F : ℝ × E → E) (t₀ : ℝ) (x₀ : E)
    (g : AnalyticODEPath (ℝ × E) → AnalyticODEPath E)
    (u : E × ℝ → AnalyticODEPath E)
    (hg : ∀ᶠ z in 𝓝 (0 : AnalyticODEPath (ℝ × E)),
      ∀ t, g z t = F ((t₀, x₀) + z t))
    (hu : ContinuousAt u 0) (hu0 : u 0 = 0)
    (hsol : ∀ᶠ p in 𝓝 (0 : E × ℝ), analyticODEPicard g (p, u p) = 0)
    (huniq : ∀ᶠ v in 𝓝 (0 : (E × ℝ) × AnalyticODEPath E),
      analyticODEPicard g v = 0 ↔ u v.1 = v.2) :
    ∀ᶠ p in 𝓝 (0 : E × ℝ),
      HasDerivAt (fun h => x₀ + u (p.1, h) analyticODEOne)
        (F (t₀ + p.2, x₀ + u p analyticODEOne)) p.2 := by
  have hscale := analyticODEPicard_local_scaling F (t₀, x₀) g u hg hu hu0 hsol huniq
  have hcont : ContinuousAt
      (fun p : E × ℝ => analyticODEInput (p.2, u p)) 0 :=
    analyticODEInput.continuous.continuousAt.comp (continuousAt_snd.prodMk hu)
  have hzero : analyticODEInput ((0 : ℝ), u 0) = 0 := by
    rw [hu0]
    change analyticODEInput (0 : ℝ × AnalyticODEPath E) = 0
    exact map_zero _
  have hagree : ∀ᶠ p in 𝓝 (0 : E × ℝ), ∀ t,
      g (analyticODEInput (p.2, u p)) t =
        F ((t₀, x₀) + analyticODEInput (p.2, u p) t) := by
    have htendsto : Tendsto (fun p : E × ℝ => analyticODEInput (p.2, u p))
        (𝓝 0) (𝓝 0) := by
      simpa only [Prod.snd_zero, hzero] using hcont.tendsto
    exact htendsto.eventually hg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hscale.and (hsol.and hagree))
  let H : ℝ := δ / 2
  have hH : 0 < H := by dsimp [H]; linarith
  have hHδ : H < δ := by dsimp [H]; linarith
  filter_upwards [Metric.ball_mem_nhds (0 : E × ℝ) hH] with p hp
  have hp' : ‖p‖ < H := by simpa only [Metric.mem_ball, dist_zero_right] using hp
  have hx : ‖p.1‖ < H := (norm_fst_le p).trans_lt hp'
  have hh : |p.2| < H := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le p).trans_lt hp'
  have hparam : (p.1, H) ∈ Metric.ball (0 : E × ℝ) δ := by
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    exact ⟨hx.trans hHδ, by simpa [abs_of_pos hH] using hHδ⟩
  obtain ⟨hscaleH, hsolH, hagreeH⟩ := hball hparam
  let y : AnalyticODEPath E := u (p.1, H)
  let w : AnalyticODEPath E := g (analyticODEInput (H, y))
  have hy : y = (ContinuousLinearMap.const ℝ AnalyticODEInterval) p.1 +
      H • analyticODEPrimitive w := by
    have heq : y - (ContinuousLinearMap.const ℝ AnalyticODEInterval) p.1 -
        H • analyticODEPrimitive w = 0 := hsolH
    have heq' := sub_eq_iff_eq_add.mp (sub_eq_zero.mp heq)
    simpa only [add_comm] using heq'
  have hflow : ∀ q : ℝ, |q| < H →
      u (p.1, q) analyticODEOne = analyticODEPathExtend y (q / H) := by
    intro q hq
    have hc : |q / H| ≤ 1 := by
      have hq' : |q| / H < 1 := (div_lt_one hH).2 hq
      simpa only [abs_div, abs_of_pos hH] using hq'.le
    have heq := congrArg (fun z : AnalyticODEPath E => z analyticODEOne)
      (hscaleH (q / H) hc)
    have hmul : H * (q / H) = q := by field_simp
    simpa only [hmul, analyticODEPathScale_one] using heq
  have hs : p.2 / H ∈ Ioo (-(2 : ℝ)) 2 := by
    have hh' : |p.2| / H < 1 := (div_lt_one hH).2 hh
    have habs : |p.2 / H| < 1 := by simpa only [abs_div, abs_of_pos hH] using hh'
    have hbounds := abs_lt.mp habs
    constructor <;> linarith
  have hderiv := analyticODEPathExtend_hasDerivAt p.1 H y w hy hs
  have hchain : HasDerivAt (fun q : ℝ => x₀ + analyticODEPathExtend y (q / H))
      (analyticODEPathExtend w (p.2 / H)) p.2 := by
    have hd := (hderiv.scomp p.2 ((hasDerivAt_id p.2).div_const H)).const_add x₀
    simpa only [Function.comp_def, id_eq, one_div, smul_smul, inv_mul_cancel₀ hH.ne',
      one_smul] using hd
  have heq : (fun q : ℝ => x₀ + u (p.1, q) analyticODEOne) =ᶠ[𝓝 p.2]
      (fun q => x₀ + analyticODEPathExtend y (q / H)) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hh).1 (abs_lt.mp hh).2] with q hq
    rw [hflow q (abs_lt.mpr hq)]
  have hw : analyticODEPathExtend w (p.2 / H) =
      F (t₀ + p.2, x₀ + u p analyticODEOne) := by
    let s : AnalyticODEInterval := ⟨p.2 / H, Ioo_subset_Icc_self hs⟩
    have hval : u p analyticODEOne = y s := by
      calc
        u p analyticODEOne = analyticODEPathExtend y (p.2 / H) := by
          simpa only [Prod.mk.eta] using hflow p.2 hh
        _ = y s := analyticODEPathExtend_of_mem y s
    calc
      analyticODEPathExtend w (p.2 / H) = w s := analyticODEPathExtend_of_mem w s
      _ = F ((t₀, x₀) + analyticODEInput (H, y) s) := hagreeH s
      _ = F (t₀ + p.2, x₀ + u p analyticODEOne) := by
        rw [analyticODEInput_apply]
        apply congrArg F
        apply Prod.ext
        · simp only [Prod.fst_add]
          change t₀ + H * (p.2 / H) = t₀ + p.2
          congr 1
          field_simp
        · simp only [Prod.snd_add]
          rw [hval]
  rw [← hw]
  exact hchain.congr_of_eventuallyEq heq

/-- 以初值增量和时间增量表示的局部解析 ODE 流。 -/
theorem exists_analyticODENormalizedFlow
    (F : ℝ × E → E) (t₀ : ℝ) (x₀ : E)
    (hF : AnalyticAt ℝ F (t₀, x₀)) :
    ∃ ψ : E × ℝ → E,
      AnalyticAt ℝ ψ 0 ∧ ψ 0 = x₀ ∧
      (∀ᶠ x in 𝓝 (0 : E), ψ (x, 0) = x₀ + x) ∧
      (∀ᶠ p in 𝓝 (0 : E × ℝ),
        HasDerivAt (fun h => ψ (p.1, h)) (F (t₀ + p.2, ψ p)) p.2) := by
  obtain ⟨g, hg, hgeq⟩ := exists_analyticODEPathLift hF
  obtain ⟨u, hua, hu0, hsol, huniq⟩ := exists_analyticODEPicard g hg
  have hueval : AnalyticAt ℝ (fun p : E × ℝ => u p analyticODEOne) 0 :=
    ((ContinuousMap.evalCLM ℝ analyticODEOne).analyticAt (u 0)).fun_comp hua
  refine ⟨fun p => x₀ + u p analyticODEOne, ?_, ?_, ?_, ?_⟩
  · exact analyticAt_const.fun_add hueval
  · simp [hu0]
  · have htendsto : Tendsto (ContinuousLinearMap.inl ℝ E ℝ) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using
        ((ContinuousLinearMap.inl ℝ E ℝ).continuous.tendsto (0 : E))
    have hsol0 : ∀ᶠ x in 𝓝 (0 : E),
        analyticODEPicard g ((x, 0), u (x, 0)) = 0 := by
      simpa only [ContinuousLinearMap.inl_apply] using htendsto.eventually hsol
    filter_upwards [hsol0] with x hx
    have heq : u (x, 0) = (ContinuousLinearMap.const ℝ AnalyticODEInterval) x := by
      simpa [analyticODEPicard, sub_eq_zero] using hx
    rw [heq]
    simp
  · exact analyticODEPicard_hasDerivAt F t₀ x₀ g u hgeq hua.continuousAt hu0 hsol huniq

/-- 实 Banach 空间上的非自治解析向量场存在对初值和时间联合解析的局部流。 -/
theorem exists_analyticODEFlow
    (F : ℝ × E → E) (t₀ : ℝ) (x₀ : E)
    (hF : AnalyticAt ℝ F (t₀, x₀)) :
    ∃ φ : E × ℝ → E,
      AnalyticAt ℝ φ (x₀, t₀) ∧ φ (x₀, t₀) = x₀ ∧
      (∀ᶠ x in 𝓝 x₀, φ (x, t₀) = x) ∧
      (∀ᶠ p in 𝓝 (x₀, t₀),
        HasDerivAt (fun t => φ (p.1, t)) (F (p.2, φ p)) p.2) := by
  obtain ⟨ψ, hψa, hψ0, hψinit, hψode⟩ :=
    exists_analyticODENormalizedFlow F t₀ x₀ hF
  let shift : E × ℝ → E × ℝ := fun p => (p.1 - x₀, p.2 - t₀)
  have hshift : AnalyticAt ℝ shift (x₀, t₀) := by
    exact (analyticAt_fst.fun_sub analyticAt_const).prod
      (analyticAt_snd.fun_sub analyticAt_const)
  have hshift0 : shift (x₀, t₀) = 0 := by simp [shift]
  have htendsto : Tendsto shift (𝓝 (x₀, t₀)) (𝓝 0) := by
    simpa only [hshift0] using hshift.continuousAt.tendsto
  refine ⟨fun p => ψ (shift p), ?_, ?_, ?_, ?_⟩
  · exact hψa.fun_comp_of_eq hshift hshift0
  · simpa only [hshift0] using hψ0
  · have hcont : Tendsto (fun x : E => x - x₀) (𝓝 x₀) (𝓝 0) := by
      have h : ContinuousAt (fun x : E => x - x₀) x₀ :=
        continuousAt_id.sub continuousAt_const
      simpa only [sub_self] using h.tendsto
    have hinit := hcont.eventually hψinit
    filter_upwards [hinit] with x hx
    simpa [shift, add_comm] using hx
  · have hode := htendsto.eventually hψode
    filter_upwards [hode] with p hp
    have hd := hp.scomp p.2 ((hasDerivAt_id p.2).sub_const t₀)
    simpa [shift, Function.comp_def, add_comm] using hd

/-- 解析向量场的两条局部 ODE 解若初值相同，则在初始时刻附近相同。 -/
theorem analyticODE_solution_unique
    (F : ℝ × E → E) (t₀ : ℝ) (x₀ : E)
    (hF : AnalyticAt ℝ F (t₀, x₀))
    (α β : ℝ → E) (hα0 : α t₀ = x₀) (hβ0 : β t₀ = x₀)
    (hα : ∀ᶠ t in 𝓝 t₀, HasDerivAt α (F (t, α t)) t)
    (hβ : ∀ᶠ t in 𝓝 t₀, HasDerivAt β (F (t, β t)) t) :
    α =ᶠ[𝓝 t₀] β := by
  have hF1 : ContDiffAt ℝ 1 F (t₀, x₀) := hF.contDiffAt
  obtain ⟨K, U, hU, hLip⟩ := hF1.exists_lipschitzOnWith
  let s : ℝ → Set E := fun t => {x | (t, x) ∈ U}
  have hv : ∀ t : ℝ, LipschitzOnWith K (fun x => F (t, x)) (s t) := by
    intro t
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [Prod.dist_eq] using hLip.dist_le_mul (t, x) hx (t, y) hy
  have hαcont : ContinuousAt α t₀ := hα.self_of_nhds.continuousAt
  have hβcont : ContinuousAt β t₀ := hβ.self_of_nhds.continuousAt
  have hαtendsto : Tendsto (fun t => (t, α t)) (𝓝 t₀) (𝓝 (t₀, x₀)) := by
    simpa only [id_eq, hα0] using (continuousAt_id.prodMk hαcont).tendsto
  have hβtendsto : Tendsto (fun t => (t, β t)) (𝓝 t₀) (𝓝 (t₀, x₀)) := by
    simpa only [id_eq, hβ0] using (continuousAt_id.prodMk hβcont).tendsto
  have hαs : ∀ᶠ t in 𝓝 t₀, α t ∈ s t := hαtendsto.eventually hU
  have hβs : ∀ᶠ t in 𝓝 t₀, β t ∈ s t := hβtendsto.eventually hU
  exact ODE_solution_unique_of_eventually
    (Filter.Eventually.of_forall hv) (hα.and hαs) (hβ.and hβs) (hα0.trans hβ0.symm)

/-- 联合解析局部流及其对附近任意初值的局部唯一性。 -/
theorem exists_analyticODEFlow_unique
    (F : ℝ × E → E) (t₀ : ℝ) (x₀ : E)
    (hF : AnalyticAt ℝ F (t₀, x₀)) :
    ∃ φ : E × ℝ → E,
      AnalyticAt ℝ φ (x₀, t₀) ∧ φ (x₀, t₀) = x₀ ∧
      (∀ᶠ x in 𝓝 x₀, φ (x, t₀) = x) ∧
      (∀ᶠ p in 𝓝 (x₀, t₀),
        HasDerivAt (fun t => φ (p.1, t)) (F (p.2, φ p)) p.2) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ γ : ℝ → E, γ t₀ = x →
        (∀ᶠ t in 𝓝 t₀, HasDerivAt γ (F (t, γ t)) t) →
        γ =ᶠ[𝓝 t₀] (fun t => φ (x, t))) := by
  obtain ⟨φ, hφa, hφ0, hφinit, hφode⟩ := exists_analyticODEFlow F t₀ x₀ hF
  refine ⟨φ, hφa, hφ0, hφinit, hφode, ?_⟩
  have hFnear : ∀ᶠ x in 𝓝 x₀, AnalyticAt ℝ F (t₀, x) := by
    have htendsto : Tendsto (fun x : E => (t₀, x)) (𝓝 x₀) (𝓝 (t₀, x₀)) := by
      simpa only [id_eq] using (continuousAt_const.prodMk continuousAt_id).tendsto
    exact htendsto.eventually hF.eventually_analyticAt
  have hodeprod : ∀ᶠ p in 𝓝 x₀ ×ˢ 𝓝 t₀,
      HasDerivAt (fun t => φ (p.1, t)) (F (p.2, φ p)) p.2 := by
    simpa only [← nhds_prod_eq] using hφode
  have hodecurried := hodeprod.curry
  filter_upwards [hFnear, hφinit, hodecurried] with x hx hinit hode
  intro γ hγ0 hγode
  exact analyticODE_solution_unique F t₀ x hx γ (fun t => φ (x, t))
    hγ0 hinit hγode hode

end Picard

end TransonicReaction
