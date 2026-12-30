import TransonicVerification.Analysis.AnalyticODE

/-!
# 解析 ODE 流的起始时间与区间唯一性

通过增加时钟状态，将局部解析流推广到变化的起始时间。局部解析向量场
沿一条轨道逐点解析时，即使没有事先给出整个区间上的统一 Lipschitz
常数，相同初值的两条经典解仍在该区间上一致。
-/

noncomputable section

namespace TransonicReaction

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- 局部流同时解析依赖起始时间、起始状态和终止时间。 -/
theorem exists_analyticODEFlow_startTime
    (F : ℝ × E → E) (t₀ : ℝ) (x₀ : E)
    (hF : AnalyticAt ℝ F (t₀, x₀)) :
    ∃ φ : (ℝ × E) × ℝ → E,
      AnalyticAt ℝ φ ((t₀, x₀), t₀) ∧ φ ((t₀, x₀), t₀) = x₀ ∧
      (∀ᶠ z in 𝓝 (t₀, x₀), φ (z, z.1) = z.2) ∧
      (∀ᶠ q in 𝓝 ((t₀, x₀), t₀),
        HasDerivAt (fun t => φ (q.1, t)) (F (q.2, φ q)) q.2) := by
  let G : ℝ × (ℝ × E) → ℝ × E := fun p => (1, F p.2)
  have hG : AnalyticAt ℝ G (0, (t₀, x₀)) := by
    have hsnd : AnalyticAt ℝ (fun p : ℝ × (ℝ × E) => p.2) (0, (t₀, x₀)) :=
      analyticAt_snd
    have hcomp : AnalyticAt ℝ (fun p : ℝ × (ℝ × E) => F p.2) (0, (t₀, x₀)) :=
      AnalyticAt.comp (f := fun p : ℝ × (ℝ × E) => p.2) hF hsnd
    exact analyticAt_const.prod hcomp
  obtain ⟨Φ, hΦa, hΦ0, hΦinit, hΦode⟩ :=
    exists_analyticODEFlow G 0 (t₀, x₀) hG
  have hodeprod : ∀ᶠ q in 𝓝 (t₀, x₀) ×ˢ 𝓝 (0 : ℝ),
      HasDerivAt (fun u => Φ (q.1, u)) (G (q.2, Φ q)) q.2 := by
    simpa only [← nhds_prod_eq] using hΦode
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.mp hodeprod
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp hT
  let I : Set ℝ := Ioo (-ε) ε
  have hI : I ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hIT : I ⊆ T := by
    intro u hu
    apply hεT
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hu
  let W : Set (ℝ × E) := S ∩ {z | Φ (z, 0) = z}
  have hW : W ∈ 𝓝 (t₀, x₀) := inter_mem hS hΦinit
  have hclock : ∀ z ∈ W, ∀ u ∈ I, (Φ (z, u)).1 = z.1 + u := by
    intro z hz u hu
    have hder : ∀ v ∈ I, HasDerivAt (fun w => (Φ (z, w)).1) 1 v := by
      intro v hv
      have h := hST (show (z, v) ∈ S ×ˢ T from ⟨hz.1, hIT hv⟩)
      simpa [G] using h.hasFDerivAt.fst.hasDerivAt
    have hd : DifferentiableOn ℝ (fun v => (Φ (z, v)).1) I := by
      intro v hv
      exact (hder v hv).differentiableAt.differentiableWithinAt
    have hlin : DifferentiableOn ℝ (fun v : ℝ => z.1 + v) I := by fun_prop
    have hdeq : I.EqOn (deriv (fun v => (Φ (z, v)).1))
        (deriv (fun v : ℝ => z.1 + v)) := by
      intro v hv
      have hlin' : HasDerivAt (fun v : ℝ => z.1 + v) 1 v := by
        simpa only [id_eq] using (hasDerivAt_id v).const_add z.1
      exact (hder v hv).deriv.trans hlin'.deriv.symm
    have hzero : (0 : ℝ) ∈ I := ⟨by linarith, hε⟩
    have hstart : (Φ (z, 0)).1 = z.1 + 0 := by
      simpa using congrArg Prod.fst hz.2
    exact (isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-ε) ε).isPreconnected
      hd hlin hdeq hzero hstart) hu
  have hclockev : ∀ᶠ q in 𝓝 ((t₀, x₀), 0),
      (Φ q).1 = q.1.1 + q.2 := by
    have hprod : W ×ˢ I ∈ 𝓝 (t₀, x₀) ×ˢ 𝓝 (0 : ℝ) :=
      Filter.prod_mem_prod hW hI
    have hprod' : W ×ˢ I ∈ 𝓝 ((t₀, x₀), 0) := by
      simpa only [nhds_prod_eq] using hprod
    filter_upwards [hprod'] with q hq
    exact hclock q.1 hq.1 q.2 hq.2
  let ψ : (ℝ × E) × ℝ → E := fun q => (Φ q).2
  have hψa : AnalyticAt ℝ ψ ((t₀, x₀), 0) :=
    analyticAt_snd.fun_comp hΦa
  have hψinit : ∀ᶠ z in 𝓝 (t₀, x₀), ψ (z, 0) = z.2 := by
    filter_upwards [hΦinit] with z hz
    exact congrArg Prod.snd hz
  have hψode : ∀ᶠ q in 𝓝 ((t₀, x₀), 0),
      HasDerivAt (fun u => ψ (q.1, u)) (F (q.1.1 + q.2, ψ q)) q.2 := by
    filter_upwards [hΦode, hclockev] with q hq hc
    have hd : HasDerivAt (fun u => ψ (q.1, u)) (F (Φ q)) q.2 := by
      simpa [G, ψ] using hq.hasFDerivAt.snd.hasDerivAt
    have hstate : Φ q = (q.1.1 + q.2, ψ q) := Prod.ext hc rfl
    rw [hstate] at hd
    exact hd
  let shift : (ℝ × E) × ℝ → (ℝ × E) × ℝ :=
    fun q => (q.1, q.2 - q.1.1)
  have hshift : AnalyticAt ℝ shift ((t₀, x₀), t₀) :=
    analyticAt_fst.prod (analyticAt_snd.fun_sub (analyticAt_fst.fun_comp analyticAt_fst))
  have hshift0 : shift ((t₀, x₀), t₀) = ((t₀, x₀), 0) := by simp [shift]
  have htendsto : Tendsto shift (𝓝 ((t₀, x₀), t₀)) (𝓝 ((t₀, x₀), 0)) := by
    simpa only [hshift0] using hshift.continuousAt.tendsto
  refine ⟨fun q => ψ (shift q), ?_, ?_, ?_, ?_⟩
  · exact hψa.fun_comp_of_eq hshift hshift0
  · simpa only [hshift0, ψ] using congrArg Prod.snd hΦ0
  · filter_upwards [hψinit] with z hz
    simpa [shift] using hz
  · filter_upwards [htendsto.eventually hψode] with q hq
    have hd := hq.scomp q.2 ((hasDerivAt_id q.2).sub_const q.1.1)
    simpa [shift, Function.comp_def] using hd

/-- 解析向量场在区间左端附近保证单侧局部唯一性。 -/
theorem analyticODE_solution_unique_near_right
    (F : ℝ × E → E) {a b : ℝ} (hab : a < b) (α β : ℝ → E)
    (hF : AnalyticAt ℝ F (a, α a))
    (hαc : ContinuousOn α (Icc a b)) (hβc : ContinuousOn β (Icc a b))
    (hαd : ∀ t ∈ Ico a b, HasDerivWithinAt α (F (t, α t)) (Ici t) t)
    (hβd : ∀ t ∈ Ico a b, HasDerivWithinAt β (F (t, β t)) (Ici t) t)
    (heq : α a = β a) :
    ∃ c ∈ Ioc a b, EqOn α β (Icc a c) := by
  have hF1 : ContDiffAt ℝ 1 F (a, α a) := hF.contDiffAt
  obtain ⟨K, U, hU, hLip⟩ := hF1.exists_lipschitzOnWith
  let S : ℝ → Set E := fun t => {x | (t, x) ∈ U}
  have hv : ∀ t : ℝ, LipschitzOnWith K (fun x => F (t, x)) (S t) := by
    intro t
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [Prod.dist_eq] using hLip.dist_le_mul (t, x) hx (t, y) hy
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hαt : Tendsto (fun t => (t, α t)) (𝓝[Icc a b] a) (𝓝 (a, α a)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hαc a ha).tendsto
  have hβt : Tendsto (fun t => (t, β t)) (𝓝[Icc a b] a) (𝓝 (a, α a)) := by
    simpa [heq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hβc a ha).tendsto
  have hnear : {t : ℝ | (t, α t) ∈ U ∧ (t, β t) ∈ U} ∈ 𝓝[Icc a b] a :=
    (hαt.eventually hU).and (hβt.eventually hU)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let δ : ℝ := min (ε / 2) ((b - a) / 2)
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min (by linarith) (by linarith)
  have hδε : δ < ε := by
    have h := min_le_left (ε / 2) ((b - a) / 2)
    dsimp [δ]
    linarith
  have hδb : a + δ ≤ b := by
    have h := min_le_right (ε / 2) ((b - a) / 2)
    dsimp [δ]
    linarith
  have hpaths : ∀ t ∈ Icc a (a + δ), (t, α t) ∈ U ∧ (t, β t) ∈ U := by
    intro t ht
    apply hεsub
    constructor
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    · exact ⟨ht.1, ht.2.trans hδb⟩
  refine ⟨a + δ, ⟨by linarith, hδb⟩, ?_⟩
  apply ODE_solution_unique_of_mem_Icc_right
    (v := fun t x => F (t, x)) (s := S) (K := K)
  · intro t _
    exact hv t
  · exact hαc.mono (Icc_subset_Icc_right hδb)
  · intro t ht
    exact hαd t ⟨ht.1, ht.2.trans_le hδb⟩
  · intro t ht
    exact (hpaths t ⟨ht.1, ht.2.le⟩).1
  · exact hβc.mono (Icc_subset_Icc_right hδb)
  · intro t ht
    exact hβd t ⟨ht.1, ht.2.trans_le hδb⟩
  · intro t ht
    exact (hpaths t ⟨ht.1, ht.2.le⟩).2
  · exact heq

/-- 向量场沿参考轨道解析即可将相同初值的局部唯一性延拓到整个闭区间。 -/
theorem analyticODE_solution_unique_on_Icc
    (F : ℝ × E → E) {a b : ℝ} (α β : ℝ → E)
    (hF : ∀ t ∈ Ico a b, AnalyticAt ℝ F (t, α t))
    (hαc : ContinuousOn α (Icc a b)) (hβc : ContinuousOn β (Icc a b))
    (hαd : ∀ t ∈ Ico a b, HasDerivWithinAt α (F (t, α t)) (Ici t) t)
    (hβd : ∀ t ∈ Ico a b, HasDerivWithinAt β (F (t, β t)) (Ici t) t)
    (heq : α a = β a) :
    EqOn α β (Icc a b) := by
  let S : Set ℝ := {t | α t = β t}
  have hclosed : IsClosed (S ∩ Icc a b) := by
    have hclosed' : IsClosed (Icc a b ∩ S) := by
      change IsClosed {t ∈ Icc a b | α t = β t}
      exact isClosed_Icc.isClosed_eq hαc hβc
    simpa only [inter_comm] using hclosed'
  have hstep : ∀ t ∈ S ∩ Ico a b, S ∈ 𝓝[>] t := by
    intro t ht
    have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.2.1
    have hαd' : ∀ u ∈ Ico t b, HasDerivWithinAt α (F (u, α u)) (Ici u) u := by
      intro u hu
      exact hαd u ⟨ht.2.1.trans hu.1, hu.2⟩
    have hβd' : ∀ u ∈ Ico t b, HasDerivWithinAt β (F (u, β u)) (Ici u) u := by
      intro u hu
      exact hβd u ⟨ht.2.1.trans hu.1, hu.2⟩
    obtain ⟨c, hc, hmatch⟩ :=
      analyticODE_solution_unique_near_right F ht.2.2 α β (hF t ht.2)
        (hαc.mono hsub) (hβc.mono hsub) hαd' hβd' ht.1
    apply mem_of_superset (Ioo_mem_nhdsGT hc.1)
    intro u hu
    exact hmatch ⟨hu.1.le, hu.2.le⟩
  exact hclosed.Icc_subset_of_forall_mem_nhdsWithin heq hstep

/-- 沿连续解族的短时间段传递初值参数的局部解析性。 -/
theorem analyticODE_local_transport
    (F : ℝ × E → E) (S : Set ℝ) (s₀ : ℝ) {a b t₀ : ℝ}
    (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ Icc a b) (w : ℝ × ℝ → E)
    (hwcont : ContinuousOn w (S ×ˢ Icc a b))
    (hwode : ∀ s ∈ S, ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun u => w (s, u)) (F (t, w (s, t))) (Ici t) t)
    (hF : AnalyticAt ℝ F (t₀, w (s₀, t₀))) :
    ∃ V ∈ 𝓝 t₀, ∀ u ∈ V ∩ Icc a b, ∀ v ∈ V ∩ Icc a b, u ≤ v →
      (∃ h : ℝ → E, AnalyticAt ℝ h s₀ ∧
        h =ᶠ[𝓝[S] s₀] (fun s => w (s, u))) →
      ∃ h : ℝ → E, AnalyticAt ℝ h s₀ ∧
        h =ᶠ[𝓝[S] s₀] (fun s => w (s, v)) := by
  obtain ⟨φ, hφa, _, hφinit, hφode⟩ :=
    exists_analyticODEFlow_startTime F t₀ (w (s₀, t₀)) hF
  have hφprod : ∀ᶠ q in 𝓝 (t₀, w (s₀, t₀)) ×ˢ 𝓝 t₀,
      AnalyticAt ℝ φ q ∧
        HasDerivAt (fun t => φ (q.1, t)) (F (q.2, φ q)) q.2 := by
    simpa only [← nhds_prod_eq] using hφa.eventually_analyticAt.and hφode
  obtain ⟨W₀, hW₀, V₀, hV₀, hφrect⟩ :=
    (Filter.mem_prod_iff (f := 𝓝 (t₀, w (s₀, t₀))) (g := 𝓝 t₀)).mp hφprod
  let W : Set (ℝ × E) :=
    (W₀ ∩ {z | φ (z, z.1) = z.2}) ∩ {z | AnalyticAt ℝ F z}
  have hW : W ∈ 𝓝 (t₀, w (s₀, t₀)) :=
    inter_mem (inter_mem hW₀ hφinit) hF.eventually_analyticAt
  have hsnd : ContinuousWithinAt (fun q : ℝ × ℝ => q.2)
      (S ×ˢ Icc a b) (s₀, t₀) := continuous_snd.continuousWithinAt
  have hpair : Tendsto (fun q : ℝ × ℝ => (q.2, w q))
      (𝓝[S ×ˢ Icc a b] (s₀, t₀)) (𝓝 (t₀, w (s₀, t₀))) :=
    (hsnd.prodMk (hwcont (s₀, t₀) ⟨hs₀, ht₀⟩)).tendsto
  have hnear : ∀ᶠ q in 𝓝[S] s₀ ×ˢ 𝓝[Icc a b] t₀, (q.2, w q) ∈ W := by
    rw [← nhdsWithin_prod_eq]
    exact hpair.eventually hW
  obtain ⟨U, hU, V₁, hV₁, hUV⟩ :=
    (Filter.mem_prod_iff (f := 𝓝[S] s₀) (g := 𝓝[Icc a b] t₀)).mp hnear
  obtain ⟨V₂, hV₂, hV₂sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV₁
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV₀ hV₂)
  let V : Set ℝ := Ioo (t₀ - ε) (t₀ + ε)
  have hV : V ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hVsub : V ⊆ V₀ ∩ V₂ := by
    intro t ht
    apply hεsub
    rw [Real.ball_eq_Ioo]
    exact ht
  have hV₀mem : ∀ t ∈ V, t ∈ V₀ := fun t ht => (hVsub ht).1
  have hV₁mem : ∀ t ∈ V ∩ Icc a b, t ∈ V₁ := by
    intro t ht
    exact hV₂sub ⟨(hVsub ht.1).2, ht.2⟩
  have hs₀U : s₀ ∈ U :=
    (show ∀ᶠ s in 𝓝[S] s₀, s ∈ U from hU).self_of_nhdsWithin hs₀
  refine ⟨V, hV, ?_⟩
  intro u hu v hv huv hex
  obtain ⟨h, hh, heq⟩ := hex
  have heq₀ : h s₀ = w (s₀, u) := heq.self_of_nhdsWithin hs₀
  have huW : (u, h s₀) ∈ W := by
    rw [heq₀]
    exact hUV (show (s₀, u) ∈ U ×ˢ V₁ from ⟨hs₀U, hV₁mem u hu⟩)
  have hφa' : AnalyticAt ℝ φ ((u, h s₀), v) :=
    (hφrect (show ((u, h s₀), v) ∈ W₀ ×ˢ V₀ from
      ⟨huW.1.1, hV₀mem v hv.1⟩)).1
  let f : ℝ → E := fun s => φ ((u, h s), v)
  have harg : AnalyticAt ℝ (fun s : ℝ => ((u, h s), v)) s₀ :=
    (analyticAt_const.prod hh).prod analyticAt_const
  refine ⟨f, ?_, ?_⟩
  · exact AnalyticAt.comp (f := fun s : ℝ => ((u, h s), v)) hφa' harg
  · filter_upwards [hU, heq, self_mem_nhdsWithin] with s hsU hsEq hsS
    have huWs : (u, h s) ∈ W := by
      rw [hsEq]
      exact hUV (show (s, u) ∈ U ×ˢ V₁ from ⟨hsU, hV₁mem u hu⟩)
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.2.1 hv.2.2
    have htime : ∀ t ∈ Icc u v, t ∈ V := by
      intro t ht
      change t₀ - ε < t ∧ t < t₀ + ε
      have hu' : t₀ - ε < u ∧ u < t₀ + ε := hu.1
      have hv' : t₀ - ε < v ∧ v < t₀ + ε := hv.1
      constructor <;> linarith [ht.1, ht.2]
    have hactualW : ∀ t ∈ Icc u v, (t, w (s, t)) ∈ W := by
      intro t ht
      exact hUV (show (s, t) ∈ U ×ˢ V₁ from
        ⟨hsU, hV₁mem t ⟨htime t ht, hsub ht⟩⟩)
    have hφsol : ∀ t ∈ Icc u v,
        HasDerivAt (fun t => φ ((u, h s), t))
          (F (t, φ ((u, h s), t))) t := by
      intro t ht
      exact (hφrect (show ((u, h s), t) ∈ W₀ ×ˢ V₀ from
        ⟨huWs.1.1, hV₀mem t (htime t ht)⟩)).2
    have hargcont : ContinuousOn (fun t : ℝ => (s, t)) (Icc u v) := by fun_prop
    have hαc : ContinuousOn (fun t => w (s, t)) (Icc u v) := by
      exact hwcont.comp hargcont (fun t ht => ⟨hsS, hsub ht⟩)
    have hβc : ContinuousOn (fun t => φ ((u, h s), t)) (Icc u v) := by
      intro t ht
      exact (hφsol t ht).continuousAt.continuousWithinAt
    have hF' : ∀ t ∈ Ico u v, AnalyticAt ℝ F (t, w (s, t)) := by
      intro t ht
      exact (hactualW t ⟨ht.1, ht.2.le⟩).2
    have hαd : ∀ t ∈ Ico u v,
        HasDerivWithinAt (fun t => w (s, t)) (F (t, w (s, t))) (Ici t) t := by
      intro t ht
      exact hwode s hsS t ⟨hu.2.1.trans ht.1, ht.2.trans_le hv.2.2⟩
    have hβd : ∀ t ∈ Ico u v,
        HasDerivWithinAt (fun t => φ ((u, h s), t))
          (F (t, φ ((u, h s), t))) (Ici t) t := by
      intro t ht
      exact (hφsol t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
    have hstart : w (s, u) = φ ((u, h s), u) := by
      rw [huWs.1.2]
      exact hsEq.symm
    have hmatch := analyticODE_solution_unique_on_Icc F
      (fun t => w (s, t)) (fun t => φ ((u, h s), t))
      hF' hαc hβc hαd hβd hstart
    exact (hmatch ⟨huv, le_rfl⟩).symm

private theorem Icc_forall_of_local_forward
    {a b : ℝ} (P : ℝ → Prop) (ha : P a)
    (hstep : ∀ t ∈ Icc a b, ∃ V ∈ 𝓝 t,
      ∀ u ∈ V ∩ Icc a b, ∀ v ∈ V ∩ Icc a b, u ≤ v → P u → P v) :
    ∀ t ∈ Icc a b, P t := by
  intro y hy
  let G : Set ℝ := {x | x ∈ Icc a y ∧ P x}
  have haG : a ∈ G := ⟨⟨le_rfl, hy.1⟩, ha⟩
  have hGne : G.Nonempty := ⟨a, haG⟩
  have hGbd : BddAbove G := ⟨y, fun x hx => hx.1.2⟩
  let c : ℝ := sSup G
  have hac : a ≤ c := le_csSup hGbd haG
  have hcy : c ≤ y := csSup_le hGne (fun x hx => hx.1.2)
  have hcab : c ∈ Icc a b := ⟨hac, hcy.trans hy.2⟩
  obtain ⟨V, hV, hforward⟩ := hstep c hcab
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hcV : c ∈ V := mem_of_mem_nhds hV
  obtain ⟨u, huG, hu⟩ := exists_lt_of_lt_csSup hGne
    (show c - ε / 2 < sSup G by dsimp [c]; linarith)
  have huc : u ≤ c := le_csSup hGbd huG
  have huV : u ∈ V := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have huab : u ∈ Icc a b := ⟨huG.1.1, huG.1.2.trans hy.2⟩
  have hPc : P c := hforward u ⟨huV, huab⟩ c ⟨hcV, hcab⟩ huc huG.2
  have hcy' : y ≤ c := by
    by_contra hn
    have hlt : c < y := lt_of_not_ge hn
    let v : ℝ := min ((c + y) / 2) (c + ε / 2)
    have hcv : c < v := lt_min (by linarith) (by linarith)
    have hvy : v ≤ y := by
      have h := min_le_left ((c + y) / 2) (c + ε / 2)
      dsimp [v] at *
      linarith
    have hvV : v ∈ V := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h := min_le_right ((c + y) / 2) (c + ε / 2)
      dsimp [v] at *
      constructor <;> linarith
    have hvab : v ∈ Icc a b := ⟨hac.trans hcv.le, hvy.trans hy.2⟩
    have hPv : P v := hforward c ⟨hcV, hcab⟩ v ⟨hvV, hvab⟩ hcv.le hPc
    have hvG : v ∈ G := ⟨⟨hac.trans hcv.le, hvy⟩, hPv⟩
    have hvc : v ≤ c := le_csSup hGbd hvG
    linarith
  have hcyEq : c = y := le_antisymm hcy hcy'
  simpa only [hcyEq] using hPc

/-- 解析初值截面可沿参考解族在整个闭时间区间内延拓。 -/
theorem analyticODE_parameter_extension_on_Icc
    (F : ℝ × E → E) (S : Set ℝ) (s₀ : ℝ) {a b : ℝ}
    (hs₀ : s₀ ∈ S) (w : ℝ × ℝ → E)
    (hwcont : ContinuousOn w (S ×ˢ Icc a b))
    (hwode : ∀ s ∈ S, ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun u => w (s, u)) (F (t, w (s, t))) (Ici t) t)
    (hF : ∀ t ∈ Icc a b, AnalyticAt ℝ F (t, w (s₀, t)))
    (hinit : ∃ h : ℝ → E, AnalyticAt ℝ h s₀ ∧
      h =ᶠ[𝓝[S] s₀] (fun s => w (s, a))) :
    ∀ t ∈ Icc a b, ∃ h : ℝ → E, AnalyticAt ℝ h s₀ ∧
      h =ᶠ[𝓝[S] s₀] (fun s => w (s, t)) := by
  apply Icc_forall_of_local_forward
    (fun t => ∃ h : ℝ → E, AnalyticAt ℝ h s₀ ∧
      h =ᶠ[𝓝[S] s₀] (fun s => w (s, t))) hinit
  intro t ht
  exact analyticODE_local_transport F S s₀ hs₀ ht w hwcont hwode (hF t ht)

/-- 连续参数化的物理解在参考出口附近有跨越出口的局部解析流。 -/
theorem analyticODE_endpoint_flow
    (F : ℝ × E → E) (S : Set ℝ) (s₀ a Tmax : ℝ) (T : ℝ → ℝ)
    (hs₀ : s₀ ∈ S) (hTcont : ContinuousWithinAt T S s₀)
    (hTbounds : ∀ s ∈ S, T s ∈ Icc a Tmax)
    (w : ℝ × ℝ → E) (hwcont : ContinuousOn w (S ×ˢ Icc a Tmax))
    (hwode : ∀ s ∈ S, ∀ t ∈ Ico a (T s),
      HasDerivWithinAt (fun u => w (s, u)) (F (t, w (s, t))) (Ici t) t)
    (hF : ∀ t ∈ Icc a (T s₀), AnalyticAt ℝ F (t, w (s₀, t)))
    (hinit : ∃ h : ℝ → E, AnalyticAt ℝ h s₀ ∧
      h =ᶠ[𝓝[S] s₀] (fun s => w (s, a))) :
    ∃ flow : ℝ × ℝ → E, AnalyticAt ℝ flow (s₀, T s₀) ∧
      (∀ᶠ s in 𝓝[S] s₀, flow (s, T s) = w (s, T s)) ∧
      HasDerivAt (fun t => flow (s₀, t)) (F (T s₀, flow (s₀, T s₀))) (T s₀) := by
  let t₀ := T s₀
  have ht₀ : t₀ ∈ Icc a Tmax := hTbounds s₀ hs₀
  have hF₀ : AnalyticAt ℝ F (t₀, w (s₀, t₀)) :=
    hF t₀ ⟨ht₀.1, le_rfl⟩
  obtain ⟨φ, hφa, _, hφinit, hφode⟩ :=
    exists_analyticODEFlow_startTime F t₀ (w (s₀, t₀)) hF₀
  have hφprod : ∀ᶠ q in 𝓝 (t₀, w (s₀, t₀)) ×ˢ 𝓝 t₀,
      AnalyticAt ℝ φ q ∧
        HasDerivAt (fun t => φ (q.1, t)) (F (q.2, φ q)) q.2 := by
    simpa only [← nhds_prod_eq] using hφa.eventually_analyticAt.and hφode
  obtain ⟨W₀, hW₀, V₀, hV₀, hφrect⟩ :=
    (Filter.mem_prod_iff (f := 𝓝 (t₀, w (s₀, t₀))) (g := 𝓝 t₀)).mp hφprod
  let W : Set (ℝ × E) :=
    (W₀ ∩ {z | φ (z, z.1) = z.2}) ∩ {z | AnalyticAt ℝ F z}
  have hW : W ∈ 𝓝 (t₀, w (s₀, t₀)) :=
    inter_mem (inter_mem hW₀ hφinit) hF₀.eventually_analyticAt
  have hsnd : ContinuousWithinAt (fun q : ℝ × ℝ => q.2)
      (S ×ˢ Icc a Tmax) (s₀, t₀) := continuous_snd.continuousWithinAt
  have hpair : Tendsto (fun q : ℝ × ℝ => (q.2, w q))
      (𝓝[S ×ˢ Icc a Tmax] (s₀, t₀)) (𝓝 (t₀, w (s₀, t₀))) :=
    (hsnd.prodMk (hwcont (s₀, t₀) ⟨hs₀, ht₀⟩)).tendsto
  have hnear : ∀ᶠ q in 𝓝[S] s₀ ×ˢ 𝓝[Icc a Tmax] t₀, (q.2, w q) ∈ W := by
    rw [← nhdsWithin_prod_eq]
    exact hpair.eventually hW
  obtain ⟨U, hU, V₁, hV₁, hUV⟩ :=
    (Filter.mem_prod_iff (f := 𝓝[S] s₀) (g := 𝓝[Icc a Tmax] t₀)).mp hnear
  obtain ⟨V₂, hV₂, hV₂sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV₁
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV₀ hV₂)
  let V : Set ℝ := Ioo (t₀ - ε) (t₀ + ε)
  have hV : V ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hVsub : V ⊆ V₀ ∩ V₂ := by
    intro t ht
    apply hεsub
    rw [Real.ball_eq_Ioo]
    exact ht
  have hV₀mem : ∀ t ∈ V, t ∈ V₀ := fun t ht => (hVsub ht).1
  have hV₁mem : ∀ t ∈ V ∩ Icc a Tmax, t ∈ V₁ := by
    intro t ht
    exact hV₂sub ⟨(hVsub ht.1).2, ht.2⟩
  have hs₀U : s₀ ∈ U :=
    (show ∀ᶠ s in 𝓝[S] s₀, s ∈ U from hU).self_of_nhdsWithin hs₀
  let τ : ℝ := max a (t₀ - ε / 2)
  have hτlo : a ≤ τ := le_max_left _ _
  have hτhi : τ ≤ t₀ := max_le ht₀.1 (by linarith)
  have hτV : τ ∈ V := by
    change t₀ - ε < τ ∧ τ < t₀ + ε
    have hτlow : t₀ - ε / 2 ≤ τ := le_max_right _ _
    constructor <;> linarith
  have hτevent : ∀ᶠ s in 𝓝[S] s₀, τ ≤ T s := by
    by_cases heq : a = t₀
    · have hτeq : τ = a := by
        apply max_eq_left
        rw [← heq]
        linarith
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hτeq]
      exact (hTbounds s hs).1
    · have hτlt : τ < t₀ := max_lt (lt_of_le_of_ne ht₀.1 heq) (by linarith)
      have hnearT : ∀ᶠ s in 𝓝[S] s₀, τ < T s :=
        (tendsto_order.1 hTcont.tendsto).1 τ hτlt
      filter_upwards [hnearT] with s hs
      exact hs.le
  let S' : Set ℝ := S ∩ {s | τ ≤ T s}
  have hS' : S' ∈ 𝓝[S] s₀ := by
    filter_upwards [self_mem_nhdsWithin, hτevent] with s hs ht
    exact ⟨hs, ht⟩
  have hs₀S' : s₀ ∈ S' := ⟨hs₀, hτhi⟩
  have hS'sub : S' ⊆ S := inter_subset_left
  have hτmax : τ ≤ Tmax := hτhi.trans ht₀.2
  have hwcont' : ContinuousOn w (S' ×ˢ Icc a τ) :=
    hwcont.mono (prod_mono hS'sub (Icc_subset_Icc_right hτmax))
  have hwode' : ∀ s ∈ S', ∀ t ∈ Ico a τ,
      HasDerivWithinAt (fun u => w (s, u)) (F (t, w (s, t))) (Ici t) t := by
    intro s hs t ht
    exact hwode s hs.1 t ⟨ht.1, ht.2.trans_le hs.2⟩
  have hF' : ∀ t ∈ Icc a τ, AnalyticAt ℝ F (t, w (s₀, t)) :=
    fun t ht => hF t ⟨ht.1, ht.2.trans hτhi⟩
  have hinit' : ∃ h : ℝ → E, AnalyticAt ℝ h s₀ ∧
      h =ᶠ[𝓝[S'] s₀] (fun s => w (s, a)) := by
    obtain ⟨h, hh, heq⟩ := hinit
    exact ⟨h, hh, heq.filter_mono (nhdsWithin_mono _ hS'sub)⟩
  obtain ⟨h, hh, heq'⟩ :=
    analyticODE_parameter_extension_on_Icc F S' s₀ hs₀S' w
      hwcont' hwode' hF' hinit' τ ⟨hτlo, le_rfl⟩
  have hle : 𝓝[S] s₀ ≤ 𝓝[S'] s₀ :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hS')
  have heq : h =ᶠ[𝓝[S] s₀] (fun s => w (s, τ)) := heq'.filter_mono hle
  have heq₀ : h s₀ = w (s₀, τ) := heq.self_of_nhdsWithin hs₀
  have hτW : (τ, h s₀) ∈ W := by
    rw [heq₀]
    exact hUV (show (s₀, τ) ∈ U ×ˢ V₁ from
      ⟨hs₀U, hV₁mem τ ⟨hτV, ⟨hτlo, hτmax⟩⟩⟩)
  have ht₀V : t₀ ∈ V := mem_of_mem_nhds hV
  have hφat : AnalyticAt ℝ φ ((τ, h s₀), t₀) :=
    (hφrect (show ((τ, h s₀), t₀) ∈ W₀ ×ˢ V₀ from
      ⟨hτW.1.1, hV₀mem t₀ ht₀V⟩)).1
  let flow : ℝ × ℝ → E := fun q => φ ((τ, h q.1), q.2)
  have hfst : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1) (s₀, t₀) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have hsnd' : AnalyticAt ℝ (fun q : ℝ × ℝ => q.2) (s₀, t₀) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  have harg : AnalyticAt ℝ (fun q : ℝ × ℝ => ((τ, h q.1), q.2)) (s₀, t₀) :=
    (analyticAt_const.prod (hh.comp hfst)).prod hsnd'
  have hflow : AnalyticAt ℝ flow (s₀, t₀) :=
    AnalyticAt.comp (f := fun q : ℝ × ℝ => ((τ, h q.1), q.2)) hφat harg
  have hode₀ : HasDerivAt (fun t => flow (s₀, t))
      (F (t₀, flow (s₀, t₀))) t₀ :=
    (hφrect (show ((τ, h s₀), t₀) ∈ W₀ ×ˢ V₀ from
      ⟨hτW.1.1, hV₀mem t₀ ht₀V⟩)).2
  have hTevent : ∀ᶠ s in 𝓝[S] s₀, T s ∈ V := hTcont.tendsto.eventually hV
  refine ⟨flow, hflow, ?_, hode₀⟩
  filter_upwards [hU, heq, hτevent, hTevent, self_mem_nhdsWithin] with s hsU hsEq hsτ hsV hsS
  have hsbound := hTbounds s hsS
  have hτWs : (τ, h s) ∈ W := by
    rw [hsEq]
    exact hUV (show (s, τ) ∈ U ×ˢ V₁ from
      ⟨hsU, hV₁mem τ ⟨hτV, ⟨hτlo, hτmax⟩⟩⟩)
  have hsub : Icc τ (T s) ⊆ Icc a Tmax := Icc_subset_Icc hτlo hsbound.2
  have htime : ∀ t ∈ Icc τ (T s), t ∈ V := by
    intro t ht
    change t₀ - ε < t ∧ t < t₀ + ε
    have hτ' : t₀ - ε < τ ∧ τ < t₀ + ε := hτV
    have hs' : t₀ - ε < T s ∧ T s < t₀ + ε := hsV
    constructor <;> linarith [ht.1, ht.2]
  have hactualW : ∀ t ∈ Icc τ (T s), (t, w (s, t)) ∈ W := by
    intro t ht
    exact hUV (show (s, t) ∈ U ×ˢ V₁ from
      ⟨hsU, hV₁mem t ⟨htime t ht, hsub ht⟩⟩)
  have hφsol : ∀ t ∈ Icc τ (T s),
      HasDerivAt (fun t => φ ((τ, h s), t))
        (F (t, φ ((τ, h s), t))) t := by
    intro t ht
    exact (hφrect (show ((τ, h s), t) ∈ W₀ ×ˢ V₀ from
      ⟨hτWs.1.1, hV₀mem t (htime t ht)⟩)).2
  have hargcont : ContinuousOn (fun t : ℝ => (s, t)) (Icc τ (T s)) := by fun_prop
  have hαc : ContinuousOn (fun t => w (s, t)) (Icc τ (T s)) :=
    hwcont.comp hargcont (fun t ht => ⟨hsS, hsub ht⟩)
  have hβc : ContinuousOn (fun t => φ ((τ, h s), t)) (Icc τ (T s)) := by
    intro t ht
    exact (hφsol t ht).continuousAt.continuousWithinAt
  have hF'' : ∀ t ∈ Ico τ (T s), AnalyticAt ℝ F (t, w (s, t)) := by
    intro t ht
    exact (hactualW t ⟨ht.1, ht.2.le⟩).2
  have hαd : ∀ t ∈ Ico τ (T s),
      HasDerivWithinAt (fun t => w (s, t)) (F (t, w (s, t))) (Ici t) t := by
    intro t ht
    exact hwode s hsS t ⟨hτlo.trans ht.1, ht.2⟩
  have hβd : ∀ t ∈ Ico τ (T s),
      HasDerivWithinAt (fun t => φ ((τ, h s), t))
        (F (t, φ ((τ, h s), t))) (Ici t) t := by
    intro t ht
    exact (hφsol t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
  have hstart : w (s, τ) = φ ((τ, h s), τ) := by
    rw [hτWs.1.2]
    exact hsEq.symm
  have hmatch := analyticODE_solution_unique_on_Icc F
    (fun t => w (s, t)) (fun t => φ ((τ, h s), t))
    hF'' hαc hβc hαd hβd hstart
  exact (hmatch ⟨hsτ, le_rfl⟩).symm

end TransonicReaction
