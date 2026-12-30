import TransonicVerification.Model.Heat

set_option maxHeartbeats 800000

/-!
# 波后 ODE 的全局存在唯一性

本模块证明：在累计放热不超过 `2/5` 的假设下，激波后常微分方程
从任意 `s∈[1,R]` 出发的解唯一延拓到首次到达 `r=R`。

为避免依赖 Mathlib 中不存在的“最大解延拓”黑盒，我们使用如下路线：

* 在包含真实流动区域的紧盒上证明向量场为 `C¹`，从而 Lipschitz；
* 通过夹逼构造一个在全空间上全局 Lipschitz、有界的向量场；
* 用 Picard–Lindelöf 定理一步得到足够长时间段上的解；
* 用论文引理 2.1 的条件化不变量 `J² ≤ bH₀ + C r⁴` 证明解不会离开紧盒，
  并且首次到达 `r=R` 的时间存在唯一；
* 用 `ODE_solution_unique_of_mem_Icc_right` 证明唯一性。
-/

noncomputable section

namespace TransonicReaction

open Real Set MeasureTheory Metric Filter
open scoped Interval Topology NNReal

/-! ### 常数与盒子 -/

/-- 扩大后的 `J` 上界 `3.7`（论文中实际只用到 `J<3.43`）。 -/
def jHi : ℝ := 37 / 10

/-- 在 `J ∈ [33/14, 73/20]` 上向量场等于真实向量场，之后用线性帽阻止 `J` 越界。 -/
def cSplit : ℝ := 73 / 20

def hLo : ℝ := 9 / 2
def hHi : ℝ := 49 / 10

/-- 统一的时间上界；因为 `r' > 1/3`，从 `r≥1` 到 `R=5/4` 至多需要 `3/4` 时间。 -/
def Tmax : ℝ := 3 / 4

def Rbox : Set ℝ := Icc (1 : ℝ) R
def Jbox : Set ℝ := Icc jOne jHi
def Hbox : Set ℝ := Icc hLo hHi

/-- 状态紧盒 `[1,R] × [33/14,37/10]`。 -/
def stateBox : Set (ℝ × ℝ) := Rbox ×ˢ Jbox

/-- 三变量盒 `(r,J,H)`。 -/
def box3 : Set (ℝ × ℝ × ℝ) := Rbox ×ˢ (Jbox ×ˢ Hbox)

lemma Tmax_pos : 0 < Tmax := by norm_num [Tmax]

/-! ### 区间截断 -/

/-- 把实数截断到 `[a,b]`。 -/
def clampIcc (a b x : ℝ) : ℝ := max a (min x b)

lemma clampIcc_lipschitz (a b : ℝ) : LipschitzWith 1 (clampIcc a b) := by
  unfold clampIcc
  exact (LipschitzWith.id.min_const b).const_max a

lemma clampIcc_mem (a b x : ℝ) (hab : a ≤ b) : clampIcc a b x ∈ Icc a b := by
  constructor
  · exact le_max_left _ _
  · exact max_le hab (min_le_right _ _)

lemma clampIcc_eq_of_mem {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  unfold clampIcc
  rw [min_eq_left hx.2, max_eq_right hx.1]

lemma clampIcc_abs_sub_le (a b x y : ℝ) :
    |clampIcc a b x - clampIcc a b y| ≤ |x - y| := by
  simpa [Real.dist_eq] using (clampIcc_lipschitz a b).dist_le_mul x y

/-! ### `uSmall` 在扩大盒子上的界与光滑性 -/

lemma uSmall_bounds_ext {J H : ℝ} (hJ : J ∈ Jbox) (hH : H ∈ Hbox) :
    (1 / 3 : ℝ) < uSmall J H ∧ uSmall J H < 2 := by
  have hJlo : jOne ≤ J := by simpa [Jbox] using hJ.1
  have hJhi : J ≤ jHi := by simpa [Jbox] using hJ.2
  have hHlo : (9 / 2 : ℝ) ≤ H := by simpa [Hbox, hLo] using hH.1
  have hHhi : H ≤ 49 / 10 := by simpa [Hbox, hHi] using hH.2
  have hdlo : (869 / 1000 : ℝ) < dDisc J H := d_lower_of_box hJlo hHhi
  have hrad : 0 ≤ J ^ 2 - 4 * A * b * H := radicand_nonneg_of_box hJlo hHhi
  have hJpos : 0 < J := lt_of_lt_of_le jOne_pos hJlo
  have hdpos : 0 < dDisc J H := lt_trans (by norm_num) hdlo
  have hdenpos : 0 < J + dDisc J H := by positivity
  have hu := uSmall_eq_rational hJlo hHhi
  have hd_le : dDisc J H ≤ J := by
    unfold dDisc
    calc
      Real.sqrt (J ^ 2 - 4 * A * b * H) ≤ Real.sqrt (J ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hHpos : 0 < H := lt_of_lt_of_le (by norm_num) hHlo
        have hApos : 0 < A := by norm_num [A]
        have hbpos : 0 < b := b_pos
        nlinarith [mul_pos (mul_pos hApos hbpos) hHpos]
      _ = J := Real.sqrt_sq (le_of_lt hJpos)
  constructor
  · rw [hu, lt_div_iff₀ hdenpos]
    have hnum : (18 / 7 : ℝ) ≤ 2 * b * H := by
      norm_num [b]
      nlinarith [hHlo]
    have hden_le : J + dDisc J H ≤ 37 / 5 := by
      have hJ' : J ≤ 37 / 10 := by simpa [jHi] using hJhi
      linarith
    nlinarith [hnum, hden_le, hdenpos]
  · rw [hu, div_lt_iff₀ hdenpos]
    have hnum_le : 2 * b * H ≤ 14 / 5 := by
      norm_num [b]
      nlinarith [hHhi]
    have hJge : (33 / 14 : ℝ) ≤ J := by simpa [jOne] using hJlo
    have hden_ge : (33 / 14 : ℝ) ≤ J + dDisc J H := by
      have hdnonneg : 0 ≤ dDisc J H := le_of_lt hdpos
      linarith
    nlinarith [hnum_le, hden_ge, hdenpos]

lemma uSmall_pos_of_mem {J H : ℝ} (hJ : J ∈ Jbox) (hH : H ∈ Hbox) :
    0 < uSmall J H :=
  lt_trans (by norm_num) (uSmall_bounds_ext hJ hH).1

/-- 二元函数 `(J,H) ↦ uSmall J H`。 -/
def uSmallPair (p : ℝ × ℝ) : ℝ := uSmall p.1 p.2

lemma convex_JH : Convex ℝ (Jbox ×ˢ Hbox) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

lemma isCompact_JH : IsCompact (Jbox ×ˢ Hbox) :=
  isCompact_Icc.prod isCompact_Icc

lemma contDiffOn_uSmallPair : ContDiffOn ℝ 1 uSmallPair (Jbox ×ˢ Hbox) := by
  intro p hp
  have hJlo : jOne ≤ p.1 := hp.1.1
  have hHhi : p.2 ≤ 49 / 10 := hp.2.2
  have hrad : 0 < p.1 ^ 2 - 4 * A * b * p.2 := by
    have hJ : (33 / 14 : ℝ) ≤ p.1 := by simpa [jOne] using hJlo
    have hH : p.2 ≤ 49 / 10 := hHhi
    have h0 := global_disc_lower
    norm_num [A, b] at h0 ⊢
    nlinarith [hJ, hH, h0]
  have hpoly : ContDiffWithinAt ℝ 1 (fun q : ℝ × ℝ => q.1 ^ 2 - 4 * A * b * q.2)
      (Jbox ×ˢ Hbox) p := by fun_prop
  have hsqrt : ContDiffWithinAt ℝ 1
      (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 - 4 * A * b * q.2))
      (Jbox ×ˢ Hbox) p :=
    hpoly.sqrt (ne_of_gt hrad)
  have hfst : ContDiffWithinAt ℝ 1 (fun q : ℝ × ℝ => q.1) (Jbox ×ˢ Hbox) p := by
    fun_prop
  have hsub : ContDiffWithinAt ℝ 1
      (fun q : ℝ × ℝ => q.1 - Real.sqrt (q.1 ^ 2 - 4 * A * b * q.2))
      (Jbox ×ˢ Hbox) p := hfst.sub hsqrt
  have hdiv := hsub.div_const (2 * A)
  convert hdiv using 1
  ext q
  simp [uSmallPair, uSmall, dDisc]

lemma contDiffWithinAt_uSmall3 (q : ℝ × ℝ × ℝ)
    (hJH : (q.2.1, q.2.2) ∈ Jbox ×ˢ Hbox) :
    ContDiffWithinAt ℝ 1 (fun p : ℝ × ℝ × ℝ => uSmall p.2.1 p.2.2) box3 q := by
  have hrad : 0 < q.2.1 ^ 2 - 4 * A * b * q.2.2 := by
    have hJ : (33 / 14 : ℝ) ≤ q.2.1 := by simpa [jOne] using hJH.1.1
    have hH : q.2.2 ≤ 49 / 10 := hJH.2.2
    have h0 := global_disc_lower
    norm_num [A, b] at h0 ⊢
    nlinarith [hJ, hH, h0]
  have hpoly : ContDiffWithinAt ℝ 1
      (fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2 - 4 * A * b * p.2.2) box3 q := by fun_prop
  have hsqrt : ContDiffWithinAt ℝ 1
      (fun p : ℝ × ℝ × ℝ => Real.sqrt (p.2.1 ^ 2 - 4 * A * b * p.2.2)) box3 q :=
    hpoly.sqrt (ne_of_gt hrad)
  have hJfun : ContDiffWithinAt ℝ 1 (fun p : ℝ × ℝ × ℝ => p.2.1) box3 q := by
    fun_prop
  have hsub : ContDiffWithinAt ℝ 1
      (fun p : ℝ × ℝ × ℝ => p.2.1 - Real.sqrt (p.2.1 ^ 2 - 4 * A * b * p.2.2))
      box3 q := hJfun.sub hsqrt
  have hdiv := hsub.div_const (2 * A)
  convert hdiv using 1
  ext p
  simp [uSmall, dDisc]

/-- 三变量向量场 `(r,J,H) ↦ (u, 2u(J-u)/r)`。 -/
def rawVec3 (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (uSmall q.2.1 q.2.2,
    2 * uSmall q.2.1 q.2.2 * (q.2.1 - uSmall q.2.1 q.2.2) / q.1)

lemma convex_box3 : Convex ℝ box3 :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

lemma isCompact_box3 : IsCompact box3 :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma contDiffOn_rawVec3 : ContDiffOn ℝ 1 rawVec3 box3 := by
  intro q hq
  have hRmem : q.1 ∈ Rbox := hq.1
  have hJHmem : (q.2.1, q.2.2) ∈ Jbox ×ˢ Hbox := hq.2
  have hrpos : 0 < q.1 := by
    have h1 : (1 : ℝ) ≤ q.1 := hRmem.1
    linarith
  have huJH : ContDiffWithinAt ℝ 1 uSmallPair (Jbox ×ˢ Hbox) (q.2.1, q.2.2) :=
    contDiffOn_uSmallPair _ hJHmem
  have hu : ContDiffWithinAt ℝ 1
      (fun q : ℝ × ℝ × ℝ => uSmall q.2.1 q.2.2) box3 q :=
    contDiffWithinAt_uSmall3 q hJHmem
  have hJ : ContDiffWithinAt ℝ 1 (fun q : ℝ × ℝ × ℝ => q.2.1) box3 q := by
    fun_prop
  have hrfun : ContDiffWithinAt ℝ 1 (fun q : ℝ × ℝ × ℝ => q.1) box3 q := by
    fun_prop
  have h2 : ContDiffWithinAt ℝ 1 (fun _ : ℝ × ℝ × ℝ => (2 : ℝ)) box3 q :=
    contDiffWithinAt_const
  have hprod : ContDiffWithinAt ℝ 1
      (fun q : ℝ × ℝ × ℝ =>
        2 * uSmall q.2.1 q.2.2 * (q.2.1 - uSmall q.2.1 q.2.2))
      box3 q := (h2.mul hu).mul (hJ.sub hu)
  have hquot : ContDiffWithinAt ℝ 1
      (fun q : ℝ × ℝ × ℝ =>
        2 * uSmall q.2.1 q.2.2 * (q.2.1 - uSmall q.2.1 q.2.2) / q.1) box3 q :=
    hprod.div hrfun (ne_of_gt hrpos)
  have hpair : ContDiffWithinAt ℝ 1
      (fun q : ℝ × ℝ × ℝ =>
        (uSmall q.2.1 q.2.2,
          2 * uSmall q.2.1 q.2.2 * (q.2.1 - uSmall q.2.1 q.2.2) / q.1)) box3 q :=
    hu.prodMk hquot
  exact hpair

lemma exists_lipschitz_rawVec3 :
    ∃ K : ℝ≥0, LipschitzOnWith K rawVec3 box3 :=
  contDiffOn_rawVec3.exists_lipschitzOnWith one_ne_zero convex_box3 isCompact_box3

/-- 在 `z=(r,J)` 上作用夹逼 `(r,J) ↦ (r,H)` 之前的三变量映射。 -/
def phi (g : ℝ → ℝ) (τ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (clampIcc 1 R z.1, clampIcc jOne jHi z.2, Hfun g τ)

lemma phi_mem_box3 {g : ℝ → ℝ} (hg : HeatBudget g) {τ : ℝ} (hτ : τ ∈ Icc 0 Tmax)
    (z : ℝ × ℝ) : phi g τ z ∈ box3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact clampIcc_mem 1 R z.1 (by norm_num [R])
  · exact clampIcc_mem jOne jHi z.2 (by norm_num [jOne, jHi])
  · exact Hfun_bounds hg hτ.1

lemma phi_lipschitz (g : ℝ → ℝ) (τ : ℝ) : LipschitzWith 1 (phi g τ) := by
  have hR : LipschitzWith 1 (fun z : ℝ × ℝ => clampIcc 1 R z.1) :=
    by
      change LipschitzWith 1 (clampIcc 1 R ∘ Prod.fst)
      simpa using (clampIcc_lipschitz 1 R).comp LipschitzWith.prod_fst
  have hJ : LipschitzWith 1 (fun z : ℝ × ℝ => clampIcc jOne jHi z.2) :=
    by
      change LipschitzWith 1 (clampIcc jOne jHi ∘ Prod.snd)
      simpa using (clampIcc_lipschitz jOne jHi).comp LipschitzWith.prod_snd
  have hH : LipschitzWith 1 (fun _ : ℝ × ℝ => Hfun g τ) :=
    (LipschitzWith.const (Hfun g τ)).weaken (by norm_num)
  change LipschitzWith 1 (fun z : ℝ × ℝ =>
    (clampIcc 1 R z.1, clampIcc jOne jHi z.2, Hfun g τ))
  exact hR.prodMk (hJ.prodMk hH)

def globalRaw (g : ℝ → ℝ) (τ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  rawVec3 (phi g τ z)

def capTerm (z : ℝ × ℝ) : ℝ :=
  max 0 (460 * (jHi - clampIcc jOne jHi z.2))

lemma capTerm_lipschitz : LipschitzWith 460 (capTerm) := by
  have hJ : LipschitzWith 1 (fun z : ℝ × ℝ => clampIcc jOne jHi z.2) :=
    by
      change LipschitzWith 1 (clampIcc jOne jHi ∘ Prod.snd)
      simpa using (clampIcc_lipschitz jOne jHi).comp LipschitzWith.prod_snd
  have hsub : LipschitzWith (0 + 1) (fun z : ℝ × ℝ => jHi - clampIcc jOne jHi z.2) :=
    (LipschitzWith.const jHi).sub hJ
  have hsub' : LipschitzWith 1 (fun z : ℝ × ℝ => jHi - clampIcc jOne jHi z.2) := by
    simpa using hsub
  have hscaled' : LipschitzWith (460 : ℝ≥0)
      (fun z : ℝ × ℝ => 460 * (jHi - clampIcc jOne jHi z.2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hsub'.dist_le_mul x y
    have hdist : dist (jHi - clampIcc jOne jHi x.2) (jHi - clampIcc jOne jHi y.2) ≤ dist x y := by
      simpa using h
    calc
      dist (460 * (jHi - clampIcc jOne jHi x.2))
          (460 * (jHi - clampIcc jOne jHi y.2))
          = 460 * dist (jHi - clampIcc jOne jHi x.2)
              (jHi - clampIcc jOne jHi y.2) := by
            simp only [Real.dist_eq]
            rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 460)]
      _ ≤ 460 * dist x y := by gcongr
      _ = ((460 : ℝ≥0) : ℝ) * dist x y := by norm_num
  have hcap := hscaled'.const_max 0
  exact hcap

/-- 全局 Lipschitz、有界的向量场：在真实盒子内等于 `(uSmall, 2u(J-u)/r)`，
当 `J` 超过 `73/20` 时用线性帽减速，并在 `J≥37/10` 时把 `J'` 压成 0。 -/
def globalVec (g : ℝ → ℝ) (τ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let q := globalRaw g τ z
  (q.1, min q.2 (capTerm z))

lemma globalRaw_lipschitz {g : ℝ → ℝ} (hg : HeatBudget g) {τ : ℝ}
    (hτ : τ ∈ Icc 0 Tmax) {K : ℝ≥0} (hK : LipschitzOnWith K rawVec3 box3) :
    LipschitzWith K (globalRaw g τ) := by
  have hcomp : LipschitzOnWith (K * 1) (fun z : ℝ × ℝ => rawVec3 (phi g τ z)) Set.univ :=
    hK.comp (phi_lipschitz g τ).lipschitzOnWith
      (fun z _ => phi_mem_box3 hg hτ z)
  have hcomp' : LipschitzWith K (fun z : ℝ × ℝ => rawVec3 (phi g τ z)) := by
    simpa using hcomp
  change LipschitzWith K (fun z : ℝ × ℝ => rawVec3 (phi g τ z))
  exact hcomp'

lemma globalVec_lipschitz {g : ℝ → ℝ} (hg : HeatBudget g) {τ : ℝ}
    (hτ : τ ∈ Icc 0 Tmax) {K : ℝ≥0} (hK : LipschitzOnWith K rawVec3 box3) :
    LipschitzWith (max K 460) (globalVec g τ) := by
  have hraw := globalRaw_lipschitz hg hτ hK
  have hU : LipschitzWith K
      (fun z : ℝ × ℝ => (globalRaw g τ z).1) := by
    change LipschitzWith K (Prod.fst ∘ globalRaw g τ)
    have h := LipschitzWith.prod_fst.comp hraw
    simpa using h
  have hG : LipschitzWith K
      (fun z : ℝ × ℝ => (globalRaw g τ z).2) := by
    change LipschitzWith K (Prod.snd ∘ globalRaw g τ)
    have h := LipschitzWith.prod_snd.comp hraw
    simpa using h
  have hJdot : LipschitzWith (max K 460)
      (fun z : ℝ × ℝ => min (globalRaw g τ z).2 (capTerm z)) :=
    hG.min capTerm_lipschitz
  have hpair : LipschitzWith (max K (max K 460))
      (fun z : ℝ × ℝ => ((globalRaw g τ z).1,
        min (globalRaw g τ z).2 (capTerm z))) :=
    hU.prodMk hJdot
  have hpair' : LipschitzWith (max K 460)
      (fun z : ℝ × ℝ => ((globalRaw g τ z).1,
        min (globalRaw g τ z).2 (capTerm z))) := by
    simpa using hpair
  change LipschitzWith (max K 460)
    (fun z : ℝ × ℝ => ((globalRaw g τ z).1,
      min (globalRaw g τ z).2 (capTerm z)))
  exact hpair'

lemma globalVec_norm_le {g : ℝ → ℝ} (hg : HeatBudget g) {τ : ℝ}
    (hτ : τ ∈ Icc 0 Tmax) (z : ℝ × ℝ) :
    ‖globalVec g τ z‖ ≤ 23 := by
  let J : ℝ := clampIcc jOne jHi z.2
  let H : ℝ := Hfun g τ
  let U : ℝ := uSmall J H
  let Rr : ℝ := clampIcc 1 R z.1
  have hJmem : J ∈ Jbox := clampIcc_mem jOne jHi z.2 (by norm_num [jOne, jHi])
  have hHmem : H ∈ Hbox := Hfun_bounds hg hτ.1
  have hRmem : Rr ∈ Rbox := clampIcc_mem 1 R z.1 (by norm_num [R])
  have hub := uSmall_bounds_ext hJmem hHmem
  have hUpos : 0 < U := lt_trans (by norm_num) hub.1
  have hUle : U < 2 := hub.2
  have hJge : (33 / 14 : ℝ) ≤ J := by simpa [J, Jbox, jOne] using hJmem.1
  have hJle : J ≤ 37 / 10 := by simpa [J, Jbox, jHi] using hJmem.2
  have hRge : 1 ≤ Rr := by simpa [Rr, Rbox] using hRmem.1
  have hRpos : 0 < Rr := by linarith
  have hWpos : 0 < J - U := by nlinarith
  have hGnonneg : 0 ≤ 2 * U * (J - U) / Rr := by positivity
  have hGle : 2 * U * (J - U) / Rr ≤ 23 := by
    rw [div_le_iff₀ hRpos]
    have hJU : J - U ≤ 37 / 10 := by nlinarith
    have hnum : 2 * U * (J - U) ≤ 2 * 2 * (37 / 10) := by
      calc
        2 * U * (J - U) = (2 * U) * (J - U) := by ring
        _ ≤ 4 * (J - U) := by
          gcongr
          linarith [hUle]
        _ ≤ 4 * (37 / 10) := by gcongr
        _ = 2 * 2 * (37 / 10) := by norm_num
    nlinarith
  let G : ℝ := 2 * U * (J - U) / Rr
  have hcapnonneg : 0 ≤ capTerm z := le_max_left 0 _
  have hminnonneg : 0 ≤ min G (capTerm z) := le_min hGnonneg hcapnonneg
  have hminle : min G (capTerm z) ≤ 23 :=
    le_trans (min_le_left _ _) hGle
  have hUabs : |U| ≤ 23 := by
    rw [abs_of_pos hUpos]
    linarith
  have hminabs : |min G (capTerm z)| ≤ 23 := by
    rw [abs_of_nonneg hminnonneg]
    exact hminle
  have hglobal : globalVec g τ z = (U, min G (capTerm z)) := rfl
  rw [hglobal, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le hUabs hminabs

lemma globalVec_continuousOn_fixed {g : ℝ → ℝ} (hg : HeatBudget g) (z : ℝ × ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun τ => globalVec g τ z) (Icc 0 T) := by
  let J : ℝ := clampIcc jOne jHi z.2
  let Rr : ℝ := clampIcc 1 R z.1
  have hJmem : J ∈ Jbox := clampIcc_mem jOne jHi z.2 (by norm_num [jOne, jHi])
  have hRmem : Rr ∈ Rbox := clampIcc_mem 1 R z.1 (by norm_num [R])
  have hRpos : 0 < Rr := by
    have h1 : (1 : ℝ) ≤ Rr := hRmem.1
    linarith
  have hHcont : ContinuousOn (fun τ => Hfun g τ) (Icc 0 T) :=
    Hfun_continuousOn hg hT
  have hpairH : ContinuousOn (fun τ => (J, Hfun g τ)) (Icc 0 T) :=
    continuousOn_const.prodMk hHcont
  have hUbase : ContinuousOn uSmallPair (Jbox ×ˢ Hbox) :=
    contDiffOn_uSmallPair.continuousOn
  have hUcomp : ContinuousOn (fun τ => uSmallPair (J, Hfun g τ)) (Icc 0 T) :=
    hUbase.comp hpairH (fun τ hτ => ⟨hJmem, Hfun_bounds hg hτ.1⟩)
  let Uf : ℝ → ℝ := fun τ => uSmallPair (J, Hfun g τ)
  have hUf : ContinuousOn Uf (Icc 0 T) := hUcomp
  have hnum : ContinuousOn (fun τ => 2 * Uf τ * (J - Uf τ)) (Icc 0 T) := by
    have h1 : ContinuousOn (fun τ => (2 : ℝ) * Uf τ) (Icc 0 T) :=
      continuousOn_const.mul hUf
    have h2 : ContinuousOn (fun τ => J - Uf τ) (Icc 0 T) :=
      continuousOn_const.sub hUf
    exact h1.mul h2
  have hG : ContinuousOn (fun τ => 2 * Uf τ * (J - Uf τ) / Rr) (Icc 0 T) :=
    hnum.div continuousOn_const (fun τ _ => ne_of_gt hRpos)
  have hpairG : ContinuousOn
      (fun τ => (2 * Uf τ * (J - Uf τ) / Rr, capTerm z)) (Icc 0 T) :=
    hG.prodMk continuousOn_const
  have hmin : ContinuousOn
      (fun τ => min (2 * Uf τ * (J - Uf τ) / Rr) (capTerm z)) (Icc 0 T) :=
    continuous_min.comp_continuousOn hpairG
  have hglobal : (fun τ => globalVec g τ z) =
      fun τ => (Uf τ, min (2 * Uf τ * (J - Uf τ) / Rr) (capTerm z)) := by
    funext τ
    rfl
  rw [hglobal]
  exact hUf.prodMk hmin

noncomputable def rawLip : ℝ≥0 := Classical.choose exists_lipschitz_rawVec3

lemma rawLip_spec : LipschitzOnWith rawLip rawVec3 box3 :=
  Classical.choose_spec exists_lipschitz_rawVec3

def globalLip : ℝ≥0 := max rawLip 460

lemma exists_global_solution {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = (s, jUp s) ∧
      ∀ τ ∈ Icc 0 Tmax,
        HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ := by
  let t0 : Icc (0 : ℝ) Tmax := ⟨0, le_rfl, le_of_lt Tmax_pos⟩
  let a : ℝ≥0 := 69 / 4
  have hPL : IsPicardLindelof (fun τ z => globalVec g τ z) t0 (s, jUp s) a 0 23 globalLip := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have hlip : LipschitzOnWith globalLip (globalVec g τ) (closedBall (s, jUp s) a) := by
        have h := (globalVec_lipschitz hg hτ rawLip_spec).lipschitzOnWith
          (s := closedBall (s, jUp s) a)
        simpa [globalLip] using h
      exact hlip
    · intro x _
      exact globalVec_continuousOn_fixed hg x (le_of_lt Tmax_pos)
    · intro τ hτ x _
      exact globalVec_norm_le hg hτ x
    · norm_num [t0, Tmax, a]
  obtain ⟨z, hz0, hzd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨z, ?_, ?_⟩
  · simpa [t0] using hz0
  · intro τ hτ
    exact hzd τ hτ

lemma jUp_lt_jHi {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R) : jUp s < jHi := by
  have hRmem : R ∈ Icc (1 : ℝ) R := ⟨by norm_num [R], le_rfl⟩
  have hle : jUp s ≤ jUp R := by
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact le_of_lt (jUp_strictMonoOn hs hRmem hlt)
    · rw [heq]
  rw [jUp_at_R] at hle
  have h5 := sqrt5_bounds.2
  unfold jHi
  nlinarith [hle, h5]

lemma jUp_mem_Jbox {s : ℝ} (hs : s ∈ Icc (1 : ℝ) R) : jUp s ∈ Jbox :=
  ⟨jUp_ge_jOne hs, le_of_lt (jUp_lt_jHi hs)⟩

lemma clampIcc_eq_right {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    clampIcc a b x = b := by
  unfold clampIcc
  rw [min_eq_right hx, max_eq_right hab]

lemma clampIcc_eq_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    clampIcc a b x = a := by
  unfold clampIcc
  rw [min_eq_left (le_trans hx hab), max_eq_left hx]

lemma globalVec_fst (g : ℝ → ℝ) (τ : ℝ) (z : ℝ × ℝ) :
    (globalVec g τ z).1 = uSmall (clampIcc jOne jHi z.2) (Hfun g τ) := rfl

lemma globalVec_snd (g : ℝ → ℝ) (τ : ℝ) (z : ℝ × ℝ) :
    (globalVec g τ z).2 =
      min (2 * uSmall (clampIcc jOne jHi z.2) (Hfun g τ) *
        (clampIcc jOne jHi z.2 - uSmall (clampIcc jOne jHi z.2) (Hfun g τ)) /
        clampIcc 1 R z.1) (capTerm z) := rfl

lemma continuousOn_of_globalSol {g : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ) :
    ContinuousOn z (Icc 0 Tmax) :=
  fun t ht => (hzd t ht).continuousWithinAt

lemma derivAt_of_globalSol {g : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    HasDerivAt z (globalVec g t (z t)) t :=
  (hzd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma hasDerivAt_fst_of_globalSol {g : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    HasDerivAt (fun τ => (z τ).1) (globalVec g t (z t)).1 t := by
  have hz := derivAt_of_globalSol hzd ht
  simpa using hz.hasFDerivAt.fst.hasDerivAt

lemma hasDerivAt_snd_of_globalSol {g : ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    HasDerivAt (fun τ => (z τ).2) (globalVec g t (z t)).2 t := by
  have hz := derivAt_of_globalSol hzd ht
  simpa using hz.hasFDerivAt.snd.hasDerivAt

lemma globalVec_snd_nonneg {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ}
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    0 ≤ (globalVec g t (z t)).2 := by
  let J : ℝ := clampIcc jOne jHi (z t).2
  let H : ℝ := Hfun g t
  let U : ℝ := uSmall J H
  let Rr : ℝ := clampIcc 1 R (z t).1
  have hJmem : J ∈ Jbox := clampIcc_mem jOne jHi (z t).2 (by norm_num [jOne, jHi])
  have hHmem : H ∈ Hbox := Hfun_bounds hg ht.1.le
  have hRmem : Rr ∈ Rbox := clampIcc_mem 1 R (z t).1 (by norm_num [R])
  have hub := uSmall_bounds_ext hJmem hHmem
  have hUpos : 0 < U := lt_trans (by norm_num) hub.1
  have hUle : U < 2 := hub.2
  have hJge : (33 / 14 : ℝ) ≤ J := by simpa [J, Jbox, jOne] using hJmem.1
  have hWpos : 0 < J - U := by nlinarith
  have hRpos : 0 < Rr := by
    have h1 : (1 : ℝ) ≤ Rr := by simpa [Rr, Rbox] using hRmem.1
    linarith
  have hGpos : 0 < 2 * U * (J - U) / Rr := by positivity
  have hglobal : (globalVec g t (z t)).2 = min (2 * U * (J - U) / Rr) (capTerm (z t)) :=
    rfl
  rw [hglobal]
  exact le_min (le_of_lt hGpos) (le_max_left 0 _)

lemma globalSol_J_monotone {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ) :
    MonotoneOn (fun τ => (z τ).2) (Icc 0 Tmax) := by
  have hzcont := continuousOn_of_globalSol hzd
  have hJcont : ContinuousOn (fun τ => (z τ).2) (Icc 0 Tmax) := hzcont.snd
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) Tmax) hJcont
    (f' := fun τ => (globalVec g τ (z τ)).2)
  · intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_snd_of_globalSol hzd ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact globalVec_snd_nonneg hg ht

lemma globalSol_J_ge_jOne {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R) :
    ∀ t ∈ Icc 0 Tmax, jOne ≤ (z t).2 := by
  intro t ht
  have hmono := globalSol_J_monotone hg hzd
  have h0mem : (0 : ℝ) ∈ Icc 0 Tmax := ⟨le_rfl, le_of_lt Tmax_pos⟩
  have h := hmono h0mem ht ht.1
  change (z 0).2 ≤ (z t).2 at h
  have hz0snd : (z 0).2 = jUp s := by rw [hz0]
  rw [hz0snd] at h
  exact le_trans (jUp_ge_jOne hs) h

lemma globalSol_J_le_jHi {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R) :
    ∀ t ∈ Icc 0 Tmax, (z t).2 ≤ jHi := by
  intro t ht
  by_contra hgt
  push_neg at hgt
  let Jfun : ℝ → ℝ := fun τ => (z τ).2
  have hzcont := continuousOn_of_globalSol hzd
  have hJcont : ContinuousOn Jfun (Icc 0 Tmax) := hzcont.snd
  have hmono := globalSol_J_monotone hg hzd
  have hJ0lt : Jfun 0 < jHi := by
    show (z 0).2 < jHi
    rw [hz0]
    exact jUp_lt_jHi hs
  have hcont_t : ContinuousOn Jfun (Icc 0 t) :=
    hJcont.mono (fun x hx => ⟨hx.1, le_trans hx.2 ht.2⟩)
  have hmem : jHi ∈ Icc (Jfun 0) (Jfun t) := ⟨le_of_lt hJ0lt, le_of_lt hgt⟩
  obtain ⟨s0, hs0mem, hs0eq⟩ := intermediate_value_Icc ht.1 hcont_t hmem
  have hs0_t : s0 < t := by
    rcases lt_or_eq_of_le hs0mem.2 with hlt | heq
    · exact hlt
    · exfalso
      have hEq : Jfun t = jHi := by rw [← heq]; exact hs0eq
      linarith [hgt]
  have hs0_Icc : s0 ∈ Icc 0 Tmax := ⟨hs0mem.1, le_trans hs0mem.2 ht.2⟩
  have hzero : ∀ r ∈ Ioo s0 t, HasDerivAt Jfun 0 r := by
    intro r hr
    have hrIoo : r ∈ Ioo 0 Tmax :=
      ⟨lt_of_le_of_lt hs0mem.1 hr.1, lt_of_lt_of_le hr.2 ht.2⟩
    have hder := hasDerivAt_snd_of_globalSol hzd hrIoo
    have hrIcc : r ∈ Icc 0 Tmax := ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
    have hge : jHi ≤ Jfun r := by
      have h := hmono hs0_Icc hrIcc (le_of_lt hr.1)
      change Jfun s0 ≤ Jfun r at h
      rwa [hs0eq] at h
    have hJclamp : clampIcc jOne jHi (z r).2 = jHi := by
      apply clampIcc_eq_right (by norm_num [jOne, jHi])
      simpa [Jfun] using hge
    have hcap0 : capTerm (z r) = 0 := by
      simp [capTerm, hJclamp]
    have hmin : (globalVec g r (z r)).2 =
        min (2 * uSmall (clampIcc jOne jHi (z r).2) (Hfun g r) *
          (clampIcc jOne jHi (z r).2 -
            uSmall (clampIcc jOne jHi (z r).2) (Hfun g r)) /
          clampIcc 1 R (z r).1) 0 := by
      rw [globalVec_snd, hcap0]
    have hnonneg : 0 ≤ (globalVec g r (z r)).2 := globalVec_snd_nonneg hg (z := z) hrIoo
    rw [hmin] at hnonneg
    have hsecond : (globalVec g r (z r)).2 = 0 := by
      rw [hmin]
      exact le_antisymm (min_le_right _ _) hnonneg
    rw [hsecond] at hder
    exact hder
  have hcont_seg : ContinuousOn Jfun (Icc s0 t) :=
    hJcont.mono (fun x hx => ⟨le_trans hs0mem.1 hx.1, le_trans hx.2 ht.2⟩)
  obtain ⟨c, hc, hc0⟩ :=
    exists_hasDerivAt_eq_slope Jfun (fun _ : ℝ => (0 : ℝ)) hs0_t hcont_seg
      (fun r hr => hzero r hr)
  have hden : t - s0 ≠ 0 := ne_of_gt (sub_pos.mpr hs0_t)
  have hdiff : Jfun t - Jfun s0 = 0 := by
    have hq : (Jfun t - Jfun s0) / (t - s0) = 0 := hc0.symm
    rcases (div_eq_zero_iff.mp hq) with h | h
    · exact h
    · exact absurd h hden
  have hJt : Jfun t = jHi := by
    have : Jfun t = Jfun s0 := sub_eq_zero.mp hdiff
    rw [this, hs0eq]
  linarith [hgt, hJt]

lemma globalSol_J_mem_Jbox {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R) :
    ∀ t ∈ Icc 0 Tmax, (z t).2 ∈ Jbox := by
  intro t ht
  exact ⟨globalSol_J_ge_jOne hg hzd hz0 hs t ht, globalSol_J_le_jHi hg hzd hz0 hs t ht⟩

lemma globalSol_r_deriv {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R)
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    HasDerivAt (fun τ => (z τ).1) (uSmall (z t).2 (Hfun g t)) t := by
  have hJmem : (z t).2 ∈ Jbox :=
    globalSol_J_mem_Jbox hg hzd hz0 hs t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hclamp : clampIcc jOne jHi (z t).2 = (z t).2 := clampIcc_eq_of_mem hJmem
  have hder := hasDerivAt_fst_of_globalSol hzd ht
  rw [globalVec_fst, hclamp] at hder
  exact hder

lemma globalSol_r_deriv_ge {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R)
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    (1 / 3 : ℝ) ≤ uSmall (z t).2 (Hfun g t) := by
  have hJmem : (z t).2 ∈ Jbox :=
    globalSol_J_mem_Jbox hg hzd hz0 hs t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hHmem : Hfun g t ∈ Hbox := Hfun_bounds hg ht.1.le
  exact le_of_lt (uSmall_bounds_ext hJmem hHmem).1

lemma globalSol_r_monotone {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R) :
    MonotoneOn (fun τ => (z τ).1) (Icc 0 Tmax) := by
  have hzcont := continuousOn_of_globalSol hzd
  have hrcont : ContinuousOn (fun τ => (z τ).1) (Icc 0 Tmax) := hzcont.fst
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) Tmax) hrcont
    (f' := fun τ => uSmall (z τ).2 (Hfun g τ))
  · intro t ht
    rw [interior_Icc] at ht
    exact (globalSol_r_deriv hg hzd hz0 hs ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have hge := globalSol_r_deriv_ge hg hzd hz0 hs ht
    linarith

lemma globalSol_r_growth {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R) :
    ∀ t ∈ Icc 0 Tmax, s + t / 3 ≤ (z t).1 := by
  have hzcont := continuousOn_of_globalSol hzd
  have hrcont : ContinuousOn (fun τ => (z τ).1) (Icc 0 Tmax) := hzcont.fst
  have hdiff : DifferentiableOn ℝ (fun τ => (z τ).1) (interior (Icc 0 Tmax)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact (globalSol_r_deriv hg hzd hz0 hs ht).differentiableAt.differentiableWithinAt
  have hge : ∀ t ∈ interior (Icc 0 Tmax),
      (1 / 3 : ℝ) ≤ deriv (fun τ => (z τ).1) t := by
    intro t ht
    rw [interior_Icc] at ht
    rw [(globalSol_r_deriv hg hzd hz0 hs ht).deriv]
    exact globalSol_r_deriv_ge hg hzd hz0 hs ht
  have hmain := (convex_Icc (0 : ℝ) Tmax).mul_sub_le_image_sub_of_le_deriv
    hrcont hdiff hge
  intro t ht
  have h := hmain 0 ⟨le_rfl, le_of_lt Tmax_pos⟩ t ht ht.1
  have h0 : (z 0).1 = s := by rw [hz0]
  rw [h0] at h
  linarith

lemma exists_first_exit {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R) :
    ∃ T : ℝ, T ∈ Icc 0 Tmax ∧ (z T).1 = R ∧
      (∀ τ, 0 ≤ τ → τ < T → (z τ).1 < R) ∧
      (∀ τ ∈ Icc 0 T, (z τ).1 ≤ R) := by
  let E : Set ℝ := Icc 0 Tmax ∩ (fun τ => (z τ).1) ⁻¹' {R}
  have hzcont := continuousOn_of_globalSol hzd
  have hrcont : ContinuousOn (fun τ => (z τ).1) (Icc 0 Tmax) := hzcont.fst
  have hEclosed : IsClosed E :=
    hrcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hgrowth := globalSol_r_growth hg hzd hz0 hs
  have h0r : (z 0).1 = s := by rw [hz0]
  have hTmax_r : R ≤ (z Tmax).1 := by
    have h := hgrowth Tmax ⟨le_of_lt Tmax_pos, le_rfl⟩
    have hs1 : (1 : ℝ) ≤ s := hs.1
    have hT : Tmax / 3 = R - 1 := by norm_num [Tmax, R]
    linarith [h, hs1, hT]
  have hRmem : R ∈ Icc ((fun τ => (z τ).1) 0) ((fun τ => (z τ).1) Tmax) := by
    constructor
    · change (z 0).1 ≤ R
      rw [h0r]
      exact hs.2
    · exact hTmax_r
  obtain ⟨t0, ht0mem, ht0eq⟩ := intermediate_value_Icc (le_of_lt Tmax_pos) hrcont hRmem
  have hEne : E.Nonempty := ⟨t0, ht0mem, ht0eq⟩
  have hBdd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
  let T : ℝ := sInf E
  have hTmem : T ∈ E := hEclosed.csInf_mem hEne hBdd
  have hTr : (z T).1 = R := hTmem.2
  refine ⟨T, hTmem.1, hTmem.2, ?_, ?_⟩
  · intro τ hτ0 hτT
    by_contra hge
    push_neg at hge
    have hτTmax : τ ≤ Tmax := le_trans (le_of_lt hτT) hTmem.1.2
    have hleR : (z τ).1 ≤ R := by
      have hmono := globalSol_r_monotone hg hzd hz0 hs
      have h := hmono ⟨hτ0, hτTmax⟩ hTmem.1 (le_of_lt hτT)
      change (z τ).1 ≤ (z T).1 at h
      rwa [hTr] at h
    have hτeq : (z τ).1 = R := le_antisymm hleR hge
    have hτE : τ ∈ E := ⟨⟨hτ0, hτTmax⟩, by simpa using hτeq⟩
    have hle : T ≤ τ := by
      have := csInf_le hBdd hτE
      simpa [T] using this
    linarith
  · intro τ hτ
    have hτTmax : τ ∈ Icc 0 Tmax := ⟨hτ.1, le_trans hτ.2 hTmem.1.2⟩
    have hmono := globalSol_r_monotone hg hzd hz0 hs
    have h := hmono hτTmax hTmem.1 hτ.2
    change (z τ).1 ≤ (z T).1 at h
    rwa [hTr] at h

lemma globalSol_r_ge_one {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R) :
    ∀ t ∈ Icc 0 Tmax, 1 ≤ (z t).1 := by
  intro t ht
  have hmono := globalSol_r_monotone hg hzd hz0 hs
  have h := hmono ⟨le_rfl, le_of_lt Tmax_pos⟩ ht ht.1
  change (z 0).1 ≤ (z t).1 at h
  have h0 : (z 0).1 = s := by rw [hz0]
  rw [h0] at h
  exact le_trans hs.1 h

/-- 论文引理 2.1 的条件化不变量。 -/
def Zinv (z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  ((z t).2 ^ 2 - b * (9 / 2)) / (z t).1 ^ 4

lemma Zinv_hasDerivAt {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R)
    {t : ℝ} (ht : t ∈ Ioo 0 Tmax) :
    HasDerivAt (Zinv z)
      ((2 * (z t).2 * (globalVec g t (z t)).2 * (z t).1 ^ 4 -
        ((z t).2 ^ 2 - b * (9 / 2)) *
          (4 * (z t).1 ^ 3 * uSmall (z t).2 (Hfun g t))) /
        ((z t).1 ^ 4) ^ 2) t := by
  have htIcc : t ∈ Icc 0 Tmax := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hrpos : 0 < (z t).1 := by
    have h1 := globalSol_r_ge_one hg hzd hz0 hs t htIcc
    linarith
  have hJder := hasDerivAt_snd_of_globalSol hzd ht
  have hrder := globalSol_r_deriv hg hzd hz0 hs ht
  have hnum := (hJder.pow 2).sub_const (b * (9 / 2))
  have hden := hrder.pow 4
  have hdiv := hnum.div hden (pow_ne_zero 4 (ne_of_gt hrpos))
  convert hdiv using 1
  · ext a
    simp [Zinv]
  · simp only [Pi.pow_apply]
    field_simp [ne_of_gt hrpos]
    ring

lemma Zinv_deriv_nonpos {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s T : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R)
    (hTmem : T ∈ Icc 0 Tmax) (hTr : (z T).1 = R)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (Zinv z) t ≤ 0 := by
  have htIooTmax : t ∈ Ioo 0 Tmax := ⟨ht.1, lt_of_lt_of_le ht.2 hTmem.2⟩
  have htIcc : t ∈ Icc 0 Tmax := ⟨le_of_lt htIooTmax.1, le_of_lt htIooTmax.2⟩
  have hr1 := globalSol_r_ge_one hg hzd hz0 hs t htIcc
  have hrpos : 0 < (z t).1 := by linarith
  have hrle : (z t).1 ≤ R := by
    have hmono := globalSol_r_monotone hg hzd hz0 hs
    have h := hmono htIcc hTmem (le_of_lt ht.2)
    change (z t).1 ≤ (z T).1 at h
    rwa [hTr] at h
  have hRclamp : clampIcc 1 R (z t).1 = (z t).1 :=
    clampIcc_eq_of_mem ⟨by linarith, hrle⟩
  have hJmem : (z t).2 ∈ Jbox := globalSol_J_mem_Jbox hg hzd hz0 hs t htIcc
  have hHmem : Hfun g t ∈ Hbox := Hfun_bounds hg ht.1.le
  let J : ℝ := (z t).2
  let H : ℝ := Hfun g t
  let r : ℝ := (z t).1
  let u : ℝ := uSmall J H
  let Jdot : ℝ := (globalVec g t (z t)).2
  have hJpos : 0 < J := by
    have h1 : jOne ≤ J := by simpa [J, Jbox] using hJmem.1
    exact lt_of_lt_of_le jOne_pos h1
  have hUpos : 0 < u := by
    have h1 := uSmall_bounds_ext hJmem hHmem
    exact lt_trans (by norm_num) h1.1
  have hJclamp : clampIcc jOne jHi (z t).2 = J := by
    simpa [J] using clampIcc_eq_of_mem hJmem
  have hJdot_le : Jdot ≤ 2 * u * (J - u) / r := by
    change (globalVec g t (z t)).2 ≤ 2 * u * (J - u) / r
    rw [globalVec_snd, hJclamp, hRclamp]
    simp only [u, r, H]
    exact min_le_left (2 * uSmall J (Hfun g t) *
      (J - uSmall J (Hfun g t)) / (z t).1) (capTerm (z t))
  have hrad : 0 ≤ J ^ 2 - 4 * A * b * H := by
    have h := radicand_nonneg_of_box hJmem.1 hHmem.2
    simpa [J, H] using h
  have hJu_eq : J * u = A * u ^ 2 + b * H := by
    have hq := smallRoot_satisfies_quadratic J H hrad
    have hq' : A * u ^ 2 - J * u + b * H = 0 := by simpa [u] using hq
    linarith
  have hbH : b * (9 / 2) ≤ b * H :=
    mul_le_mul_of_nonneg_left hHmem.1 (le_of_lt b_pos)
  have hAu2 : 0 ≤ A * u ^ 2 := mul_nonneg A_nonneg (sq_nonneg u)
  have hJu_ge : b * (9 / 2) ≤ J * u := by
    nlinarith [hJu_eq, hbH, hAu2]
  have hJJ : J * Jdot ≤ J * (2 * u * (J - u) / r) :=
    mul_le_mul_of_nonneg_left hJdot_le (le_of_lt hJpos)
  have hstep := mul_le_mul_of_nonneg_left hJJ (by positivity : (0 : ℝ) ≤ 2 * r ^ 4)
  have hnum_bound : 2 * J * Jdot * r ^ 4 ≤ 4 * J * u * (J - u) * r ^ 3 := by
    calc
      2 * J * Jdot * r ^ 4 = (2 * r ^ 4) * (J * Jdot) := by ring
      _ ≤ (2 * r ^ 4) * (J * (2 * u * (J - u) / r)) := hstep
      _ = 4 * J * u * (J - u) * r ^ 3 := by
        field_simp [ne_of_gt hrpos]
        ring
  have hnum_le : 2 * J * Jdot * r ^ 4 -
      (J ^ 2 - b * (9 / 2)) * (4 * r ^ 3 * u) ≤ 0 := by
    have hfac : 0 ≤ 4 * r ^ 3 * u := by positivity
    have hc : b * (9 / 2) - J * u ≤ 0 := by linarith [hJu_ge]
    calc
      2 * J * Jdot * r ^ 4 - (J ^ 2 - b * (9 / 2)) * (4 * r ^ 3 * u)
          ≤ 4 * J * u * (J - u) * r ^ 3 -
              (J ^ 2 - b * (9 / 2)) * (4 * r ^ 3 * u) := by linarith [hnum_bound]
      _ = 4 * r ^ 3 * u * (b * (9 / 2) - J * u) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfac hc
  have hZder := Zinv_hasDerivAt hg hzd hz0 hs htIooTmax
  rw [hZder.deriv]
  apply div_nonpos_of_nonpos_of_nonneg
  · simpa [J, H, r, u, Jdot] using hnum_le
  · positivity

lemma Zinv_zero_le {z : ℝ → ℝ × ℝ} {s : ℝ}
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R) :
    Zinv z 0 ≤ 1206 / 245 := by
  have hZ : Zinv z 0 = ((jUp s) ^ 2 - b * (9 / 2)) / s ^ 4 := by
    simp [Zinv, hz0]
  have hs4pos : (0 : ℝ) < s ^ 4 := by
    have hs0 : 0 < s := by linarith [hs.1]
    positivity
  rw [hZ, div_le_iff₀ hs4pos]
  have hJle : jUp s ≤ jUp R := by
    have hRmem : R ∈ Icc (1 : ℝ) R := ⟨by norm_num [R], le_rfl⟩
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact le_of_lt (jUp_strictMonoOn hs hRmem hlt)
    · rw [heq]
  have hJnonneg : 0 ≤ jUp s :=
    le_trans (show (0 : ℝ) ≤ jOne from by norm_num [jOne]) (jUp_ge_jOne hs)
  have hsqle : (jUp s) ^ 2 ≤ (jUp R) ^ 2 :=
    pow_le_pow_left₀ hJnonneg hJle 2
  have hjRsq : (jUp R) ^ 2 = 1521 / 245 := by
    rw [jUp_at_R]
    simpa [j_at_R] using j_at_R_sq
  have hsq : (jUp s) ^ 2 ≤ 1521 / 245 := by
    have h := hsqle
    rwa [hjRsq] at h
  have hc : b * (9 / 2) = (9 / 7 : ℝ) := by norm_num [b]
  have hconst : (1521 / 245 : ℝ) - 9 / 7 = 1206 / 245 := by norm_num
  have hnum_le : (jUp s) ^ 2 - b * (9 / 2) ≤ 1206 / 245 := by
    rw [hc]
    linarith [hsq, hconst]
  have hs4ge : (1 : ℝ) ≤ s ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hs.1 4
    simpa using h
  have hmul : (1206 / 245 : ℝ) ≤ (1206 / 245) * s ^ 4 := by
    nlinarith [hs4ge]
  linarith [hnum_le, hmul]

lemma Zinv_antitone {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s T : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R)
    (hTmem : T ∈ Icc 0 Tmax) (hTr : (z T).1 = R) :
    AntitoneOn (Zinv z) (Icc 0 T) := by
  have hzcont := continuousOn_of_globalSol hzd
  have hsub : Icc 0 T ⊆ Icc 0 Tmax := fun x hx => ⟨hx.1, le_trans hx.2 hTmem.2⟩
  have hrcont : ContinuousOn (fun t => (z t).1) (Icc 0 T) :=
    hzcont.fst.mono hsub
  have hJcont : ContinuousOn (fun t => (z t).2) (Icc 0 T) :=
    hzcont.snd.mono hsub
  have hnum : ContinuousOn (fun t => (z t).2 ^ 2 - b * (9 / 2)) (Icc 0 T) :=
    (hJcont.pow 2).sub continuousOn_const
  have hden : ContinuousOn (fun t => (z t).1 ^ 4) (Icc 0 T) := hrcont.pow 4
  have hrne : ∀ t ∈ Icc 0 T, (z t).1 ^ 4 ≠ 0 := by
    intro t ht
    have h1 := globalSol_r_ge_one hg hzd hz0 hs t (hsub ht)
    have hpos : 0 < (z t).1 := by linarith
    exact pow_ne_zero 4 (ne_of_gt hpos)
  have hZcont : ContinuousOn (Zinv z) (Icc 0 T) := by
    have h := hnum.div hden hrne
    exact h.congr (g := Zinv z) (fun t _ => by simp [Zinv])
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) T) hZcont
    (f' := fun t => (2 * (z t).2 * (globalVec g t (z t)).2 * (z t).1 ^ 4 -
      ((z t).2 ^ 2 - b * (9 / 2)) *
        (4 * (z t).1 ^ 3 * uSmall (z t).2 (Hfun g t))) / ((z t).1 ^ 4) ^ 2)
  · intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Ioo 0 Tmax := ⟨ht.1, lt_of_lt_of_le ht.2 hTmem.2⟩
    exact (Zinv_hasDerivAt hg hzd hz0 hs ht').hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Ioo 0 Tmax := ⟨ht.1, lt_of_lt_of_le ht.2 hTmem.2⟩
    have hder := Zinv_hasDerivAt hg hzd hz0 hs ht'
    rw [← hder.deriv]
    exact Zinv_deriv_nonpos hg hzd hz0 hs hTmem hTr ht

lemma globalSol_J_lt_cSplit {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s T : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R)
    (hTmem : T ∈ Icc 0 Tmax) (hTr : (z T).1 = R) :
    ∀ t ∈ Icc 0 T, (z t).2 < cSplit := by
  intro t ht
  have hanti := Zinv_antitone hg hzd hz0 hs hTmem hTr
  have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hTmem.1⟩
  have hZle : Zinv z t ≤ Zinv z 0 := hanti h0mem ht ht.1
  have hZ0 : Zinv z 0 ≤ 1206 / 245 := Zinv_zero_le hz0 hs
  have hZt : Zinv z t ≤ 1206 / 245 := le_trans hZle hZ0
  have hsub : Icc 0 T ⊆ Icc 0 Tmax := fun x hx => ⟨hx.1, le_trans hx.2 hTmem.2⟩
  have hr1 := globalSol_r_ge_one hg hzd hz0 hs t (hsub ht)
  have hrpos : 0 < (z t).1 := by linarith
  have hrpowpos : 0 < (z t).1 ^ 4 := by positivity
  rw [Zinv, div_le_iff₀ hrpowpos] at hZt
  have hrle : (z t).1 ≤ R := by
    have hmono := globalSol_r_monotone hg hzd hz0 hs
    have h := hmono (hsub ht) hTmem ht.2
    change (z t).1 ≤ (z T).1 at h
    rwa [hTr] at h
  have hr4le : (z t).1 ^ 4 ≤ R ^ 4 :=
    pow_le_pow_left₀ (le_of_lt hrpos) hrle 4
  have hbound : (z t).2 ^ 2 < cSplit ^ 2 := by
    have hmul : (1206 / 245) * (z t).1 ^ 4 ≤ (1206 / 245) * R ^ 4 := by
      gcongr
    have hconst : b * (9 / 2) + (1206 / 245) * R ^ 4 < cSplit ^ 2 := by
      norm_num [R, b, cSplit]
    linarith [hZt, hmul, hconst]
  have hJpos : 0 < (z t).2 := by
    have hge := globalSol_J_ge_jOne hg hzd hz0 hs t (hsub ht)
    exact lt_of_lt_of_le jOne_pos hge
  by_contra h
  push_neg at h
  have hcs : 0 < cSplit := by norm_num [cSplit]
  have hprod : 0 ≤ ((z t).2 - cSplit) * ((z t).2 + cSplit) :=
    mul_nonneg (by linarith) (by linarith)
  have hsq : (z t).2 ^ 2 - cSplit ^ 2 =
      ((z t).2 - cSplit) * ((z t).2 + cSplit) := by ring
  nlinarith [hbound, hprod, hsq]

/-- 真实（未截断）的波后向量场 `(u, 2u(J-u)/r)`。 -/
def odeVec (g : ℝ → ℝ) (τ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let u := uSmall z.2 (Hfun g τ)
  (u, 2 * u * (z.2 - u) / z.1)

/-- 首次到达出口 `r=R` 的解。
`x` 在 `[0,T]` 外按常值延拓，从而作为 `ℝ→ℝ×ℝ` 的函数唯一确定。 -/
structure FirstExitSolution (g : ℝ → ℝ) (s T : ℝ) (x : ℝ → ℝ × ℝ) : Prop where
  T_nonneg : 0 ≤ T
  initial : x 0 = (s, jUp s)
  r_exit : (x T).1 = R
  r_before : ∀ τ, 0 ≤ τ → τ < T → (x τ).1 < R
  r_range : ∀ τ ∈ Icc 0 T, 1 ≤ (x τ).1 ∧ (x τ).1 ≤ R
  J_range : ∀ τ ∈ Icc 0 T, (x τ).2 ∈ Jbox
  continuous : ContinuousOn x (Icc 0 T)
  ode : ∀ τ ∈ Ioo 0 T, HasDerivAt x (odeVec g τ (x τ)) τ
  ode_zero : 0 < T → HasDerivWithinAt x (odeVec g 0 (x 0)) (Ici 0) 0
  after_exit : ∀ τ, T ≤ τ → x τ = x T
  before_start : ∀ τ, τ ≤ 0 → x τ = x 0

lemma globalVec_eq_odeVec {g : ℝ → ℝ} (hg : HeatBudget g) {τ : ℝ} {z : ℝ × ℝ}
    (hτ : τ ∈ Icc 0 Tmax) (hr : z.1 ∈ Rbox) (hJ : z.2 ∈ Jbox)
    (hJc : z.2 ≤ cSplit) :
    globalVec g τ z = odeVec g τ z := by
  have hH : Hfun g τ ∈ Hbox := Hfun_bounds hg hτ.1
  have hub := uSmall_bounds_ext hJ hH
  have hUpos : 0 < uSmall z.2 (Hfun g τ) := lt_trans (by norm_num) hub.1
  have hUle : uSmall z.2 (Hfun g τ) < 2 := hub.2
  have hr1 : 1 ≤ z.1 := hr.1
  have hrpos : 0 < z.1 := by linarith
  have hRclamp : clampIcc 1 R z.1 = z.1 := clampIcc_eq_of_mem hr
  have hJclamp : clampIcc jOne jHi z.2 = z.2 := clampIcc_eq_of_mem hJ
  have hJpos : 0 < z.2 := lt_of_lt_of_le jOne_pos hJ.1
  have hJge : (33 / 14 : ℝ) ≤ z.2 := by simpa [jOne] using hJ.1
  have hWnonneg : 0 ≤ z.2 - uSmall z.2 (Hfun g τ) := by nlinarith [hJge, hUle]
  let U : ℝ := uSmall z.2 (Hfun g τ)
  have hGle : 2 * U * (z.2 - U) / z.1 ≤ 23 := by
    rw [div_le_iff₀ hrpos]
    have h2U : 2 * U ≤ 4 := by
      have : U < 2 := hUle
      linarith
    have hWle : z.2 - U ≤ cSplit := by linarith [hUpos, hJc]
    have hnum : 2 * U * (z.2 - U) ≤ 2 * 2 * cSplit := by
      calc
        2 * U * (z.2 - U) = (2 * U) * (z.2 - U) := by ring
        _ ≤ 4 * (z.2 - U) := mul_le_mul_of_nonneg_right h2U hWnonneg
        _ ≤ 4 * cSplit := mul_le_mul_of_nonneg_left hWle (by norm_num)
        _ = 2 * 2 * cSplit := by ring
    have hcs : cSplit = (73 / 20 : ℝ) := by norm_num [cSplit]
    nlinarith [hnum, hr1, hcs]
  have hcap : 23 ≤ capTerm z := by
    have hdiff : (1 / 20 : ℝ) ≤ jHi - z.2 := by
      have hjHi : jHi - cSplit = 1 / 20 := by norm_num [jHi, cSplit]
      linarith
    have hscaled : 23 ≤ 460 * (jHi - z.2) := by nlinarith
    have hrew : capTerm z = max 0 (460 * (jHi - z.2)) := by
      simp [capTerm, hJclamp]
    rw [hrew]
    exact le_trans hscaled (le_max_right 0 _)
  apply Prod.ext
  · change uSmall (clampIcc jOne jHi z.2) (Hfun g τ) = uSmall z.2 (Hfun g τ)
    rw [hJclamp]
  · rw [globalVec_snd, hJclamp, hRclamp]
    change min (2 * uSmall z.2 (Hfun g τ) *
      (z.2 - uSmall z.2 (Hfun g τ)) / z.1) (capTerm z) =
      2 * uSmall z.2 (Hfun g τ) * (z.2 - uSmall z.2 (Hfun g τ)) / z.1
    exact min_eq_left (le_trans hGle hcap)

lemma globalSol_real_ode {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s T : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R)
    (hTmem : T ∈ Icc 0 Tmax) (hTr : (z T).1 = R)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt z (odeVec g t (z t)) t := by
  have htIoo : t ∈ Ioo 0 Tmax := ⟨ht.1, lt_of_lt_of_le ht.2 hTmem.2⟩
  have htIcc : t ∈ Icc 0 Tmax := ⟨le_of_lt htIoo.1, le_of_lt htIoo.2⟩
  have hJlt := globalSol_J_lt_cSplit hg hzd hz0 hs hTmem hTr t
    ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hJmem := globalSol_J_mem_Jbox hg hzd hz0 hs t htIcc
  have hrge := globalSol_r_ge_one hg hzd hz0 hs t htIcc
  have hrle : (z t).1 ≤ R := by
    have hmono := globalSol_r_monotone hg hzd hz0 hs
    have h := hmono htIcc hTmem (le_of_lt ht.2)
    change (z t).1 ≤ (z T).1 at h
    rwa [hTr] at h
  have hRbox : (z t).1 ∈ Rbox := ⟨hrge, hrle⟩
  have hvec := globalVec_eq_odeVec hg htIcc hRbox hJmem (le_of_lt hJlt)
  have hder := derivAt_of_globalSol hzd htIoo
  rwa [hvec] at hder

lemma Icc_mem_nhdsWithin_Ici_zero {T : ℝ} (hT : 0 < T) :
    Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici 0] 0 := by
  have hIicNhd : Set.Iic T ∈ 𝓝 (0 : ℝ) :=
    mem_of_superset (Iio_mem_nhds hT) (fun x hx =>
      show x ∈ Set.Iic T from le_of_lt (show x < T from hx))
  have hIicWithin : Set.Iic T ∈ 𝓝[Set.Ici 0] 0 := nhdsWithin_le_nhds hIicNhd
  have hIci : Set.Ici (0 : ℝ) ∈ 𝓝[Set.Ici 0] 0 := self_mem_nhdsWithin
  have h : Set.Ici (0 : ℝ) ∩ Set.Iic T ∈ 𝓝[Set.Ici 0] 0 :=
    inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) hIicNhd
  have hIccEq : Set.Icc (0 : ℝ) T = Set.Ici 0 ∩ Set.Iic T := by
    ext x
    simp [Set.mem_Icc, Set.mem_Ici, Set.mem_Iic]
  rw [hIccEq]
  exact h

lemma globalSol_ode_zero {g : ℝ → ℝ} (hg : HeatBudget g) {z : ℝ → ℝ × ℝ} {s T : ℝ}
    (hzd : ∀ τ ∈ Icc 0 Tmax,
      HasDerivWithinAt z (globalVec g τ (z τ)) (Icc 0 Tmax) τ)
    (hz0 : z 0 = (s, jUp s)) (hs : s ∈ Icc (1 : ℝ) R)
    (hTmem : T ∈ Icc 0 Tmax) (hTr : (z T).1 = R) (hTpos : 0 < T) :
    HasDerivWithinAt z (odeVec g 0 (z 0)) (Ici 0) 0 := by
  have h0IccTmax : (0 : ℝ) ∈ Icc 0 Tmax := ⟨le_rfl, le_of_lt Tmax_pos⟩
  have h0IccT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, le_of_lt hTpos⟩
  have hJlt := globalSol_J_lt_cSplit hg hzd hz0 hs hTmem hTr 0 h0IccT
  have hJmem := globalSol_J_mem_Jbox hg hzd hz0 hs 0 h0IccTmax
  have hRbox : (z 0).1 ∈ Rbox := by
    rw [hz0]
    exact hs
  have hvec0 := globalVec_eq_odeVec hg h0IccTmax hRbox hJmem (le_of_lt hJlt)
  have hder0 := hzd 0 h0IccTmax
  rw [hvec0] at hder0
  exact hder0.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_zero Tmax_pos)

theorem exists_firstExitSolution {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    ∃ T x, FirstExitSolution g s T x := by
  obtain ⟨z, hz0, hzd⟩ := exists_global_solution hs hg
  obtain ⟨T, hTmem, hTr, hbefore, hrle⟩ := exists_first_exit hg hzd hz0 hs
  let x : ℝ → ℝ × ℝ := fun τ => if T ≤ τ then z T else if τ ≤ 0 then z 0 else z τ
  have hx_on : ∀ τ ∈ Icc 0 T, x τ = z τ := by
    intro τ hτ
    unfold x
    by_cases hT : T ≤ τ
    · have hτT : τ = T := le_antisymm hτ.2 hT
      rw [if_pos hT, hτT]
    · rw [if_neg hT]
      by_cases h0 : τ ≤ 0
      · have hτ0 : τ = 0 := le_antisymm h0 hτ.1
        rw [if_pos h0, hτ0]
      · rw [if_neg h0]
  have hx0 : x 0 = z 0 := by
    unfold x
    by_cases hT : T ≤ 0
    · have hTeq : T = 0 := le_antisymm hT hTmem.1
      rw [if_pos hT, hTeq]
    · rw [if_neg hT, if_pos le_rfl]
  have hxcont : ContinuousOn x (Icc 0 T) := by
    have hzTcont : ContinuousOn z (Icc 0 T) :=
      (continuousOn_of_globalSol hzd).mono
        (fun t ht => ⟨ht.1, le_trans ht.2 hTmem.2⟩)
    exact hzTcont.congr hx_on
  have hx_after : ∀ τ, T ≤ τ → x τ = x T := by
    intro τ hτ
    have hxT : x T = z T := by
      unfold x
      rw [if_pos le_rfl]
    have hxτ : x τ = z T := by
      unfold x
      rw [if_pos hτ]
    rw [hxT, hxτ]
  have hx_before : ∀ τ, τ ≤ 0 → x τ = x 0 := by
    intro τ hτ
    rw [hx0]
    unfold x
    by_cases hT : T ≤ τ
    · have hTeq : T = 0 := le_antisymm (le_trans hT hτ) hTmem.1
      rw [if_pos hT, hTeq]
    · rw [if_neg hT, if_pos hτ]
  have hode : ∀ τ ∈ Ioo 0 T, HasDerivAt x (odeVec g τ (x τ)) τ := by
    intro τ hτ
    have hxz : x =ᶠ[𝓝 τ] z := by
      have hmem : Set.Ioo 0 T ∈ 𝓝 τ := Ioo_mem_nhds hτ.1 hτ.2
      filter_upwards [hmem] with u hu
      exact hx_on u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have hder := globalSol_real_ode hg hzd hz0 hs hTmem hTr hτ
    have hxτ : x τ = z τ := hx_on τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
    have hder' : HasDerivAt z (odeVec g τ (x τ)) τ :=
      hder.congr_deriv (by rw [hxτ])
    exact hder'.congr_of_eventuallyEq hxz
  have hode0 : 0 < T → HasDerivWithinAt x (odeVec g 0 (x 0)) (Ici 0) 0 := by
    intro hTpos
    have hder0 := globalSol_ode_zero hg hzd hz0 hs hTmem hTr hTpos
    have hmem : Set.Icc 0 T ∈ 𝓝[Set.Ici 0] 0 :=
      Icc_mem_nhdsWithin_Ici_zero hTpos
    have hev : x =ᶠ[𝓝[Set.Ici 0] 0] z := by
      filter_upwards [hmem] with u hu
      exact hx_on u hu
    have hder0' : HasDerivWithinAt z (odeVec g 0 (x 0)) (Ici 0) 0 :=
      hder0.congr_deriv (by rw [hx0])
    exact hder0'.congr_of_eventuallyEq hev hx0
  refine ⟨T, x, ?_⟩
  exact
    { T_nonneg := hTmem.1
      initial := by rw [hx0, hz0]
      r_exit := by
        have hxT : x T = z T := hx_on T ⟨hTmem.1, le_rfl⟩
        rw [hxT, hTr]
      r_before := by
        intro τ hτ0 hτT
        have hxτ : x τ = z τ := hx_on τ ⟨hτ0, le_of_lt hτT⟩
        rw [hxτ]
        exact hbefore τ hτ0 hτT
      r_range := by
        intro τ hτ
        have hxτ : x τ = z τ := hx_on τ hτ
        constructor
        · rw [hxτ]
          exact globalSol_r_ge_one hg hzd hz0 hs τ
            ⟨hτ.1, le_trans hτ.2 hTmem.2⟩
        · rw [hxτ]
          exact hrle τ hτ
      J_range := by
        intro τ hτ
        have hxτ : x τ = z τ := hx_on τ hτ
        rw [hxτ]
        exact globalSol_J_mem_Jbox hg hzd hz0 hs τ
          ⟨hτ.1, le_trans hτ.2 hTmem.2⟩
      continuous := hxcont
      ode := hode
      ode_zero := hode0
      after_exit := hx_after
      before_start := hx_before }

lemma odeVec_fst (g : ℝ → ℝ) (τ : ℝ) (z : ℝ × ℝ) :
    (odeVec g τ z).1 = uSmall z.2 (Hfun g τ) := rfl

lemma odeVec_snd (g : ℝ → ℝ) (τ : ℝ) (z : ℝ × ℝ) :
    (odeVec g τ z).2 = 2 * uSmall z.2 (Hfun g τ) *
      (z.2 - uSmall z.2 (Hfun g τ)) / z.1 := rfl

lemma odeVec_lipschitzOn {g : ℝ → ℝ} (hg : HeatBudget g) {t : ℝ}
    (ht : t ∈ Icc 0 Tmax) :
    LipschitzOnWith rawLip (odeVec g t) stateBox := by
  let psi : ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (z.1, z.2, Hfun g t)
  have hpsi : LipschitzWith 1 psi := by
    have h1 : LipschitzWith 1 (fun z : ℝ × ℝ => z.1) := LipschitzWith.prod_fst
    have h2 : LipschitzWith 1 (fun z : ℝ × ℝ => z.2) := LipschitzWith.prod_snd
    have h3 : LipschitzWith 1 (fun _ : ℝ × ℝ => Hfun g t) :=
      (LipschitzWith.const (Hfun g t)).weaken (by norm_num)
    change LipschitzWith 1 (fun z : ℝ × ℝ => (z.1, z.2, Hfun g t))
    exact h1.prodMk (h2.prodMk h3)
  have hpsiOn : LipschitzOnWith 1 psi stateBox :=
    hpsi.lipschitzOnWith.mono (subset_univ stateBox)
  have hmaps : MapsTo psi stateBox box3 := by
    intro z hz
    exact ⟨hz.1, hz.2, Hfun_bounds hg ht.1⟩
  have hcomp := rawLip_spec.comp hpsiOn hmaps
  have hfun : (rawVec3 ∘ psi) = odeVec g t := by
    funext z
    rfl
  rw [hfun] at hcomp
  simpa using hcomp

lemma FirstExitSolution.T_le_Tmax {g : ℝ → ℝ} {s T : ℝ} {x : ℝ → ℝ × ℝ}
    (hg : HeatBudget g) (h : FirstExitSolution g s T x) : T ≤ Tmax := by
  by_cases hTzero : T = 0
  · rw [hTzero]
    exact le_of_lt Tmax_pos
  · have hTpos : 0 < T := lt_of_le_of_ne h.T_nonneg (Ne.symm hTzero)
    have hfst : ∀ τ ∈ Ioo 0 T,
        HasDerivAt (fun u => (x u).1) (uSmall (x τ).2 (Hfun g τ)) τ := by
      intro τ hτ
      have hx := h.ode τ hτ
      have hder : HasDerivAt (fun u => (x u).1) (odeVec g τ (x τ)).1 τ := by
        simpa using hx.hasFDerivAt.fst.hasDerivAt
      rw [odeVec_fst] at hder
      exact hder
    have hdiff : DifferentiableOn ℝ (fun τ => (x τ).1) (interior (Icc 0 T)) := by
      intro τ hτ
      rw [interior_Icc] at hτ
      exact (hfst τ hτ).differentiableAt.differentiableWithinAt
    have hge : ∀ τ ∈ interior (Icc 0 T),
        (1 / 3 : ℝ) ≤ deriv (fun u => (x u).1) τ := by
      intro τ hτ
      rw [interior_Icc] at hτ
      rw [(hfst τ hτ).deriv]
      have hJ := h.J_range τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
      have hH := Hfun_bounds hg (le_of_lt hτ.1)
      exact le_of_lt (uSmall_bounds_ext hJ hH).1
    have hmain := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv
      h.continuous.fst hdiff hge
    have hslope := hmain 0 ⟨le_rfl, le_of_lt hTpos⟩ T ⟨le_of_lt hTpos, le_rfl⟩
      (le_of_lt hTpos)
    have h0 : (x 0).1 = s := by rw [h.initial]
    have hs1 : 1 ≤ s := by
      have hle := (h.r_range 0 ⟨le_rfl, le_of_lt hTpos⟩).1
      rwa [h0] at hle
    rw [h0, h.r_exit] at hslope
    have hT3 : T / 3 ≤ R - s := by linarith
    have hR1 : R - 1 = (1 / 4 : ℝ) := by norm_num [R]
    have hTmax : Tmax = (3 / 4 : ℝ) := by norm_num [Tmax]
    nlinarith [hT3, hs1, hR1, hTmax]

theorem FirstExitSolution.eq {g : ℝ → ℝ} {s T1 T2 : ℝ} {x1 x2 : ℝ → ℝ × ℝ}
    (hg : HeatBudget g) (h1 : FirstExitSolution g s T1 x1)
    (h2 : FirstExitSolution g s T2 x2) :
    T1 = T2 ∧ x1 = x2 := by
  have hT1le := FirstExitSolution.T_le_Tmax hg h1
  have hT2le := FirstExitSolution.T_le_Tmax hg h2
  let m : ℝ := min T1 T2
  have hmT1 : m ≤ T1 := min_le_left _ _
  have hmT2 : m ≤ T2 := min_le_right _ _
  have hcont1 : ContinuousOn x1 (Icc 0 m) :=
    h1.continuous.mono (fun t ht => ⟨ht.1, le_trans ht.2 hmT1⟩)
  have hcont2 : ContinuousOn x2 (Icc 0 m) :=
    h2.continuous.mono (fun t ht => ⟨ht.1, le_trans ht.2 hmT2⟩)
  have hmem1 : ∀ t ∈ Ico 0 m, x1 t ∈ stateBox := by
    intro t ht
    have htIcc1 : t ∈ Icc 0 T1 := ⟨ht.1, le_of_lt (lt_of_lt_of_le ht.2 hmT1)⟩
    exact ⟨h1.r_range t htIcc1, h1.J_range t htIcc1⟩
  have hmem2 : ∀ t ∈ Ico 0 m, x2 t ∈ stateBox := by
    intro t ht
    have htIcc2 : t ∈ Icc 0 T2 := ⟨ht.1, le_of_lt (lt_of_lt_of_le ht.2 hmT2)⟩
    exact ⟨h2.r_range t htIcc2, h2.J_range t htIcc2⟩
  have hder1 : ∀ t ∈ Ico 0 m,
      HasDerivWithinAt x1 (odeVec g t (x1 t)) (Ici t) t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      have hT1pos : 0 < T1 := lt_of_lt_of_le ht.2 hmT1
      exact h1.ode_zero hT1pos
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have htT1 : t < T1 := lt_of_lt_of_le ht.2 hmT1
      exact (h1.ode t ⟨htpos, htT1⟩).hasDerivWithinAt
  have hder2 : ∀ t ∈ Ico 0 m,
      HasDerivWithinAt x2 (odeVec g t (x2 t)) (Ici t) t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      have hT2pos : 0 < T2 := lt_of_lt_of_le ht.2 hmT2
      exact h2.ode_zero hT2pos
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have htT2 : t < T2 := lt_of_lt_of_le ht.2 hmT2
      exact (h2.ode t ⟨htpos, htT2⟩).hasDerivWithinAt
  have hv : ∀ t ∈ Ico 0 m, LipschitzOnWith rawLip (odeVec g t) stateBox := by
    intro t ht
    have htTmax : t ≤ Tmax :=
      le_trans (le_of_lt (lt_of_lt_of_le ht.2 hmT1)) hT1le
    exact odeVec_lipschitzOn hg ⟨ht.1, htTmax⟩
  have heq : EqOn x1 x2 (Icc 0 m) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun t z => odeVec g t z)
      (s := fun _ => stateBox) (K := rawLip) hv hcont1 hder1 hmem1
      hcont2 hder2 hmem2 (by rw [h1.initial, h2.initial])
  have hle12 : T1 ≤ T2 := by
    by_contra hnot
    push_neg at hnot
    have hm_eq : m = T2 := min_eq_right (le_of_lt hnot)
    have hxEq : x1 T2 = x2 T2 := heq ⟨h2.T_nonneg, le_of_eq hm_eq.symm⟩
    have hr : (x1 T2).1 = (x2 T2).1 := congrArg (fun z : ℝ × ℝ => z.1) hxEq
    have hlt := h1.r_before T2 h2.T_nonneg hnot
    rw [hr, h2.r_exit] at hlt
    exact lt_irrefl R hlt
  have hle21 : T2 ≤ T1 := by
    by_contra hnot
    push_neg at hnot
    have hm_eq : m = T1 := min_eq_left (le_of_lt hnot)
    have hxEq : x1 T1 = x2 T1 := heq ⟨h1.T_nonneg, le_of_eq hm_eq.symm⟩
    have hr : (x1 T1).1 = (x2 T1).1 := congrArg (fun z : ℝ × ℝ => z.1) hxEq
    have hlt := h2.r_before T1 h1.T_nonneg hnot
    rw [← hr, h1.r_exit] at hlt
    exact lt_irrefl R hlt
  have hT : T1 = T2 := le_antisymm hle12 hle21
  have hm_eq : m = T1 := min_eq_left (le_of_eq hT)
  have heq' : EqOn x1 x2 (Icc 0 T1) := by
    simpa [hm_eq] using heq
  have hx : x1 = x2 := by
    funext τ
    by_cases hτ0 : τ ≤ 0
    · rw [h1.before_start τ hτ0, h2.before_start τ hτ0, h1.initial, h2.initial]
    · by_cases hτT : T1 ≤ τ
      · have hT2le : T2 ≤ τ := by rw [← hT]; exact hτT
        rw [h1.after_exit τ hτT, h2.after_exit τ hT2le, ← hT]
        exact heq' ⟨h1.T_nonneg, le_rfl⟩
      · exact heq' ⟨le_of_lt (lt_of_not_ge hτ0), le_of_lt (lt_of_not_ge hτT)⟩
  exact ⟨hT, hx⟩

lemma FirstExitSolution.T_div_three_le {g : ℝ → ℝ} {s T : ℝ} {x : ℝ → ℝ × ℝ}
    (hg : HeatBudget g) (h : FirstExitSolution g s T x) :
    T / 3 ≤ R - s := by
  have hfst : ∀ τ ∈ Ioo 0 T,
      HasDerivAt (fun u => (x u).1) (uSmall (x τ).2 (Hfun g τ)) τ := by
    intro τ hτ
    have hx := h.ode τ hτ
    have hder : HasDerivAt (fun u => (x u).1) (odeVec g τ (x τ)).1 τ := by
      simpa using hx.hasFDerivAt.fst.hasDerivAt
    rw [odeVec_fst] at hder
    exact hder
  have hdiff : DifferentiableOn ℝ (fun τ => (x τ).1) (interior (Icc 0 T)) := by
    intro τ hτ
    rw [interior_Icc] at hτ
    exact (hfst τ hτ).differentiableAt.differentiableWithinAt
  have hge : ∀ τ ∈ interior (Icc 0 T),
      (1 / 3 : ℝ) ≤ deriv (fun u => (x u).1) τ := by
    intro τ hτ
    rw [interior_Icc] at hτ
    rw [(hfst τ hτ).deriv]
    have hJ := h.J_range τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
    have hH := Hfun_bounds hg (le_of_lt hτ.1)
    exact le_of_lt (uSmall_bounds_ext hJ hH).1
  have hmain := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv
    h.continuous.fst hdiff hge
  have hslope := hmain 0 ⟨le_rfl, h.T_nonneg⟩ T ⟨h.T_nonneg, le_rfl⟩ h.T_nonneg
  have h0 : (x 0).1 = s := by rw [h.initial]
  rw [h0, h.r_exit] at hslope
  linarith

lemma FirstExitSolution.T_pos_of_lt {g : ℝ → ℝ} {s T : ℝ} {x : ℝ → ℝ × ℝ}
    (h : FirstExitSolution g s T x) (hsR : s < R) : 0 < T := by
  rcases lt_or_eq_of_le h.T_nonneg with hpos | hzero
  · exact hpos
  · exfalso
    have hTeq : T = 0 := hzero.symm
    have hr := h.r_exit
    rw [hTeq, h.initial] at hr
    have hs_eq : s = R := by simpa using hr
    linarith

lemma FirstExitSolution.T_eq_zero_iff {g : ℝ → ℝ} {s T : ℝ} {x : ℝ → ℝ × ℝ}
    (hg : HeatBudget g) (h : FirstExitSolution g s T x) : T = 0 ↔ s = R := by
  constructor
  · intro hT0
    have hr := h.r_exit
    rw [hT0, h.initial] at hr
    simpa using hr
  · intro hsR
    by_contra hne
    have hTpos : 0 < T := lt_of_le_of_ne h.T_nonneg (Ne.symm hne)
    have hb := FirstExitSolution.T_div_three_le hg h
    rw [hsR] at hb
    have hTle : T ≤ 0 := by linarith
    linarith

theorem global_exit_exists_unique {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    ∃! T : ℝ, ∃! x : ℝ → ℝ × ℝ, FirstExitSolution g s T x := by
  obtain ⟨T, x, h⟩ := exists_firstExitSolution hs hg
  refine ⟨T, ?_, ?_⟩
  · refine ⟨x, h, ?_⟩
    intro x' h'
    exact (FirstExitSolution.eq hg h h').2.symm
  · intro T' hT'
    obtain ⟨x', h', _⟩ := hT'
    exact (FirstExitSolution.eq hg h h').1.symm

theorem global_exit_exists_unique_pair {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    ∃! Tx : ℝ × (ℝ → ℝ × ℝ), FirstExitSolution g s Tx.1 Tx.2 := by
  obtain ⟨T, x, h⟩ := exists_firstExitSolution hs hg
  refine ⟨(T, x), h, ?_⟩
  rintro ⟨T', x'⟩ h'
  have he := FirstExitSolution.eq hg h h'
  exact Prod.ext he.1.symm he.2.symm

noncomputable def exitTime (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ T x, FirstExitSolution g s T x then Classical.choose h else 0

noncomputable def exitState (g : ℝ → ℝ) (s : ℝ) : ℝ → ℝ × ℝ :=
  by
    classical
    exact if h : ∃ T x, FirstExitSolution g s T x then
      Classical.choose (Classical.choose_spec h)
    else fun _ => (s, jUp s)

lemma exitTime_exitState_spec {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    FirstExitSolution g s (exitTime g s) (exitState g s) := by
  have hex : ∃ T x, FirstExitSolution g s T x := exists_firstExitSolution hs hg
  simp only [exitTime, exitState, dif_pos hex]
  exact Classical.choose_spec (Classical.choose_spec hex)

lemma exitTime_pos_of_lt {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) (hsR : s < R) :
    0 < exitTime g s :=
  (exitTime_exitState_spec hs hg).T_pos_of_lt hsR

lemma exitTime_eq_zero_iff {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    exitTime g s = 0 ↔ s = R :=
  (exitTime_exitState_spec hs hg).T_eq_zero_iff hg

lemma exitState_r_before {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ < exitTime g s) :
    (exitState g s τ).1 < R :=
  (exitTime_exitState_spec hs hg).r_before τ hτ0 hτT

lemma exitState_r_exit {g : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) R) (hg : HeatBudget g) :
    (exitState g s (exitTime g s)).1 = R :=
  (exitTime_exitState_spec hs hg).r_exit

end TransonicReaction
