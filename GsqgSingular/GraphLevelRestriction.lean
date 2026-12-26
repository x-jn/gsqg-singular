/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/LevelGraph.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   The vertical truncation, absolute convergence and restriction argument
   here allow the full Green kernel for 1 < α < 2. -/
module

public import GsqgSingular.GraphLevelProfile
public import GsqgSingular.GraphLevelPotential
public import GsqgSingular.GraphKernelStrip

@[expose] public section

/-!
# Restriction of the actual Green convolution to the graph

Only the mass of the kernel over finite vertical slabs is used. This
includes the untruncated operator with its entire horizontal tail.
The value of a primitive on the exceptional line r = 0 is immaterial.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff Interval
open GraphKernel (primitive slab)

variable {α e : ℝ} {p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}
  {K : ℝ → ℝ → ℝ}

/-- Exactly the kernel integrability needed for an infinite horizontal strip. -/
structure StripKernel (K : ℝ → ℝ → ℝ) : Prop where
  measurable : Measurable (Function.uncurry K)
  integral : ∀ A : ℝ, Integrable (Function.uncurry K) (slab A)

theorem full_kernel (ha : 1 < α) (hb : α < 2) (c : ℝ) :
    StripKernel (GraphKernel.potential α c) :=
  ⟨GraphKernel.potential_measurable α c,GraphKernel.potential_integrable_slab ha hb c⟩

theorem cutoff_kernel (ha : 1 < α) (hb : α < 2)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hbound : ∀ v, |ρ v| ≤ 1) (d c : ℝ) :
    StripKernel (GraphKernel.cutoff ρ d α c) :=
  ⟨GraphKernel.cutoff_measurable hρ d α c,
    GraphKernel.cutoff_integrable_slab ha hb hρ hbound d c⟩

theorem Admissible.graphPotential_eq (A : Admissible e I p Z) (K : ℝ → ℝ → ℝ)
    (L t : ℝ) (z : Point) :
    graphPotential K L p (slice Z t) z =
      -(∫ r : ℝ, ∫ y in bands e, p y * primitive K r (separation L (slice Z t) z (r,y))) := by
  unfold graphPotential
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun r => ?_))
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  simp [A.support_bands hy]

/-- A vertical window used only within the Fubini and dominated convergence proofs. -/
def window (K : ℝ → ℝ → ℝ) (A : ℝ) (q : Point) :=
  (Icc (-A) A).indicator (K q.1) q.2

theorem StripKernel.integrable_window (hK : StripKernel K) (A : ℝ) :
    Integrable (window K A) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (-A) A) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hm : IntegrableOn (Function.uncurry K) ((univ : Set ℝ) ×ˢ Icc (-A) A) := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    exact hK.integral A
  refine (hm.integrable_indicator hs).congr (Eventually.of_forall fun q => ?_)
  simp [window,indicator,Function.uncurry]

/-- Measurability of the vertical primitive for the real kernel. -/
theorem StripKernel.measurable_primitive (hK : StripKernel K) :
    Measurable (Function.uncurry (primitive K)) := by
  have h (a b : Point → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun q : Point => ∫ u in Ioc (a q) (b q), K q.1 u) := by
    let F (w : Point × ℝ) := (Ioc (a w.1) (b w.1)).indicator (K w.1.1) w.2
    have hm : Measurable F := by
      have hh : MeasurableSet {w : Point × ℝ | a w.1 < w.2 ∧ w.2 ≤ b w.1} :=
        (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hb.comp measurable_fst))
      exact (hK.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).indicator hh
    have hi := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    simpa only [F,integral_indicator measurableSet_Ioc] using hi
  exact (h (fun _ => 0) Prod.snd measurable_const measurable_snd).sub
    (h Prod.snd (fun _ => 0) measurable_snd measurable_const)

theorem primitive_window {r v A : ℝ} (ha : 0 ≤ A) (hv : |v| ≤ A) :
    primitive (fun r v => window K A (r,v)) r v = primitive K r v := by
  apply intervalIntegral.integral_congr
  intro u hu
  exact indicator_of_mem (uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-A) A from ⟨neg_nonpos.mpr ha,ha⟩)
    (abs_le.mp hv) hu) _

theorem primitive_le_window {r v A : ℝ} (ha : 0 ≤ A) (hv : |v| ≤ A)
    (hr : Integrable (fun u => window K A (r,u))) :
    |primitive K r v| ≤ ∫ u, |window K A (r,u)| := by
  rw [← primitive_window (K := K) (r := r) ha hv,primitive,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  exact setIntegral_le_integral hr.norm (Eventually.of_forall fun _ => norm_nonneg _)

/-- Integrating a vertical slice of the convolution. The term at the
reference height zero cancels by the *total* zero mass of p. -/
theorem vertical_integral {g k : ℝ → ℝ} (hp : Integrable p)
    (hzero : (∫ y, p y) = 0) (hg : Integrable g) (hk : Measurable k) :
    (∫ v, g v * (∫ y, {y | k y < v}.indicator p y)) =
      -(∫ y, p y * (∫ v in (0 : ℝ)..k y, g v)) := by
  let F := fun v y ↦ {z | k y < z}.indicator g v * p y
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hm : MeasurableSet {q : ℝ × ℝ | k q.2 < q.1} :=
      measurableSet_lt (hk.comp measurable_snd) measurable_fst
    refine ((hg.mul_prod hp).indicator hm).congr (Eventually.of_forall fun q ↦ ?_)
    simp only [indicator, mem_ofPred_eq, F, Function.uncurry]
    split <;> simp
  have he (v : ℝ) : g v * (∫ y, {y | k y < v}.indicator p y) = ∫ y, F v y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [indicator, F, mem_ofPred_eq]
    split <;> simp
  simp_rw [he]
  rw [integral_integral_swap hF]
  have he' (y : ℝ) : p y * (∫ v in (0 : ℝ)..k y, g v) =
      p y * tail g 0 - ∫ v, F v y := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hg.integrableOn hg.integrableOn, mul_sub]
    unfold F tail
    rw [integral_mul_const, mul_comm _ (p y)]
    rw [integral_indicator (show MeasurableSet {z : ℝ | k y < z} from measurableSet_Ioi)]
    rfl
  simp_rw [he']
  have hin : Integrable (fun y ↦ ∫ v, F v y) := hF.integral_prod_right
  rw [integral_sub (hp.mul_const (tail g 0)) hin,
    integral_mul_const, hzero, zero_mul, zero_sub, neg_neg]

namespace Admissible

variable (A : Admissible e I p Z)
include A

/-- Location of all displaced labels, on both components. -/
theorem height_bound (hi : UniqueDiffOn ℝ I) {t y : ℝ}
    (ht : t ∈ I) (hy : y ∈ bands e) (x : ℝ) :
    3/4 < |y + Z ((t,x),y)| ∧ |y + Z ((t,x),y)| < 5/4 := by
  rcases hy with hy | hy
  · exact (A.pos_component hi).image ht hy rfl
  · exact (A.neg_component hi).image ht hy rfl

theorem separation_bound (hi : UniqueDiffOn ℝ I) {t : ℝ}
    (ht : t ∈ I) {z q : Point} (hz : z.2 ∈ bands e) (hq : q.2 ∈ bands e) (L : ℝ) :
    |separation L (slice Z t) z q| ≤ 4 := by
  have ha := (A.height_bound hi ht hz z.1).2
  have hb := (A.height_bound hi ht hq (z.1-L*q.1)).2
  change |z.2 - q.2 + Z ((t,z.1),z.2) - Z ((t,z.1-L*q.1),q.2)| ≤ 4
  rw [abs_le]
  constructor <;> linarith [abs_lt.mp ha,abs_lt.mp hb]

/-- A measurable representative for the separation. No measurability of
the graph outside the two bands is required. -/
theorem measurable_separation {t : ℝ} (ht : t ∈ I) (L : ℝ) (z : Point) :
    ∃ g : Point → ℝ, Measurable g ∧
      EqOn g (separation L (slice Z t) z) (univ ×ˢ bands e) := by
  classical
  let S : Set Point := univ ×ˢ bands e
  have hs : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_Icc.union measurableSet_Icc)
  have hc : ContinuousOn (separation L (slice Z t) z) S := by
    have hr : ContinuousOn (fun q : Point => ((t,z.1-L*q.1),q.2)) S := by fun_prop
    exact ((continuousOn_const.sub continuousOn_snd).add continuousOn_const).sub
      (A.smooth.continuousOn.comp hr (fun _ h => ⟨⟨ht,trivial⟩,h.2⟩))
  exact ⟨S.piecewise (separation L (slice Z t) z) (fun _ => 0),
    hc.measurable_piecewise continuousOn_const hs,fun _ hx => piecewise_eq_of_mem _ _ _ hx⟩

/-- Genuine absolute convergence of (nl:D) as an integral in the two
source variables jointly. This includes the infinite-radius case. -/
theorem graph_integrable (hi : UniqueDiffOn ℝ I) (hK : StripKernel K)
    {t : ℝ} (ht : t ∈ I) (L : ℝ) {z : Point} (hz : z.2 ∈ bands e) :
    Integrable (fun q : Point => p q.2 * primitive K q.1 (separation L (slice Z t) z q)) := by
  obtain ⟨g,hg,he⟩ := A.measurable_separation ht L z
  have hmeas : Measurable (fun q : Point => p q.2 * primitive K q.1 (g q)) :=
    (A.density.measurable.comp measurable_snd).mul
      (hK.measurable_primitive.comp (measurable_fst.prodMk hg))
  have hw := hK.integrable_window 4
  rw [Measure.volume_eq_prod] at hw ⊢
  have hmass := hw.abs.integral_prod_left
  have hmaj := hmass.mul_prod A.integrable.abs
  refine Integrable.congr (f := fun q : Point => p q.2 * primitive K q.1 (g q))
    (hmaj.mono' hmeas.aestronglyMeasurable ?_) ?_
  · have hae : ∀ᵐ q : Point ∂volume.prod volume, Integrable (fun u => window K 4 (q.1,u)) :=
      Measure.quasiMeasurePreserving_fst.ae hw.prod_right_ae
    filter_upwards [hae] with q hq
    change ‖p q.2 * primitive K q.1 (g q)‖ ≤ (∫ u, |window K 4 (q.1,u)|) * |p q.2|
    by_cases h : q.2 ∈ bands e
    · rw [he (show q ∈ univ ×ˢ bands e from ⟨trivial,h⟩),Real.norm_eq_abs,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right
        (primitive_le_window (by norm_num) (A.separation_bound hi ht hz h L) hq) (abs_nonneg _)
    · simp [A.support_bands h]
  · filter_upwards with q
    by_cases h : q.2 ∈ bands e
    · rw [he (show q ∈ univ ×ˢ bands e from ⟨trivial,h⟩)]
    · simp [A.support_bands h]

/-- On any bounded set of observation heights it suffices to use a finite
vertical window for the convolution against W. -/
theorem window_eq (hn : Normalized e p) {t : ℝ} (ht : t ∈ I)
    {z : Point} {B : ℝ} (hb : |z.2| + 5/4 ≤ B) (q : Point) :
    K q.1 q.2 * slice (W p lam Z) t (z-q) =
      window K B q * slice (W p lam Z) t (z-q) := by
  by_cases hq : q.2 ∈ Icc (-B) B
  · rw [window,indicator_of_mem hq]
  · have h : B < |q.2| := lt_of_not_ge (mt abs_le.mp hq)
    have hz : 5/4 ≤ |z.2-q.2| := by
      linarith [abs_sub_abs_le_abs_sub q.2 z.2,abs_sub_comm q.2 z.2]
    have hzero : slice (W p lam Z) t (z-q) = 0 :=
      (A.W_bounds ht _ _ hn.upper hn.mass).2.2 hz
    rw [hzero,mul_zero,mul_zero]

theorem potential_integrable (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) {t : ℝ} (ht : t ∈ I) (z : Point) :
    Integrable (fun q : Point => K q.1 q.2 * slice (W p lam Z) t (z-q)) := by
  have hw := (slice_smooth (A.W_C1 hi hl) ht).continuous
  have hm : Measurable (fun q : Point => K q.1 q.2 * slice (W p lam Z) t (z-q)) :=
    hK.measurable.mul (hw.comp (continuous_const.sub continuous_id)).measurable
  refine (hK.integrable_window (|z.2| + 5/4)).mono hm.aestronglyMeasurable ?_
  filter_upwards with q
  rw [A.window_eq hn ht le_rfl,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have hh : slice (W p lam Z) t (z-q) ∈ Icc (0:ℝ) 1 :=
    (A.W_bounds ht _ _ hn.upper hn.mass).1
  rw [Real.norm_of_nonneg hh.1]
  exact hh.2

/-- The graph potential is exactly the restriction of the physical
convolution. The common endpoint term cancels against the signed mass. -/
theorem potential_on_graph (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) {t y : ℝ}
    (ht : t ∈ I) (hy : y ∈ bands e) (X : ℝ) :
    potential K (slice (W p lam Z) t) (X,y + Z ((t,lam t*X),y)) =
      graphPotential K (lam t) p (slice Z t) (lam t*X,y) := by
  let z : Point := (lam t*X,y)
  let Y := y + Z ((t,lam t*X),y)
  have hb : |Y| + 5/4 ≤ 4 := by linarith [(A.height_bound hi ht hy (lam t*X)).2]
  obtain ⟨g,hg,he⟩ := A.measurable_separation ht (lam t) z
  have hw := hK.integrable_window 4
  rw [Measure.volume_eq_prod] at hw
  unfold potential graphPotential
  rw [Measure.volume_eq_prod, integral_prod _ (A.potential_integrable hi hl hn hK ht (X,Y)),
    ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hw.prod_right_ae] with r hr
  let k (u : ℝ) := g (r,u)
  have hk : Measurable k := hg.comp (measurable_const.prodMk measurable_id)
  have hk' (u : ℝ) (hu : u ∈ bands e) :
      k u = y-u + Z ((t,lam t*X),y) - Z ((t,lam t*X-lam t*r),u) :=
    he (show (r,u) ∈ univ ×ˢ bands e from ⟨trivial,hu⟩)
  refine Eq.trans ?_ ((vertical_integral A.integrable A.zero hr hk).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    refine (A.window_eq (K := K) (lam := lam) hn ht (z := (X,Y)) hb (r,v)).trans ?_
    refine congrArg (window K 4 (r,v) * ·) ?_
    change W p lam Z ((t,X-r),Y-v) = _
    rw [W_eq_profile,profile]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ bands e
    · have hh : Y-v < u + Z ((t,lam t*(X-r)),u) ↔ k u < v := by
        rw [hk' u hu,mul_sub]
        unfold Y
        constructor <;> intro h <;> linarith
      simp only [indicator,mem_ofPred_eq,hh]
    · simp [indicator,A.support_bands hu]
  · refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun u => ?_))
    by_cases hu : u ∈ bands e
    · change p u * primitive (fun s v => window K 4 (s,v)) r (g (r,u)) =
        p u * primitive K r (separation (lam t) (slice Z t) z (r,u))
      rw [he (show (r,u) ∈ univ ×ˢ bands e from ⟨trivial,hu⟩)]
      exact congrArg (p u * ·) (primitive_window (by norm_num)
        (A.separation_bound hi ht (z := z) (q := (r,u)) hy hu (lam t)))
    · simp [A.support_bands hu]

end Admissible
end GsqgSingular.GraphLevel
