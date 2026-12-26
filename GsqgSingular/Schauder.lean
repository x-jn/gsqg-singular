/- Jianuo Xu. CC BY 4.0.
   Brouwer's theorem is provided by the MIT-licensed Harfe modules.
   The proof below uses normalized distance weights and finite observations. -/
module

public import GsqgSingular.Vendor.Harfe.brouwer
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Fixed points on compact convex sets

The approximation is performed in the space of values of a continuous linear
map. For each such observation into a normed space there is a point at which
the observation agrees exactly before and after applying the self-map.
Compactness lets us test finitely many separating linear forms simultaneously.
This gives the Schauder–Tychonoff result, including products of real normed
spaces with their product topology.
-/
noncomputable section
open Set
namespace GsqgSingular.Schauder

section Simplex

variable {ι : Type*} [Fintype ι]

/-- Probability weights on a finite index set, as a subset of a normed space. -/
private def weights (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  Icc 0 1 ∩ {a | ∑ i, a i = 1}

private theorem compact_weights (ι : Type*) [Fintype ι] : IsCompact (weights ι) := by
  apply isCompact_Icc.inter_right
  exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const

private theorem convex_weights (ι : Type*) [Fintype ι] : Convex ℝ (weights ι) := by
  intro u hu v hv a b ha hb hab
  refine ⟨convex_Icc _ _ hu.1 hv.1 ha hb hab, ?_⟩
  change ∑ i, (a • u + b • v) i = 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, show ∑ i, u i = 1 from hu.2, show ∑ i, v i = 1 from hv.2,
    mul_one, hab]

/-- Positive-part weights on the balls of a finite cover. -/
private theorem hats {X E : Type*} [TopologicalSpace X] [MetricSpace E]
    (g : C(X, E)) (p : ι → E) {δ : ℝ} (h : ∀ x, ∃ i, dist (g x) (p i) < δ) :
    ∃ w : C(X, weights ι), ∀ x i, δ ≤ dist (g x) (p i) → (w x).val i = 0 := by
  let a (x : X) (i : ι) := max (δ - dist (g x) (p i)) 0
  let m (x : X) := ∑ i, a x i
  have ha (x : X) (i : ι) : 0 ≤ a x i := le_max_right _ _
  have hm (x : X) : 0 < m x := by
    obtain ⟨i, hi⟩ := h x
    exact (lt_of_lt_of_le (sub_pos.mpr hi) (le_max_left _ _)).trans_le
      (Finset.single_le_sum (f := a x) (fun j _ => ha x j) (Finset.mem_univ i))
  have hc (i : ι) : Continuous (fun x => a x i) :=
    (continuous_const.sub (g.continuous.dist continuous_const)).max continuous_const
  have hmc : Continuous m := continuous_finsetSum _ fun i _ => hc i
  let W (x : X) := fun i => a x i / m x
  have hw (x : X) : W x ∈ weights ι := by
    refine ⟨⟨fun i => div_nonneg (ha x i) (hm x).le, fun i => ?_⟩, ?_⟩
    · exact (div_le_one (hm x)).mpr <|
        Finset.single_le_sum (f := a x) (fun j _ => ha x j) (Finset.mem_univ i)
    · change ∑ i, a x i / m x = 1
      rw [← Finset.sum_div]
      exact div_self (hm x).ne'
  have hwc : Continuous W := continuous_pi fun i => (hc i).div hmc (fun x => (hm x).ne')
  refine ⟨⟨fun x => ⟨W x, hw x⟩, hwc.subtype_mk _⟩, fun x i hi => ?_⟩
  change max (δ - dist (g x) (p i)) 0 / m x = 0
  rw [max_eq_right (sub_nonpos.mpr hi), zero_div]

private theorem near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : weights ι) (p : ι → E) (y : E) {δ : ℝ}
    (h : ∀ i, δ ≤ dist y (p i) → w.val i = 0) :
    dist y (∑ i, w.val i • p i) ≤ δ := by
  have hs : ∑ i, w.val i = 1 := w.property.2
  have he : y - (∑ i, w.val i • p i) = ∑ i, w.val i • (y - p i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  rw [dist_eq_norm, he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w.val i * δ := by
      apply Finset.sum_le_sum
      intro i _
      have hw : 0 ≤ w.val i := w.property.1.1 i
      rw [norm_smul, Real.norm_of_nonneg hw, ← dist_eq_norm]
      rcases lt_or_ge (dist y (p i)) δ with hi | hi
      · exact mul_le_mul_of_nonneg_left hi.le hw
      · rw [h i hi, zero_mul, zero_mul]
    _ = δ := by rw [← Finset.sum_mul, hs, one_mul]

end Simplex

section Observations

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {K : Set V}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def average {ι : Type*} [Fintype ι] (hv : Convex ℝ K) (p : ι → K) :
    C(weights ι, K) where
  toFun w := ⟨∑ i, w.val i • (p i : V),
    hv.sum_mem (fun i _ => w.property.1.1 i) w.property.2 (fun i _ => (p i).property)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtypeVal).smul continuous_const

/-- Finite-dimensional approximation in a prescribed normed observation.
The lifted barycenter belongs to the original convex set. -/
theorem approximate (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (f : C(K, K)) (L : V →L[ℝ] E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : K, dist (L (f x)) (L x) ≤ δ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let U (x : K) := {y : K | dist (L y) (L x) < δ}
  have hL : Continuous (fun x : K => L x) := L.continuous.comp continuous_subtypeVal
  have ho (x : K) : IsOpen (U x) := isOpen_lt (hL.dist continuous_const) continuous_const
  have hu : (univ : Set K) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, (dist_self _).trans_lt hδ⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hu
  let p : t → K := Subtype.val
  let g : C(K, E) := ⟨fun x => L (f x), hL.comp f.continuous⟩
  obtain ⟨w, hw⟩ := hats g (fun i => L (p i)) (δ := δ) (by
    intro x
    obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.mp (ht (mem_univ (f x)))
    exact ⟨⟨y, hy⟩, hy'⟩)
  let B := average hv p
  obtain ⟨x, hx⟩ := hn
  obtain ⟨u, hu'⟩ := brouwer_fixed_point (weights t) (convex_weights t) (compact_weights t)
    ⟨w ⟨x, hx⟩, (w ⟨x, hx⟩).property⟩ (w.comp B)
  have he : w (B u) = u := hu'
  refine ⟨B u, ?_⟩
  have hB : L (B u) = ∑ i, u.val i • L (p i) := by
    change L (∑ i, u.val i • (p i : V)) = _
    rw [map_sum]
    simp only [map_smul]
  rw [hB]
  exact near u (fun i => L (p i)) (g (B u)) (fun i hi =>
    (congrArg (fun z : weights t => z.val i) he.symm).trans (hw _ _ hi))

/-- Exact agreement after any one normed observation. -/
theorem observed (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (f : C(K, K)) (L : V →L[ℝ] E) :
    ∃ x : K, L (f x) = L x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : Nonempty K := hn.to_subtype
  let d (x : K) := dist (L (f x)) (L x)
  have hL : Continuous (fun x : K => L x) := L.continuous.comp continuous_subtypeVal
  have hd : Continuous d := (hL.comp f.continuous).dist hL
  obtain ⟨x, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hd.continuousOn
  refine ⟨x, ?_⟩
  by_contra hne
  have hp : 0 < d x := dist_pos.mpr hne
  obtain ⟨y, hy⟩ := approximate hc hv hn f L (half_pos hp)
  exact (not_lt_of_ge (isMinOn_iff.mp hmin y (mem_univ y))) (hy.trans_lt (half_lt_self hp))

/-- Schauder–Tychonoff on any real topological vector space whose continuous
linear forms separate points. This includes Hausdorff locally convex spaces. -/
theorem fixed_point [SeparatingDual ℝ V] (hc : IsCompact K) (hv : Convex ℝ K)
    (hn : K.Nonempty) (f : C(K, K)) : ∃ x, f x = x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  by_contra! h
  let U (L : V →L[ℝ] ℝ) := {x : K | L (f x) ≠ L x}
  have ho (L : V →L[ℝ] ℝ) : IsOpen (U L) := by
    have hL : Continuous (fun x : K => L x) := L.continuous.comp continuous_subtypeVal
    exact isOpen_ne_fun (hL.comp f.continuous) hL
  have hu : (univ : Set K) ⊆ ⋃ L, U L := by
    intro x _
    have hne : (f x : V) ≠ x := fun he => h x (Subtype.ext he)
    exact mem_iUnion.mpr (SeparatingDual.exists_separating_of_ne (R := ℝ) hne)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hu
  let L : V →L[ℝ] (t → ℝ) := ContinuousLinearMap.pi (fun i : t => i.val)
  obtain ⟨x, hx⟩ := observed hc hv hn f L
  obtain ⟨l, hl, hne⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact hne (congrFun hx ⟨l, hl⟩)

/-- Pull the fixed point back along a continuous injection from a compact
space. Only the image needs an ambient convex structure. -/
theorem via_image [SeparatingDual ℝ V] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {j : X → V} (hj : Continuous j) (hi : Function.Injective j)
    (hv : Convex ℝ (range j)) (f : C(X, X)) : ∃ x, f x = x := by
  let : T2Space V := SeparatingDual.t2Space (R := ℝ)
  let e : X ≃ₜ range j := (hj.isClosedEmbedding hi).toIsEmbedding.toHomeomorph
  let g : C(range j, range j) := ⟨fun y => e (f (e.symm y)),
    e.continuous.comp (f.continuous.comp e.symm.continuous)⟩
  obtain ⟨y, hy⟩ := fixed_point (isCompact_range hj) hv (range_nonempty j) g
  refine ⟨e.symm y, e.injective ?_⟩
  rw [e.apply_symm_apply]
  exact hy

end Observations

/-- Schauder's theorem on a nonempty compact convex set in a real normed
space. Neither a finite dimension nor completeness is required. -/
theorem normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty) (f : C(K, K)) :
    ∃ x, f x = x := by
  obtain ⟨x, hx⟩ := observed hc hv hn f (ContinuousLinearMap.id ℝ E)
  exact ⟨x, Subtype.ext hx⟩

/-- Ambient self-map formulation on a compact convex set. -/
theorem continuousOn {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [SeparatingDual ℝ E]
    {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    {f : E → E} (hf : ContinuousOn f K) (hm : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  obtain ⟨x, hx⟩ := fixed_point hc hv hn ⟨hm.restrict f K K, hf.mapsToRestrict hm⟩
  exact ⟨x, x.property, congrArg Subtype.val hx⟩

/-- A compact configuration space described by an arbitrary family of real
coordinates. Convex combinations must be realized by one configuration for
all coordinates at once. Coordinatewise continuity of the update suffices. -/
theorem coordinates {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (a : ι → X → ℝ) (ha : ∀ i, Continuous (a i))
    (hsep : ∀ x y, (∀ i, a i x = a i y) → x = y)
    (hmix : ∀ x y u v, 0 ≤ u → 0 ≤ v → u + v = 1 →
      ∃ z, ∀ i, a i z = u * a i x + v * a i y)
    (f : X → X) (hf : ∀ i, Continuous fun x => a i (f x)) : ∃ x, f x = x := by
  let j (x : X) (i : ι) := a i x
  have hj : Continuous j := continuous_pi ha
  have hi : Function.Injective j := fun x y h => hsep x y (congrFun h)
  have hv : Convex ℝ (range j) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ u v hu hv huv
    obtain ⟨z, hz⟩ := hmix x y u v hu hv huv
    exact ⟨z, funext hz⟩
  have hfc : Continuous f :=
    (hj.isClosedEmbedding hi).toIsEmbedding.continuous_iff.mpr (continuous_pi hf)
  exact via_image hj hi hv ⟨f, hfc⟩

end GsqgSingular.Schauder
