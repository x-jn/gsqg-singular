/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Compactness.lean and
   Gsqg/Projection.lean (closedBall_openPos), commit
   5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.CausalHilbert
public import GsqgSingular.Spec
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

/-!
# Compactness of derivative coordinates on the exterior box

The exterior estimates in (H3) impose a bound at each derivative order. Bounds at
different orders need not be comparable. We use a separate continuous function on the
closed box for each component of each derivative, with the product of the uniform
topologies. The derivative equations are closed even at the boundary of the box.
-/

noncomputable section
open Set Filter Metric
open scoped Topology NNReal

namespace GsqgSingular.Causal.Exterior

section Ascoli
variable {B F : Type*} [MetricSpace B] [NormedAddCommGroup F] [ProperSpace F]

/-- Uniform bounds and a common Lipschitz constant give a compact set in the
compact-open topology. On the compact box this is the uniform topology. -/
theorem compact_lipschitz (R : ℝ) (L : ℝ≥0) :
    IsCompact {f : C(B, F) | (∀ x, ‖f x‖ ≤ R) ∧ LipschitzWith L f} := by
  let A := {f : C(B, F) | (∀ x, ‖f x‖ ≤ R) ∧ LipschitzWith L f}
  have hA : ContinuousMap.toFun '' A =
      (univ.pi (fun _ : B => closedBall (0 : F) R)) ∩ {f : B → F | LipschitzWith L f} := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨fun x _ => by simpa [mem_closedBall] using hg.1 x, hg.2⟩
    · intro h
      have hL : LipschitzWith L f := h.2
      exact ⟨⟨f, hL.continuous⟩, ⟨fun x => by
        simpa [mem_closedBall] using h.1 x (mem_univ _), hL⟩, rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous A
  · rw [hA]
    exact (isCompact_univ_pi (fun _ => isCompact_closedBall (0 : F) R)).inter_right
      (isClosed_setOfPred_lipschitzWith L)
  · apply equicontinuous_of_continuity_modulus (fun d : ℝ => L * d)
    · have hmul : Continuous (fun d : ℝ => L * d) := continuous_const.mul continuous_id
      simpa only [mul_zero] using hmul.tendsto 0
    · exact fun x y i => i.property.2.dist_le_mul x y

end Ascoli

section Graph
variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] {s : Set E}

/-- A total representative used only in derivatives within the closed set. -/
def rep (f : C(s,F)) (x : E) : F := by
  classical
  exact if h : x ∈ s then f ⟨x,h⟩ else 0

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp] theorem rep_of_mem (f : C(s,F)) {x : E} (hx : x ∈ s) :
    rep f x = f ⟨x,hx⟩ := by simp [rep, hx]

/-- The graph of differentiation within a compact convex domain is closed for
uniform convergence of functions and derivatives. Only a mean value estimate on
the intersection with a ball is needed, so no extension operator is used. -/
theorem closed_derivative_graph [CompactSpace s] (hs : Convex ℝ s)
    {f : P → C(s,F)} {d : P → C(s, E →L[ℝ] F)} (hf : Continuous f) (hd : Continuous d) :
    IsClosed {p | ∀ x ∈ s, HasFDerivWithinAt (rep (f p)) (rep (d p) x) s x} := by
  apply isClosed_of_closure_subset
  intro p hp x hx
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    ((d p).continuous.continuousAt (x := ⟨x,hx⟩)) ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)]
    with y hy hyδ
  let A : Set P := {q |
    ‖f q ⟨y,hy⟩ - f q ⟨x,hx⟩ - rep (d p) x (y-x)‖ ≤ (dist (d q) (d p) + ε) * ‖y-x‖}
  have hclosed : IsClosed A :=
    isClosed_le (((((hf.eval_const ⟨y,hy⟩).sub (hf.eval_const ⟨x,hx⟩)).sub
      continuous_const)).norm) (((hd.dist continuous_const).add continuous_const).mul continuous_const)
  have hsub : {q | ∀ z ∈ s, HasFDerivWithinAt (rep (f q)) (rep (d q) z) s z} ⊆ A := by
    intro q hq
    have hD : ∀ z ∈ s ∩ ball x δ, HasFDerivWithinAt (rep (f q))
        (rep (d q) z) (s ∩ ball x δ) z :=
      fun z hz => (hq z hz.1).mono inter_subset_left
    have hb : ∀ z ∈ s ∩ ball x δ,
        ‖rep (d q) z - rep (d p) x‖ ≤ dist (d q) (d p) + ε := by
      intro z hz
      rw [← dist_eq_norm, rep_of_mem _ hz.1, rep_of_mem _ hx]
      refine (dist_triangle _ (d p ⟨z,hz.1⟩) _).trans (add_le_add
        (ContinuousMap.dist_apply_le_dist _) ?_)
      exact (hcont (x := ⟨z,hz.1⟩) hz.2).le
    have he := (hs.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      hD hb ⟨hx, mem_ball_self hδ⟩ ⟨hy, hyδ⟩
    rw [rep_of_mem _ hy, rep_of_mem _ hx] at he
    exact he
  have h := closure_minimal hsub hclosed hp
  change ‖_ - _ - _‖ ≤ (dist (d p) (d p) + ε) * ‖y-x‖ at h
  rw [dist_self, zero_add] at h
  rw [rep_of_mem _ hy, rep_of_mem _ hx]
  exact h

end Graph
section Jet
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} [CompactSpace s] {F : I → Type*}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, ProperSpace (F i)]

/-- Product topology of uniform convergence of each derivative separately.
For the box fields use componentwise partial derivatives. Alternatively, use
all the iterated Fréchet derivatives, which take values in different spaces. -/
abbrev Jet (s : Set E) (F : I → Type*) [∀ i, NormedAddCommGroup (F i)] :=
  ∀ i, C(s,F i)

/-- Derivative closure and Arzelà–Ascoli for a whole family of derivative
coordinates. The bound on coordinate i+1 is only needed to bound the first
derivative of coordinate i, and may grow arbitrarily quickly with i. -/
theorem compact_jets (hs : Convex ℝ s) (R : I → ℝ) (L : I → ℝ≥0)
    (D : ∀ i, Jet s F → C(s, E →L[ℝ] F i)) (hD : ∀ i, Continuous (D i))
    (hb : ∀ p : Jet s F, (∀ i x, ‖p i x‖ ≤ R i) → ∀ i x, ‖D i p x‖ ≤ L i) :
    IsCompact {p : Jet s F | (∀ i x, ‖p i x‖ ≤ R i) ∧
      ∀ i x, x ∈ s → HasFDerivWithinAt (rep (p i)) (rep (D i p) x) s x} := by
  have hc : IsCompact (univ.pi (fun i =>
      {f : C(s,F i) | (∀ x, ‖f x‖ ≤ R i) ∧ LipschitzWith (L i) f})) :=
    isCompact_univ_pi fun i => compact_lipschitz (R i) (L i)
  apply hc.of_isClosed_subset
  · rw [ofPred_and]
    apply IsClosed.inter
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun x =>
        isClosed_le (((continuous_apply i).eval_const x).norm) continuous_const
    · rw [ofPred_forall]
      exact isClosed_iInter fun i => closed_derivative_graph hs (continuous_apply i) (hD i)
  · intro p hp i _
    refine ⟨hp.1 i, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hj : ∀ z ∈ s, ‖rep (D i p) z‖ ≤ L i := by
      intro z hz
      rw [rep_of_mem _ hz]
      exact hb p hp.1 i _
    have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hp.2 i) hj y.property x.property
    rw [rep_of_mem _ x.property, rep_of_mem _ y.property] at h
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact h

end Jet
section Point

open scoped ContDiff
abbrev PlaneJet (s : Set Point) (F : Type*) [NormedAddCommGroup F] :=
  List Bool → C(s,F)

variable {s : Set Point} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Reading the two next partials from the jet gives the proposed differential. -/
def grad (w : List Bool) (p : PlaneJet s F) : C(s, Point →L[ℝ] F) where
  toFun z := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (p (false :: w) z) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (p (true :: w) z)
  continuous_toFun :=
    ((StrongDual.smulRightL ℝ Point F (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp
      (p (false :: w)).continuous).add
    ((StrongDual.smulRightL ℝ Point F (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp
      (p (true :: w)).continuous)

@[simp] theorem grad_apply (w : List Bool) (p : PlaneJet s F) (z : s) (u : Point) :
    grad w p z u = u.1 • p (false :: w) z + u.2 • p (true :: w) z := rfl

/-- Uniform bounds on the components of the derivatives, with no fixed growth
law. The empty list denotes the function itself. -/
def planeClass (s : Set Point) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : ℕ → ℝ) : Set (PlaneJet s F) :=
  {p | (∀ w z, ‖p w z‖ ≤ R w.length) ∧
    ∀ w x, x ∈ s → HasFDerivWithinAt (rep (p w)) (rep (grad w p) x) s x}

theorem compact_planeClass [CompactSpace s] [ProperSpace F] (hs : Convex ℝ s) (R : ℕ → ℝ) :
    IsCompact (planeClass s F R) := by
  refine compact_jets (F := fun _ : List Bool => F) hs (fun w => R w.length)
    (fun w => (2 * R (w.length + 1)).toNNReal) grad ?_ ?_
  · intro w
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((StrongDual.smulRightL ℝ Point F (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp
      (((continuous_apply (false :: w)).comp continuous_fst).eval continuous_snd)).add
      ((StrongDual.smulRightL ℝ Point F (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp
      (((continuous_apply (true :: w)).comp continuous_fst).eval continuous_snd))
  · intro p hp w z
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    change ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (p (false :: w) z) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (p (true :: w) z)‖ ≤ _
    apply le_trans (norm_add_le _ _)
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
      two_mul]
    exact add_le_add
      ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans
        (hp (false :: w) z))
      ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans
        (hp (true :: w) z))

/-- Every limit represented by the closed derivative constraints is a smooth
function up to the boundary. -/
theorem smooth_planeClass (hs : UniqueDiffOn ℝ s) {R : ℕ → ℝ}
    {p : PlaneJet s F} (hp : p ∈ planeClass s F R) (w : List Bool) :
    ContDiffOn ℝ ∞ (rep (p w)) s := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing w with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hp.2 w x hx).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
    refine ⟨by simp, rep (grad w p), ?_, hp.2 w⟩
    have hf := (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
      (ih (false :: w))
    have hg := (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
      (ih (true :: w))
    apply (hf.add hg).congr
    intro z hz
    simp only [rep_of_mem _ hz]
    rfl

/-- On a set of unique differentiability the value coordinate detects the
whole jet, even though the topology was defined using all its coordinates. -/
theorem planeClass_ext (hs : UniqueDiffOn ℝ s) {R : ℕ → ℝ} {p q : PlaneJet s F}
    (hp : p ∈ planeClass s F R) (hq : q ∈ planeClass s F R) (h : p [] = q []) : p = q := by
  funext w
  induction w with
  | nil => exact h
  | cons b w ih =>
    ext z
    have h₁ := (hp.2 w z z.property).fderivWithin (hs z z.property)
    have h₂ := (hq.2 w z z.property).fderivWithin (hs z z.property)
    rw [ih] at h₁
    have he := h₁.symm.trans h₂
    rw [rep_of_mem _ z.property, rep_of_mem _ z.property] at he
    cases b
    · simpa using congrArg (fun g : Point →L[ℝ] F => g (1,0)) he
    · simpa using congrArg (fun g : Point →L[ℝ] F => g (0,1)) he

theorem zero_planeClass (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) : (0 : PlaneJet s F) ∈ planeClass s F R := by
  constructor
  · intro w x
    change ‖(0 : F)‖ ≤ _
    simpa using hR w.length
  · intro w x hx
    have hf : rep ((0 : PlaneJet s F) w) = fun _ => (0 : F) := by
      funext y
      by_cases hy : y ∈ s
      · rw [rep_of_mem _ hy]
        rfl
      · simp [rep, hy]
    have hd : rep (grad w (0 : PlaneJet s F)) x = 0 := by
      rw [rep_of_mem _ hx]
      apply ContinuousLinearMap.ext
      intro u
      rw [grad_apply]
      change _ • (0 : F) + _ • (0 : F) = 0
      simp
    rw [hf, hd]
    exact hasFDerivWithinAt_const _ _ _

theorem convex_planeClass (R : ℕ → ℝ) : Convex ℝ (planeClass s F R) := by
  intro p hp q hq a b ha hb hab
  constructor
  · intro w z
    change ‖a • p w z + b • q w z‖ ≤ R w.length
    apply le_trans (norm_add_le _ _)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hp.1 w z) ha)
      (mul_le_mul_of_nonneg_left (hq.1 w z) hb))
    rw [← add_mul, hab, one_mul]
  · intro w x hx
    have hf : rep ((a • p + b • q) w) = a • rep (p w) + b • rep (q w) := by
      funext y
      by_cases hy : y ∈ s
      · simp only [Pi.add_apply, Pi.smul_apply, rep_of_mem _ hy]
        rfl
      · simp [rep, hy]
    have hd : rep (grad w (a • p + b • q)) x =
        a • rep (grad w p) x + b • rep (grad w q) x := by
      simp only [rep_of_mem _ hx]
      apply ContinuousLinearMap.ext
      intro u
      change grad w (a • p + b • q) ⟨x,hx⟩ u =
        a • grad w p ⟨x,hx⟩ u + b • grad w q ⟨x,hx⟩ u
      simp only [grad_apply]
      change u.1 • (a • p (false :: w) ⟨x,hx⟩ + b • q (false :: w) ⟨x,hx⟩) +
        u.2 • (a • p (true :: w) ⟨x,hx⟩ + b • q (true :: w) ⟨x,hx⟩) = _
      simp only [smul_add, smul_comm u.1 a, smul_comm u.1 b, smul_comm u.2 a, smul_comm u.2 b]
      abel
    rw [hf, hd]
    exact ((hp.2 w x hx).const_smul a).add ((hq.2 w x hx).const_smul b)

end Point

section Fields

open MeasureTheory
abbrev Vector := EuclideanSpace ℝ (Fin 2)

variable {s : Set Point}

/-- The field class `𝒱_j` of (H3). The constraint on two points avoids a
choice of reflection map on the subtype. On centrally symmetric domains this
is precisely oddness. The last equation is the two-dimensional divergence. -/
def fieldClass (s : Set Point) (R : ℕ → ℝ) : Set (PlaneJet s Vector) :=
  {p | p ∈ planeClass s Vector R ∧
    (∀ x y : s, (y : Point) = -(x : Point) → p [] y = -p [] x) ∧
    (∀ z : s, p [false] z 0 + p [true] z 1 = 0)}

theorem compact_fieldClass [CompactSpace s] (hs : Convex ℝ s) (R : ℕ → ℝ) :
    IsCompact (fieldClass s R) := by
  have ho : IsClosed {p : PlaneJet s Vector |
      ∀ x y : s, (y : Point) = -(x : Point) → p [] y = -p [] x} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply []).eval_const y) ((continuous_apply []).eval_const x).neg
  have hd : IsClosed {p : PlaneJet s Vector |
      ∀ z : s, p [false] z 0 + p [true] z 1 = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun z => isClosed_eq
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp ((continuous_apply [false]).eval_const z)).add
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp ((continuous_apply [true]).eval_const z)))
      continuous_const
  exact (compact_planeClass hs R).inter_right (ho.inter hd)

theorem zero_fieldClass (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) : (0 : PlaneJet s Vector) ∈ fieldClass s R := by
  refine ⟨zero_planeClass R hR, ?_, ?_⟩
  · intro x y _
    change (0 : Vector) = -0
    simp
  · intro z
    change (0 : ℝ) + 0 = 0
    simp

theorem convex_fieldClass (R : ℕ → ℝ) : Convex ℝ (fieldClass s R) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_planeClass R hp.1 hq.1 ha hb hab, ?_, ?_⟩
  · intro x y hxy
    change a • p [] y + b • q [] y = -(a • p [] x + b • q [] x)
    rw [hp.2.1 x y hxy, hq.2.1 x y hxy, smul_neg, smul_neg, neg_add]
  · intro z
    change (a • p [false] z + b • q [false] z) 0 + (a • p [true] z + b • q [true] z) 1 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a * hp.2.2 z + b * hq.2.2 z

/-- Positive mass of relatively open subsets of a closed box, including
neighbourhoods of boundary points. Take the product sup norm on ℝ × ℝ. -/
theorem closedBall_openPos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsOpenPosMeasure]
    (c : F) {r : ℝ} (hr : 0 < r) :
    (μ.comap ((↑) : Metric.closedBall c r → F)).IsOpenPosMeasure where
  open_pos U hU hne := by
    rw [comap_subtypeVal_apply Metric.isClosed_closedBall.measurableSet]
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x, hx⟩ := hne
    have hcl : (x : F) ∈ closure (Metric.ball c r) := by
      rw [closure_ball c hr.ne']
      exact x.property
    have hmeet := mem_closure_iff.mp hcl V hV hx
    apply ne_of_gt
    refine ((hV.inter Metric.isOpen_ball).measure_pos μ hmeet).trans_le (measure_mono ?_)
    intro y hy
    exact ⟨⟨y, Metric.ball_subset_closedBall hy.2⟩, hy.1, rfl⟩

/-- The bounds in (H3) for the singular range, where q = α - 1. -/
def fieldBounds (α D C d : ℝ) (n : ℕ) : ℝ :=
  D ^ (-(α - 1) / 2) * C ^ (n+1) * (n.factorial : ℝ)^2 / d^n

/-- The product norm on `Point` is the maximum norm, so this is the closed
square of half-width `2 * Rb`. -/
abbrev box (Rb : ℝ) := closedBall (0 : Point) (2 * Rb)

def boxMeasure (Rb : ℝ) : Measure (box Rb) := volume.comap ((↑) : box Rb → Point)

instance boxFinite (Rb : ℝ) : IsFiniteMeasure (boxMeasure Rb) := by
  let : IsFiniteMeasureOnCompacts (boxMeasure Rb) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal isClosed_closedBall.measurableSet)
  infer_instance

/-- The compact parameter space for the exterior fields. Each coordinate
is a continuous function on the closed square. -/
abbrev Class (α D C d R : ℝ) := ↥(fieldClass (box R) (fieldBounds α D C d))

abbrev Hilbert (R : ℝ) := Lp Vector 2 (boxMeasure R)

variable {α D C d R : ℝ}

theorem box_interior (hr : 0 < R) : (interior (box R)).Nonempty :=
  ⟨0, ball_subset_interior_closedBall (mem_ball_self (by positivity))⟩

theorem unique_box (hr : 0 < R) : UniqueDiffOn ℝ (box R) :=
  uniqueDiffOn_convex (convex_closedBall _ _) (box_interior hr)

instance compactClass : CompactSpace (Class α D C d R) :=
  isCompact_iff_compactSpace.mp (compact_fieldClass (convex_closedBall _ _) _)

theorem nonemptyClass (α : ℝ) (hD : 0 < D) (hd : 0 < d) (hC : 0 ≤ C) :
    Nonempty (Class α D C d R) := by
  refine ⟨⟨0, zero_fieldClass _ (fun n => ?_)⟩⟩
  unfold fieldBounds
  positivity

/-- The zeroth jet retains its actual values on the entire closed box. -/
def values (q : Class α D C d R) : C(box R, Vector) := q.val []

theorem values_injective (hr : 0 < R) :
    Function.Injective (values (α := α) (D := D) (C := C) (d := d) (R := R)) :=
  fun p q h => Subtype.ext (planeClass_ext (unique_box hr) p.property.1 q.property.1 h)

theorem values_continuous : Continuous (values (α := α) (D := D) (C := C) (d := d) (R := R)) :=
  (continuous_apply []).comp continuous_subtypeVal

theorem values_convex :
    Convex ℝ (range (values (α := α) (D := D) (C := C) (d := d) (R := R))) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb hab
  exact ⟨⟨a • p.val + b • q.val, convex_fieldClass _ p.property q.property ha hb hab⟩, rfl⟩

def inclusion (q : Class α D C d R) : Hilbert R :=
  ContinuousMap.toLp 2 (boxMeasure R) ℝ (values q)

theorem inclusion_continuous :
    Continuous (inclusion (α := α) (D := D) (C := C) (d := d) (R := R)) :=
  (ContinuousMap.toLp 2 (boxMeasure R) ℝ).continuous.comp values_continuous

theorem inclusion_injective (hr : 0 < R) :
    Function.Injective (inclusion (α := α) (D := D) (C := C) (d := d) (R := R)) := by
  let : (boxMeasure R).IsOpenPosMeasure := closedBall_openPos volume (0 : Point) (by positivity)
  exact (ContinuousMap.toLp_injective (E := Vector) (p := 2) (𝕜 := ℝ)
    (boxMeasure R)).comp (values_injective hr)

/-- On the admissible family the L² topology detects uniform convergence
of every spatial derivative. -/
theorem continuous_iff_inclusion {U : Type*} [TopologicalSpace U] (hr : 0 < R)
    {F : U → Class α D C d R} : Continuous F ↔ Continuous (inclusion ∘ F) :=
  (inclusion_continuous.isClosedEmbedding (inclusion_injective hr)).toIsEmbedding.continuous_iff

/-- Spatial L², using Lebesgue measure including near the boundary.
The topology in the target of the retraction is uniform convergence of
all the derivatives separately. -/
theorem project_box (α : ℝ) (hD : 0 < D) (hd : 0 < d) (hr : 0 < R) (hC : 0 ≤ C) :
    let J := inclusion (α := α) (D := D) (C := C) (d := d) (R := R)
    ∃ P : C(Hilbert R, Class α D C d R), LipschitzWith 1 (J ∘ P) ∧
      (∀ q, P (J q) = q) ∧ (∀ x q, ‖x - J (P x)‖ ≤ ‖x - J q‖) ∧
      (∀ x q, ‖x - J q‖ ≤ ‖x - J (P x)‖ → P x = q) := by
  let : Nonempty (Class α D C d R) := nonemptyClass α hD hd hC
  let J := ContinuousMap.toLp (E := Vector) 2 (boxMeasure R) ℝ
  let ι : Class α D C d R → C(box R, Vector) := values
  have hk : Convex ℝ (range (J ∘ ι)) := by
    rw [range_comp]
    exact values_convex.linear_image J.toLinearMap
  exact compact_projection inclusion_continuous (inclusion_injective hr) hk

end Fields
end GsqgSingular.Causal.Exterior
