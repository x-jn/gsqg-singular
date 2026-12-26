/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Schauder
public import GsqgSingular.SmoothCompact
public import GsqgSingular.Outer
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# The compact domain of trial profiles and amplitudes

The domain imposes the plateau and exterior equations on the periodic lift.
Every derivative bound is taken on the closed angular cell. The update needs
pointwise continuity in the profile values. The input topology is the smooth
topology. This module does not construct the dynamical update.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace GsqgSingular.Schauder
open SmoothStability

/-- The two sets can be specified on a fundamental cell or on its lift. -/
structure Window where
  plateau : Set Point
  exterior : Set Point
  cap : List Bool → ℝ

/-- Values, evenness, plateau, support restriction and all derivative bounds. -/
def Window.profiles (W : Window) : Set Smooth :=
  {f | (∀ x, f.val x ∈ Icc (0:ℝ) 1) ∧ (∀ x, f.val (-x) = f.val x) ∧
    (∀ x ∈ W.plateau, f.val x = 1) ∧ (∀ x ∈ W.exterior, f.val x = 0) ∧
    ∀ w, ‖jet w f‖ ≤ W.cap w}

theorem continuous_value (x : Point) : Continuous (fun f : Smooth => f.val x) := by
  refine continuous_iff_continuousAt.mpr fun f => Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  have hp := add_pos one_pos Wiener.embedding_pos
  filter_upwards [Metric.continuousAt_iff'.mp ((continuous_observe 4).continuousAt (x := f))
    (ε / (1 + Wiener.embedding)) (div_pos hε hp)] with g hg
  exact (pointwise_dist f g x).trans_lt ((lt_div_iff₀' hp).mp hg)

theorem Window.closed (W : Window) : IsClosed W.profiles := by
  simp only [Window.profiles, ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun x => isClosed_Icc.preimage (continuous_value x)
  · exact isClosed_iInter fun x => isClosed_eq (continuous_value (-x)) (continuous_value x)
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_value x) continuous_const
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_value x) continuous_const
  · exact isClosed_iInter fun w => isClosed_le (continuous_jet w).norm continuous_const

theorem Window.compact (W : Window) : IsCompact W.profiles := by
  let : TopologicalSpace.PseudoMetrizableSpace Smooth :=
    observe_embedding.toIsInducing.pseudoMetrizableSpace
  apply isCompact_iff_isSeqCompact.mpr
  intro g hg
  have hb : SmoothLimit.BoundedJets g := fun w => ⟨W.cap w, fun n => (hg n).2.2.2.2 w⟩
  obtain ⟨f, φ, hφ, ht⟩ := hb.subsequence
  exact ⟨f, W.closed.mem_of_tendsto ht (Eventually.of_forall fun n => hg (φ n)), φ, hφ, ht⟩

instance (W : Window) : CompactSpace W.profiles := isCompact_iff_compactSpace.mp W.compact

def times (a : ℝ) (f : Smooth) : Smooth :=
  ⟨fun x => a * f.val x, contDiff_const.mul f.regular.1,
    fun x k => congrArg (a * ·) (f.regular.2 x k)⟩

theorem jet_times (w : List Bool) (a : ℝ) (f : Smooth) :
    jet w (times a f) = a • jet w f := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    have hd : Spatial.diff b (times a f) = times a (Spatial.diff b f) := by
      apply Spatial.ext
      funext x
      dsimp only [Spatial.diff, times]
      rw [fderiv_const_mul (f.regular.1.differentiable (by simp) x)]
      rfl
    rw [Spatial.jet_cons, hd, ih, Spatial.jet_cons]

theorem continuous_times {X : Type*} [TopologicalSpace X] {a : X → ℝ} {f : X → Smooth}
    (ha : Continuous a) (hf : Continuous f) : Continuous fun x => times (a x) (f x) := by
  apply continuous_iff_jet.mpr
  intro w
  simp only [jet_times]
  exact ha.smul ((continuous_jet w).comp hf)

theorem Window.mix {W : Window} {f g : Smooth} (hf : f ∈ W.profiles)
    (hg : g ∈ W.profiles) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Spatial.sum (times a f) (times b g) ∈ W.profiles := by
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun w => ?_⟩
  · exact convex_Icc (0 : ℝ) 1 (hf.1 x) (hg.1 x) ha hb hab
  · simp only [Spatial.sum, times, hf.2.1, hg.2.1]
  · simp only [Spatial.sum, times, hf.2.2.1 x hx, hg.2.2.1 x hx, mul_one, hab]
  · simp only [Spatial.sum, times, hf.2.2.2.1 x hx, hg.2.2.2.1 x hx, mul_zero, add_zero]
  · rw [Spatial.jet_sum, jet_times, jet_times]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.2 w) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.2 w) hb)).trans ?_
    rw [← add_mul, hab, one_mul]

section Rectangle
open Constant

/-- A smooth even cutoff in the angular variable associated with one mode. -/
def cutoff (p : Mode) (a b : ℝ) : Smooth :=
  ⟨fun x => Real.smoothTransition ((wave p x - a) / (b - a)),
    Real.smoothTransition.contDiff.comp (((smooth_wave p).sub contDiff_const).div_const _),
    fun x k => congrArg (fun t => Real.smoothTransition ((t - a) / (b - a)))
      (periodic_wave p x k)⟩

private theorem cutoff_even (p : Mode) (a b : ℝ) (x : Point) :
    (cutoff p a b).val (-x) = (cutoff p a b).val x := by
  simp only [cutoff, wave, map_neg, Real.cos_neg]

private theorem cutoff_range (p : Mode) (a b : ℝ) (x : Point) :
    (cutoff p a b).val x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem cutoff_one {p : Mode} {a b : ℝ} {x : Point} (hab : a < b)
    (hx : b ≤ wave p x) : (cutoff p a b).val x = 1 :=
  Real.smoothTransition.one_of_one_le <|
    (one_le_div (sub_pos.mpr hab)).mpr (by linarith)

private theorem cutoff_zero {p : Mode} {a b : ℝ} {x : Point} (hab : a < b)
    (hx : wave p x ≤ a) : (cutoff p a b).val x = 0 :=
  Real.smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le)

/-- A concrete witness for rectangular windows, including a single strip if
one factor is identically one. The cap tested is the given cap of the window. -/
theorem Window.rectangle_nonempty (W : Window) (p r : Mode) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    (hp : ∀ x ∈ W.plateau, b ≤ wave p x ∧ d ≤ wave r x)
    (he : ∀ x ∈ W.exterior, wave p x ≤ a ∨ wave r x ≤ c)
    (hc : ∀ w, ‖jet w (Spatial.product (cutoff p a b) (cutoff r c d))‖ ≤ W.cap w) :
    W.profiles.Nonempty := by
  refine ⟨Spatial.product (cutoff p a b) (cutoff r c d), fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun x hx => ?_, hc⟩
  · have h₁ := cutoff_range p a b x
    have h₂ := cutoff_range r c d x
    exact ⟨mul_nonneg h₁.1 h₂.1, (mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2⟩
  · simp only [Spatial.product, cutoff_even]
  · obtain ⟨h₁, h₂⟩ := hp x hx
    simp only [Spatial.product, cutoff_one hab h₁, cutoff_one hcd h₂, one_mul]
  · rcases he x hx with h₁ | h₂
    · simp only [Spatial.product, cutoff_zero hab h₁, zero_mul]
    · simp only [Spatial.product, cutoff_zero hcd h₂, mul_zero]

end Rectangle

section Product
variable {ι : Type*} {W : ι → Window} {lo hi : ι → ℝ}

/-- An interval of zero length can prescribe the first amplitude. -/
abbrev Trials (W : ι → Window) (lo hi : ι → ℝ) :=
  (∀ i, (W i).profiles) × (∀ i, Icc (lo i) (hi i))

def profile (z : Trials W lo hi) (i : ι) : Smooth := z.1 i
def amplitude (z : Trials W lo hi) (i : ι) : ℝ := z.2 i

theorem continuous_profile (i : ι) :
    Continuous fun z : Trials W lo hi => profile z i :=
  continuous_subtypeVal.comp ((continuous_apply i).comp continuous_fst)

theorem continuous_amplitude (i : ι) :
    Continuous fun z : Trials W lo hi => amplitude z i :=
  continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)

/-- Simultaneous choices of all profiles and amplitudes, even if the update
of a single component depends on every input. -/
theorem trial_fixed_point (hW : ∀ i, (W i).profiles.Nonempty) (hI : lo ≤ hi)
    (F : Trials W lo hi → Trials W lo hi)
    (hq : ∀ i x, Continuous fun z => (profile (F z) i).val x)
    (ha : ∀ i, Continuous fun z => amplitude (F z) i) : ∃ z, F z = z := by
  let : Nonempty (Trials W lo hi) := ⟨(fun i => (hW i).to_subtype.some,
    fun i => ⟨lo i, le_rfl, hI i⟩)⟩
  let a : (ι × Point) ⊕ ι → Trials W lo hi → ℝ
    | .inl (i,x) => fun z => (profile z i).val x
    | .inr i => fun z => amplitude z i
  refine coordinates a ?_ ?_ ?_ F ?_
  · rintro (⟨i,x⟩|i)
    · exact (continuous_value x).comp (continuous_profile i)
    · exact continuous_amplitude i
  · intro z y h
    apply Prod.ext
    · funext i
      exact Subtype.ext (Spatial.ext (funext fun x => h (.inl (i,x))))
    · funext i
      exact Subtype.ext (h (.inr i))
  · intro z y u v hu hv huv
    let p : ∀ i, (W i).profiles := fun i =>
      ⟨_, Window.mix (z.1 i).property (y.1 i).property hu hv huv⟩
    let b : ∀ i, Icc (lo i) (hi i) := fun i =>
      ⟨_, convex_Icc _ _ (z.2 i).property (y.2 i).property hu hv huv⟩
    refine ⟨(p,b), ?_⟩
    rintro (⟨i,x⟩|i) <;> rfl
  · rintro (⟨i,x⟩|i)
    · exact hq i x
    · exact ha i

/-- Actual weighted initial datum of a finite collection of trial strips. -/
def assembled (s : Finset ι) (z : Trials W lo hi) : Smooth :=
  ⟨fun x => ∑ i ∈ s, amplitude z i * (profile z i).val x, by
    refine ⟨ContDiff.sum fun i _ => contDiff_const.mul (profile z i).regular.1, ?_⟩
    intro x k
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (amplitude z i * ·) ((profile z i).regular.2 x k)⟩

theorem continuous_assembled (s : Finset ι) :
    Continuous (assembled (W := W) (lo := lo) (hi := hi) s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let o : Smooth := ⟨fun _ => 0, contDiff_const, fun _ _ => rfl⟩
    exact (continuous_const (y := o)).congr fun z => Spatial.ext (by simp [assembled, o])
  | @insert i s h ih =>
    apply (Spatial.continuous_sum (continuous_times (continuous_amplitude i)
      (continuous_profile i)) ih).congr
    intro z
    exact Spatial.ext (funext fun x => by simp only [Spatial.sum, times, assembled, Finset.sum_insert h])

end Product

section Assignment
variable {ι : Type*} {W : ι → Window} {lo hi : ι → ℝ} {α S : ℝ}

/-- Only the trials with a solution through the closed time S need updates. -/
def live (W : ι → Window) (lo hi : ι → ℝ) (α S : ℝ) (s : Finset ι) :
    Set (Trials W lo hi) := {z | assembled s z ∈ domain α S}

theorem open_live (hα : 1 < α) (hu : α ≤ 2) (s : Finset ι) :
    IsOpen (live W lo hi α S s) :=
  (domain_isOpen hα hu S).preimage (continuous_assembled s)

def datumOnLive (s : Finset ι) : C(live W lo hi α S s, domain α S) :=
  ⟨fun z => ⟨assembled s z.val, z.property⟩,
    ((continuous_assembled s).comp continuous_subtypeVal).subtype_mk _⟩

/-- The actual pair of scalar and velocity paths on the live domain.
The assignment may be defined just on this domain. -/
def paths (hα : 1 < α) (hu : α ≤ 2) (S : ℝ) (s : Finset ι) :
    C(live W lo hi α S s, C(Icc (0:ℝ) S, Smooth) × C(Icc (0:ℝ) S, Smooth × Smooth)) :=
  ((flow hα hu S).comp (datumOnLive s)).prodMk
    ((velocityFlow hα hu S).comp (datumOnLive s))

theorem paths_eq (hα : 1 < α) (hu : α ≤ 2) {s : Finset ι} (z : live W lo hi α S s)
    {θ : Path} {u : Velocity} (h : Solves α (assembled s z.val).val S θ u)
    (t : Icc (0:ℝ) S) (x : Point) :
    ((paths hα hu S s z).1 t).val x = θ t x ∧
      (((paths hα hu S s z).2 t).1.val x, ((paths hα hu S s z).2 t).2.val x) = u t x :=
  ⟨congrFun (flow_eq hα hu (datumOnLive s z) h t) x,
    velocityFlow_eq hα hu (datumOnLive s z) h t x⟩

/-- Quantifiers of the finite selection argument. Either a centred trial
has finite maximal time, or some surviving trial is fixed by the update.
The first alternative does not identify a failing datum with a fixed point. -/
theorem selection (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hW : ∀ i, (W i).profiles.Nonempty) (hI : lo ≤ hi) {s : Finset ι}
    (F : C(live W lo hi α S s, Trials W lo hi)) :
    (∃ z : Trials W lo hi, ∃ T ≤ S, BlowupAt α T (center (assembled s z).val)) ∨
      ∃ z, F z = z.val := by
  by_cases h : ∀ z : Trials W lo hi, z ∈ live W lo hi α S s
  · right
    let G (z : Trials W lo hi) := F ⟨z, h z⟩
    have hc : Continuous G := F.continuous.comp (continuous_id.subtype_mk h)
    obtain ⟨z, hz⟩ := trial_fixed_point hW hI G
      (fun i x => (continuous_value x).comp ((continuous_profile i).comp hc))
      (fun i => (continuous_amplitude i).comp hc)
    exact ⟨⟨z, h z⟩, hz⟩
  · left
    obtain ⟨z, _, hz⟩ := Outer.extract hα hu hS (K := univ)
      (F := fun z : Trials W lo hi => (assembled s z).val)
      (fun z _ => (assembled s z).regular) (fun hs => h fun z => hs z (mem_univ z))
    exact ⟨z, hz⟩

end Assignment
end GsqgSingular.Schauder
