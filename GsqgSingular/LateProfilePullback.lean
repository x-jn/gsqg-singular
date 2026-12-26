/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfile

@[expose] public section

/-!
# Pullback of the graph error through the inverse label

Only the error up to the requested order is used. Its size can vanish.
We compare the error with zero on the same graph, keeping the bound
uniform in both the graph and the error size.
-/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal
namespace GsqgSingular.LateProfile
open GraphLevel GraphLevel.Estimates

variable {m : ℕ} {e B a b : ℝ} {p : ℝ → ℝ} {f : Field}

def response (h : Regular a b f) (p : ℝ → ℝ) (r : Field) : Field :=
  (band h).weighted p (fun w => r (projection w) *
    FlowImplicit.linearization ((band h).A w) (0,1))

theorem response_zero (h : Regular a b f) (p : ℝ → ℝ) :
    response h p 0 = 0 := by
  ext z
  simp [response,Sheet.weighted]

theorem gradient (h : Regular a b f) (hp : Integrable p) (hc : Continuous p)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0) (z : Point) :
    HasFDerivAt (scalar p f) ((band h).differential p z) z :=
  hasFDerivWithinAt_univ.mp ((band h).levels_deriv trivial hp hc hs)

/-- A point on the plateau can be assigned an arbitrary value of the
error, since the cutoff density and the vertical derivative both vanish. -/
theorem response_eq (h : Regular a b f)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0)
    (r : Field) (z : Point) (v : ℝ)
    (hv : ∀ y ∈ Icc a b, z.2 = y + f (z.1,y) → r (z.1,y) = v) :
    response h p r z = -v * (band h).differential p z (0,1) := by
  let A := band h
  change A.weighted p (fun w => r (projection w) *
    FlowImplicit.linearization (A.A w) (0,1)) z = -v * A.differential p z (0,1)
  change p (A.invY z) * (r (projection (z,A.clip (A.invY z))) *
    FlowImplicit.linearization (A.A (z,A.clip (A.invY z))) (0,1)) =
    -v * (-p (A.invY z) * FlowImplicit.linearization (A.A (z,A.clip (A.invY z))) (0,1))
  by_cases hy : A.invY z ∈ interior (Icc a b)
  · have hmem := interior_subset hy
    have hy' := (A.inverse_iff (u := z) trivial hmem).mpr rfl
    change z.2 - f (z.1,A.invY z) = A.invY z at hy'
    rw [A.clip_eq hmem]
    have hv' : r (projection (z,A.invY z)) = v := hv _ hmem (sub_eq_iff_eq_add.mp hy')
    rw [hv']
    ring
  · rw [hs _ hy]
    ring

/-- The family ranges over all graphs in one ball, and all error sizes
in the unit interval. No graph equation is assumed here. -/
structure Test (e B : ℝ) (m : ℕ) where
  sheet : Input e (m+2) B
  error : Field
  gap : ℝ≥0
  small : gap ≤ 1
  bound : Bounded (domain e) m gap error

theorem bounded_zero {S : Set Point} {D : ℝ} (hD : 0 ≤ D) :
    Bounded S m D (0 : Field) := by
  refine ⟨contDiffOn_const,fun k _ x _ => ?_⟩
  rw [iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero]
  exact hD

namespace Test

theorem data (he : 0 < e) (hB : 0 ≤ B) (hab : a < b) (hs : Icc a b ⊆ bands e) :
    Data (Test.gap (e := e) (m := m) (B := B)) (m+1) a b
      (fun i => i.sheet.graph) (fun i => i.sheet.graph) := by
  have hsub : strip a b ⊆ domain e := fun _ h => ⟨trivial,hs h.2⟩
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have hr (i : Test e B m) := (data_of_input he hab hs hB).left i.sheet
  refine ⟨hab,hr,hr,Jets.of_difference (unique_strip hab)
    (convex_univ.prod (convex_Icc a b)) Test.small hB
    (fun i => i.sheet.bound.mono hsub (unique_strip hab) hu) ?_⟩
  intro i
  rw [sub_self]
  exact bounded_zero i.gap.coe_nonneg

theorem error_jets (he : 0 < e) (hab : a < b) (hs : Icc a b ⊆ bands e) :
    Jets (Test.gap (e := e) (m := m) (B := B)) (strip a b) m Test.error (fun _ => 0) := by
  have hsub : strip a b ⊆ domain e := fun _ h => ⟨trivial,hs h.2⟩
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  refine Jets.of_difference (unique_strip hab) (convex_univ.prod (convex_Icc a b))
    Test.small (le_refl (0:ℝ)) (fun _ => bounded_zero le_rfl) ?_
  intro i
  rw [sub_zero]
  exact i.bound.mono hsub (unique_strip hab) hu

theorem response_jets (he : 0 < e) (hB : 0 ≤ B) (hab : a < b) (hs : Icc a b ⊆ bands e)
    (hp : ContDiff ℝ ∞ p) (hc : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    Jets (Test.gap (e := e) (m := m) (B := B)) univ m
      (fun i => response ((data he hB hab hs).left i) p i.error)
      (fun _ => 0) := by
  have hi := (data (m := m) he hB hab hs).compare
  have hr := (error_jets (B := B) (m := m) he hab hs).precomp
    (unique_strip hab) hi.unique projection project
  have hx := hi.linearization.bilinear (Jets.const hi.unique ((0,1) : Point)) hi.unique
    (ContinuousLinearMap.apply ℝ ℝ (E' := Point)).flip
  have hj := hi.weighted hp hc (hr.bilinear hx hi.unique (lsmul ℝ ℝ))
  change Jets Test.gap univ m
    (fun i => response ((data he hB hab hs).left i) p i.error)
    (fun i => response ((data he hB hab hs).left i) p 0) at hj
  simpa only [response_zero] using hj

end Test

end GsqgSingular.LateProfile
