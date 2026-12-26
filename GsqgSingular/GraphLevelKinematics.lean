/- Jianuo Xu, 2026. CC BY 4.0. The clipped-inverse step is adapted from
   x-jn/gsqg-blowup, Gsqg/LevelGraph.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.GraphLevelProfile

@[expose] public section

/-!
# Kinematics and first derivative estimates for the scalar

The derivative of the graph identity is valid on both closed sheets.
Away from the sheets the entire space-time derivative vanishes. Together
these facts give a spatial bound depending only on horizontal graph slopes,
the frequency scale at the given time, and the density.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal

variable {a b e : ℝ} {p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}

/-- The physical derivative is the spatial part of the joint derivative. -/
theorem slice_derivative {w : Event → ℝ} (hw : ContDiffOn ℝ 1 w (cylinder I))
    {t : ℝ} (ht : t ∈ I) (z v : Point) :
    fderiv ℝ (slice w t) z v =
      fderivWithin ℝ w (cylinder I) ((t,z.1),z.2) ((0,v.1),v.2) := by
  have hd := (hw.differentiableOn one_ne_zero ((t,z.1),z.2) ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt
  have d := hasFDerivAt_id (𝕜 := ℝ) z
  have hc := hd.comp_hasFDerivAt (t := cylinder I) z
    (((hasFDerivAt_const t z).prodMk d.fst).prodMk d.snd)
    (Eventually.of_forall fun _ => ⟨⟨ht,trivial⟩,trivial⟩)
  exact congrArg (fun L : Point →L[ℝ] ℝ => L v) hc.fderiv

/-- The component derivative is supported on the image of the open band. -/
theorem Component.off_sheet (A : Component I Z p a b) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) {t X Y : ℝ} (ht : t ∈ I)
    (h : ∀ y ∈ Icc a b, Y ≠ y + Z ((t,lam t * X),y)) :
    fderivWithin ℝ (W p lam Z) (cylinder I) ((t,X),Y) = 0 := by
  let B := physicalBand hi A.width hl A.smooth
    (by norm_num : (1/16 : ℝ≥0) < 1) A.vertical
  have hu : ((t,X),Y) ∈ cylinder I := ⟨⟨ht,trivial⟩,trivial⟩
  change fderivWithin ℝ (levels B.H p) (cylinder I) ((t,X),Y) = 0
  rw [(B.levels_deriv hu A.int A.cont A.supp).fderivWithin (unique_cylinder hi _ hu)]
  apply ContinuousLinearMap.ext
  intro v
  apply B.tangent hu A.supp
  intro y hy he
  change Y - Z ((t,lam t * X),y) = y at he
  exact (h _ (interior_subset hy) (sub_eq_iff_eq_add.mp he)).elim

namespace Admissible

variable (A : Admissible e I p Z)
include A

theorem off_sheet (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    {t X Y : ℝ} (ht : t ∈ I)
    (h : ∀ y ∈ bands e, Y ≠ y + Z ((t,lam t * X),y)) :
    fderivWithin ℝ (W p lam Z) (cylinder I) ((t,X),Y) = 0 := by
  have hu : ((t,X),Y) ∈ cylinder I := ⟨⟨ht,trivial⟩,trivial⟩
  have h₁ := A.pos_component hi
  have h₂ := A.neg_component hi
  have hd := ((h₁.smooth_W hi hl).differentiableOn one_ne_zero _ hu).hasFDerivWithinAt.add
    ((h₂.smooth_W hi hl).differentiableOn one_ne_zero _ hu).hasFDerivWithinAt
  rw [(hd.congr' (A.W_split lam) hu).fderivWithin (unique_cylinder hi _ hu),
    h₁.off_sheet hi hl ht (fun y hy => h y (Or.inl hy)),
    h₂.off_sheet hi hl ht (fun y hy => h y (Or.inr hy)),add_zero]

/-- Differentiate W(t,X,y+Z(t,λX,y)) = b(y) jointly, with time and label
derivatives taken from inside their domains. -/
theorem differential_on_graph (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    {t y l : ℝ} (ht : t ∈ I) (hy : y ∈ bands e)
    (hl' : HasDerivWithinAt lam l I t) (X dt dX dy : ℝ) :
    let F := fderivWithin ℝ Z (shape I (bands e)) ((t,lam t * X),y)
    let Y := y + Z ((t,lam t * X),y)
    let D := fderivWithin ℝ (W p lam Z) (cylinder I) ((t,X),Y)
    D ((dt,dX),dy + F ((dt,lam t*dX + X*(l*dt)),dy)) = -p y * dy := by
  let S := shape I (bands e)
  let u : Event := ((t,X),y)
  let R (w : Event) := ((w.1.1,lam w.1.1*w.1.2),w.2)
  let P (w : Event) := (w.1,w.2 + Z (R w))
  have hu : u ∈ S := ⟨⟨ht,trivial⟩,hy⟩
  have hr : MapsTo R S S := fun _ h => ⟨⟨h.1.1,trivial⟩,h.2⟩
  have hp : MapsTo P S (cylinder I) := fun _ h => ⟨h.1,trivial⟩
  have hs := unique_shape hi (unique_bands A.positive) _ hu
  have d := hasFDerivWithinAt_id (𝕜 := ℝ) (s := S) u
  have dl := hl'.comp_hasFDerivWithinAt u d.fst.fst (fun _ h => h.1.1)
  have dr := (d.fst.fst.prodMk (dl.mul d.fst.snd)).prodMk d.snd
  have dz := (A.smooth.differentiableOn one_ne_zero _ (hr hu)).hasFDerivWithinAt.comp u dr hr
  have dp := d.fst.prodMk (d.snd.add dz)
  have dw := ((A.W_C1 hi hl).differentiableOn one_ne_zero _ (hp hu)).hasFDerivWithinAt.comp u dp hp
  have db := (tail_deriv A.integrable A.density y).comp_hasFDerivWithinAt u d.snd
  have he : EqOn (W p lam Z ∘ P) (tail p ∘ Prod.snd) S :=
    fun w hw => W_on_graph A hi hw.1.1 hw.2 w.1.2
  exact congrArg (fun L : Event →L[ℝ] ℝ => L ((dt,dX),dy))
    ((dw.fderivWithin hs).symm.trans ((db.congr' he hu).fderivWithin hs))

/-- The three component identities, including the derivative of λ(t). -/
theorem kinematics (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    {t y χ : ℝ} (ht : t ∈ I) (hy : y ∈ bands e)
    (hl' : HasDerivWithinAt lam (-2*χ*lam t) I t) (X : ℝ) :
    let F := fderivWithin ℝ Z (shape I (bands e)) ((t,lam t * X),y)
    let Y := y + Z ((t,lam t * X),y)
    let D := fderivWithin ℝ (W p lam Z) (cylinder I) ((t,X),Y)
    D ((0,1),0) = -(lam t * F ((0,1),0)) * D ((0,0),1) ∧
    D ((1,0),0) = -(F ((1,0),0) - 2*χ*(lam t*X)*F ((0,1),0)) * D ((0,0),1) ∧
    (1 + F ((0,0),1)) * D ((0,0),1) = -p y := by
  intro F Y D
  have split (a b c : ℝ) : D ((a,b),c) = D ((a,b),0) + c * D ((0,0),1) := by
    rw [show (((a,b),c) : Event) = ((a,b),0) + c • (((0,0),1) : Event) by simp,
      map_add,map_smul,smul_eq_mul]
  have he (dt dX dy : ℝ) :
      D ((dt,dX),dy + F ((dt,lam t*dX + X*(-2*χ*lam t*dt)),dy)) = -p y * dy :=
    A.differential_on_graph hi hl ht hy hl' X dt dX dy
  constructor
  · have hh := he 0 1 0
    simp only [mul_zero,mul_one,add_zero,zero_add] at hh
    rw [split, show (((0,lam t),0) : Event) = lam t • (((0,1),0) : Event) by simp,
      map_smul,smul_eq_mul] at hh
    linarith
  constructor
  · have hh := he 1 0 0
    simp only [mul_zero,mul_one,zero_add] at hh
    rw [split, split_graph F] at hh
    linarith
  · have hh := he 0 0 1
    simp only [mul_zero,mul_one,add_zero] at hh
    rw [split, show (((0,0),0) : Event) = 0 by rfl, map_zero,zero_add] at hh
    exact hh

end Admissible
end GsqgSingular.GraphLevel
