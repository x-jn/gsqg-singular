/- Jianuo Xu, 2026. CC BY 4.0. The graph bracket and chain rule are
   adapted from x-jn/gsqg-blowup, Gsqg/LevelGraph.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.GraphLevelConvolution

@[expose] public section

/-!
# Graph equation implies the physical transport equation

The spatial derivative of the exterior potential is prescribed only on
the transition bands. Its values elsewhere can be filled arbitrarily.
The time derivative is relative to the given interval, including endpoints.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff

variable {e t M ν χ β : ℝ} {p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}
  {K : ℝ → ℝ → ℝ} {Ψ : Field}

/-- Right-hand side of (nl:graph) before taking λ ∂ₓ. -/
def bracket (K : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (L ν β : ℝ) (f Ψ : Field)
    (y x : ℝ) : ℝ :=
  ν * graphPotential K L p f (x,y) - β/2 * (y + f (x,y))^2 +
    Ψ (x/L,y + f (x,y))

/-- The material velocity in the scaled coordinates. -/
def drift (K : ℝ → ℝ → ℝ) (w : Field) (ν χ β : ℝ) (z : Point)
    (dΨ : Point →L[ℝ] ℝ) : Point :=
  (2*χ*z.1 + β*z.2,0) + ν • velocity K w z + hamiltonian dΨ

/-- The graph equation at one time. -/
def GraphEquation (I : Set ℝ) (e : ℝ) (K : ℝ → ℝ → ℝ) (p lam : ℝ → ℝ)
    (Z : Event → ℝ) (t ν β : ℝ) (Ψ : Field) : Prop :=
  ∀ x, ∀ y ∈ bands e, HasDerivWithinAt (fun s => Z ((s,x),y))
    (lam t * deriv (bracket K p (lam t) ν β (slice Z t) Ψ y) x) I t

namespace Admissible

variable (A : Admissible e I p Z)
include A

theorem bracket_eq (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hl0 : lam t ≠ 0) {y : ℝ} (hy : y ∈ bands e) (ν β : ℝ) (Ψ : Field) :
    bracket K p (lam t) ν β (slice Z t) Ψ y = fun x =>
      (fun z => ν * potential K (slice (W p lam Z) t) z + Ψ z)
        (x / lam t,y + Z ((t,x),y)) - β / 2 * (y + Z ((t,x),y))^2 := by
  ext x
  have he := A.potential_on_graph hi hl hn hK ht hy (x / lam t)
  rw [mul_div_cancel₀ _ hl0] at he
  unfold bracket
  dsimp only
  rw [he]
  change ν * graphPotential K (lam t) p (slice Z t) (x,y) -
    β / 2 * (y + Z ((t,x),y)) ^ 2 + Ψ (x / lam t,y + Z ((t,x),y)) = _
  ring

/-- Material transport at a point. Outside the images of both bands the
proof uses only the vanishing joint differential. -/
theorem material (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hl0 : lam t ≠ 0) (hl' : HasDerivWithinAt lam (-2*χ*lam t) I t)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (hlev : GraphEquation I e K p lam Z t ν β Ψ)
    (z : Point) (dΨ : Point →L[ℝ] ℝ)
    (hΨ : 3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ dΨ z) :
    let w := W p lam Z
    let u := drift K (slice w t) ν χ β z dΨ
    fderivWithin ℝ w (cylinder I) ((t,z.1),z.2) ((1,u.1),u.2) = 0 := by
  obtain ⟨X,Y⟩ := z
  intro w u
  by_cases h : ∃ y ∈ bands e, Y = y + Z ((t,lam t * X),y)
  case neg =>
    push Not at h
    rw [A.off_sheet hi hl ht h]
    rfl
  obtain ⟨y,hy,hY⟩ := h
  let d := ν • fderiv ℝ (potential K (slice w t)) (X,Y) + dΨ
  let F := fderivWithin ℝ Z (shape I (bands e)) ((t,lam t * X),y)
  let D := fderivWithin ℝ w (cylinder I) ((t,X),Y)
  have him : 3/4 < |Y| ∧ |Y| < 5/4 := hY.symm ▸ A.height_bound hi ht hy (lam t*X)
  have hd : HasFDerivAt (fun z => ν * potential K (slice w t) z + Ψ z) d (X,Y) :=
    ((((A.potential_C1 hi hl hn hK ht hm hM).1.differentiable one_ne_zero
      (X,Y)).hasFDerivAt).const_smul ν).add (hΨ him.1 him.2)
  have hz : HasFDerivWithinAt Z F (shape I (bands e)) ((t,lam t * X),y) :=
    (A.smooth.differentiableOn one_ne_zero _ ⟨⟨ht,trivial⟩,hy⟩).hasFDerivWithinAt
  have hx : F ((1,0),0) = d (1,0) + lam t * F ((0,1),0) * (d (0,1) - β*Y) := by
    have hh := graph_time hi ht hy A.smooth (hlev (lam t * X) y hy)
    rw [A.bracket_eq hi hl hn hK ht hl0 hy] at hh
    exact hh.trans (along_graph hd hl0 rfl hY ht hy hz)
  have htan := A.kinematics hi hl ht hy hl' X
  dsimp only at htan
  rw [← hY] at htan
  have hu : ((1,u.1),u.2) = (((1,2*χ*X + β*Y - d (0,1)),0) : Event) +
      d (1,0) • (((0,0),1) : Event) := by
    simp [u,drift,velocity,hamiltonian,d,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  change D ((1,u.1),u.2) = 0
  rw [hu,map_add,map_smul,smul_eq_mul,split_graph]
  have ht₁ : D ((0,1),0) = -(lam t * F ((0,1),0)) * D ((0,0),1) := htan.1
  have ht₂ : D ((1,0),0) =
      -(F ((1,0),0) - 2*χ*(lam t*X)*F ((0,1),0)) * D ((0,0),1) := htan.2.1
  rw [ht₁,ht₂,hx]
  ring

/-- One-sided material equation in the form used by the smooth solution
definition. The exterior field is evaluated only on the active region. -/
theorem transport (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hl0 : lam t ≠ 0) (hl' : HasDerivWithinAt lam (-2*χ*lam t) I t)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (hlev : GraphEquation I e K p lam Z t ν β Ψ)
    (z : Point) (dΨ : Point →L[ℝ] ℝ)
    (hΨ : 3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ dΨ z) :
    let w := W p lam Z
    let u := drift K (slice w t) ν χ β z dΨ
    HasDerivWithinAt (fun r => slice w r z) (-(fderiv ℝ (slice w t) z u)) I t := by
  intro w u
  let D := fderivWithin ℝ w (cylinder I) ((t,z.1),z.2)
  have hw : ContDiffOn ℝ 1 w (cylinder I) := A.W_C1 hi hl
  have h : D ((1,u.1),u.2) = 0 := A.material hi hl hn hK ht hl0 hl' hm hM hlev z dΨ hΨ
  have he : D ((1,0),0) = -D ((0,u.1),u.2) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add]
    simpa using h
  rw [slice_derivative hw ht,← he]
  have hd := (hw.differentiableOn one_ne_zero ((t,z.1),z.2)
    ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt
  exact hd.comp_hasDerivWithinAt (t := cylinder I) t
    ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t z.1)).prodMk
      (hasDerivAt_const t z.2)).hasDerivWithinAt) (fun _ h' => ⟨⟨h',trivial⟩,trivial⟩)

end Admissible

end GsqgSingular.GraphLevel
