/- Jianuo Xu, 2026. CC BY 4.0. The kinematic identity adapts
   x-jn/gsqg-blowup, Gsqg/LevelGraph.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.GraphLevelTransport

@[expose] public section

/-!
# Exact residual in the level-set equation

A graph residual R induces the scalar residual −R ∂ᵧW on the sheets.
There is no need to extend R to physical points outside the sheets.
-/

noncomputable section
namespace GsqgSingular.GraphLevel
open Set Filter MeasureTheory

variable {e t M ν χ β : ℝ} {p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}
  {K : ℝ → ℝ → ℝ} {Ψ R : Field}

/-- Graph equation with an additive right hand side in the graph coordinates. -/
def ResidualEquation (I : Set ℝ) (e : ℝ) (K : ℝ → ℝ → ℝ) (p lam : ℝ → ℝ)
    (Z : Event → ℝ) (t ν β : ℝ) (Ψ R : Field) : Prop :=
  ∀ x, ∀ y ∈ bands e, HasDerivWithinAt (fun s => Z ((s,x),y))
    (lam t * deriv (bracket K p (lam t) ν β (slice Z t) Ψ y) x + R (x,y)) I t

theorem residual_zero :
    ResidualEquation I e K p lam Z t ν β Ψ 0 ↔ GraphEquation I e K p lam Z t ν β Ψ := by
  simp [ResidualEquation,GraphEquation]

namespace Admissible

variable (A : Admissible e I p Z)
include A

theorem residual_material (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hl0 : lam t ≠ 0) (hl' : HasDerivWithinAt lam (-2*χ*lam t) I t)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (hlev : ResidualEquation I e K p lam Z t ν β Ψ R)
    (z : Point) (dΨ : Point →L[ℝ] ℝ)
    (hΨ : 3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ dΨ z)
    {y : ℝ} (hy : y ∈ bands e) (hY : z.2 = y + Z ((t,lam t * z.1),y)) :
    let w := W p lam Z
    let u := drift K (slice w t) ν χ β z dΨ
    fderivWithin ℝ w (cylinder I) ((t,z.1),z.2) ((1,u.1),u.2) =
      -R (lam t*z.1,y) * fderiv ℝ (slice w t) z (0,1) := by
  obtain ⟨X,Y⟩ := z
  intro w u
  change Y = y + Z ((t,lam t * X),y) at hY
  let d := ν • fderiv ℝ (potential K (slice w t)) (X,Y) + dΨ
  let F := fderivWithin ℝ Z (shape I (bands e)) ((t,lam t * X),y)
  let D := fderivWithin ℝ w (cylinder I) ((t,X),Y)
  have him : 3/4 < |Y| ∧ |Y| < 5/4 := hY.symm ▸ A.height_bound hi ht hy (lam t*X)
  have hd : HasFDerivAt (fun z => ν * potential K (slice w t) z + Ψ z) d (X,Y) :=
    ((((A.potential_C1 hi hl hn hK ht hm hM).1.differentiable one_ne_zero
      (X,Y)).hasFDerivAt).const_smul ν).add (hΨ him.1 him.2)
  have hz : HasFDerivWithinAt Z F (shape I (bands e)) ((t,lam t * X),y) :=
    (A.smooth.differentiableOn one_ne_zero _ ⟨⟨ht,trivial⟩,hy⟩).hasFDerivWithinAt
  have hx : F ((1,0),0) = d (1,0) + lam t * F ((0,1),0) * (d (0,1) - β*Y) + R (lam t*X,y) := by
    have hh := graph_time hi ht hy A.smooth (hlev (lam t * X) y hy)
    rw [A.bracket_eq hi hl hn hK ht hl0 hy] at hh
    refine hh.trans ?_
    exact congrArg (· + R (lam t*X,y)) (along_graph (β := β) hd hl0 rfl hY ht hy hz)
  have htan := A.kinematics hi hl ht hy hl' X
  dsimp only at htan
  rw [← hY] at htan
  have hu : ((1,u.1),u.2) = (((1,2*χ*X + β*Y - d (0,1)),0) : Event) +
      d (1,0) • (((0,0),1) : Event) := by
    simp [u,drift,velocity,hamiltonian,d,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  have hw : ContDiffOn ℝ 1 w (cylinder I) := A.W_C1 hi hl
  rw [slice_derivative hw ht]
  change D ((1,u.1),u.2) = -R (lam t*X,y) * D ((0,0),1)
  rw [hu,map_add,map_smul,smul_eq_mul,split_graph]
  have ht₁ : D ((0,1),0) = -(lam t * F ((0,1),0)) * D ((0,0),1) := htan.1
  have ht₂ : D ((1,0),0) =
      -(F ((1,0),0) - 2*χ*(lam t*X)*F ((0,1),0)) * D ((0,0),1) := htan.2.1
  rw [ht₁,ht₂,hx]
  ring

/-- Pointwise one-sided transport, covering the moving sheets and their
complement using the same representative of the velocity. -/
theorem transport_residual (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hl0 : lam t ≠ 0) (hl' : HasDerivWithinAt lam (-2*χ*lam t) I t)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (hlev : ResidualEquation I e K p lam Z t ν β Ψ R)
    (z : Point) (dΨ : Point →L[ℝ] ℝ)
    (hΨ : 3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ dΨ z) :
    let w := W p lam Z
    let u := drift K (slice w t) ν χ β z dΨ
    let g := fderiv ℝ (slice w t) z
    (∀ y ∈ bands e, z.2 = y + Z ((t,lam t*z.1),y) →
      HasDerivWithinAt (fun r => slice w r z)
        (-R (lam t*z.1,y) * g (0,1) - g u) I t) ∧
    ((∀ y ∈ bands e, z.2 ≠ y + Z ((t,lam t*z.1),y)) →
      HasDerivWithinAt (fun r => slice w r z) (-g u) I t) := by
  intro w u g
  let D := fderivWithin ℝ w (cylinder I) ((t,z.1),z.2)
  have hw : ContDiffOn ℝ 1 w (cylinder I) := A.W_C1 hi hl
  have hd := (hw.differentiableOn one_ne_zero ((t,z.1),z.2)
    ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt
  have ht' : HasDerivWithinAt (fun r => slice w r z) (D ((1,0),0)) I t :=
    hd.comp_hasDerivWithinAt (t := cylinder I) t
      ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t z.1)).prodMk
        (hasDerivAt_const t z.2)).hasDerivWithinAt) (fun _ h' => ⟨⟨h',trivial⟩,trivial⟩)
  have he : D ((1,u.1),u.2) = D ((1,0),0) + g u := by
    change _ = _ + fderiv ℝ (slice w t) z u
    rw [slice_derivative hw ht]
    change _ = _ + D ((0,u.1),u.2)
    rw [← map_add]
    simp
  constructor
  · intro y hy hY
    have hr : D ((1,u.1),u.2) = -R (lam t*z.1,y) * g (0,1) :=
      A.residual_material hi hl hn hK ht hl0 hl' hm hM hlev z dΨ hΨ hy hY
    rw [← hr,he,add_sub_cancel_right]
    exact ht'
  · intro hoff
    have hz : D ((1,u.1),u.2) = 0 := by
      have hh : D = 0 := A.off_sheet hi hl ht hoff
      rw [hh]
      rfl
    rw [he] at hz
    rw [← eq_neg_of_add_eq_zero_left hz]
    exact ht'

end Admissible
end GsqgSingular.GraphLevel
