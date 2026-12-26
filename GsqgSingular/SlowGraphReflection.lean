/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelPotential
public import GsqgSingular.Horizontal.VerticalSmooth

@[expose] public section

/-!
# Reflection of the actual graph potential

The primitive changes sign under simultaneous reflection of its two
arguments. After reflecting both integration variables the odd density
contributes the second sign. No differentiability at the singular
horizontal section is used.
-/

noncomputable section
set_option maxHeartbeats 550000
open Set MeasureTheory
namespace GsqgSingular.SlowGraph
open Horizontal.VerticalJet

variable {κ : ℝ → ℝ → ℝ} {p ρ : ℝ → ℝ} {f : Field} {ε : ℝ}

theorem reflect_mem {y : ℝ} (hy : y ∈ domain ε) : -y ∈ domain ε := by
  rcases hy with hy|hy
  · exact Or.inr ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · exact Or.inl ⟨by linarith [hy.2], by linarith [hy.1]⟩

def reflect (y : domain ε) : domain ε := ⟨-y.val, reflect_mem y.property⟩

@[simp] theorem reflect_value (y : domain ε) : (reflect y).val = -y.val := rfl

@[simp] theorem reflect_reflect (y : domain ε) : reflect (reflect y) = y :=
  Subtype.ext (neg_neg _)

def Symmetric (κ : ℝ → ℝ → ℝ) : Prop := ∀ r v, κ (-r) (-v) = κ r v

theorem symmetric_full (α c : ℝ) : Symmetric (GraphKernel.potential α c) := by
  intro r v
  simp [GraphKernel.potential]

theorem symmetric_cutoff (h : Function.Even ρ) (d α c : ℝ) :
    Symmetric (GraphKernel.cutoff ρ d α c) := by
  intro r v
  simp only [GraphKernel.cutoff, neg_div, h _, symmetric_full α c r v]

theorem Symmetric.primitive (h : Symmetric κ) (r v : ℝ) :
    GraphKernel.primitive κ (-r) (-v) = -GraphKernel.primitive κ r v := by
  have he : (∫ x in (0:ℝ)..v, κ (-r) (-x)) = ∫ x in (0:ℝ)..v, κ r x := by
    simp only [h _ _]
  rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm] at he
  simpa only [GraphKernel.primitive, neg_neg] using congrArg Neg.neg he


theorem separation_reflect (h : Function.Odd f) (L : ℝ) (z : Point) (r y : ℝ) :
    GraphLevel.separation L f (-z) (-r,-y) =
      -GraphLevel.separation L f z (r,y) := by
  have he : ((-z).1 - L*(-r),-y) = -(z.1 - L*r,y) := by
    apply Prod.ext
    · change -z.1 - L * -r = -(z.1-L*r)
      ring
    · rfl
  rw [GraphLevel.separation, GraphLevel.separation, he, h _, h _]
  change -z.2 - -y + -f z - -f (z.1 - L*r,y) = _
  ring

theorem Symmetric.potential_even (hk : Symmetric κ)
    (hp : Function.Odd p) (hf : Function.Odd f) (L : ℝ) :
    Function.Even (GraphLevel.graphPotential κ L p f) := by
  intro z
  unfold GraphLevel.graphPotential
  refine congrArg Neg.neg ?_
  conv_lhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  dsimp only
  conv_lhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [hp y, separation_reflect hf, hk.primitive, neg_mul_neg]

theorem graphPotential_constant (κ : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (L x y : ℝ) :
    GraphLevel.graphPotential κ L p 0 (x,y) =
      GraphLevel.graphPotential κ L p 0 (0,y) := rfl

end GsqgSingular.SlowGraph
