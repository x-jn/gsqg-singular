/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagateOrderTime
public import GsqgSingular.OffPropagateOrderLattice

@[expose] public section

/-! # Explicit dependence on the excess Sobolev order -/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.OffCenter.Order

open Galerkin LogTriad UniformDecay

open SharpTrain
open scoped Real

variable {α β g t T : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- A finite coefficient even as the excess order g decreases to zero. -/
def gapConstant (g : ℝ) : ℝ :=
  1536 * Real.sqrt (((1 + annulusError) * g + 3 * π) * Real.exp (2*g/3))

theorem gapConstant_continuous : Continuous gapConstant := by
  unfold gapConstant
  fun_prop

theorem gapConstant_zero : gapConstant 0 = 1536 * Real.sqrt (3*π) := by
  simp [gapConstant]

private theorem price_le (hu : α ≤ 2) (hg : 0 < g) (β : ℝ) (f : Field) :
    (3/2) * Real.sqrt g * loss α β (1+β+g/3) (1+β+g) f ≤
      gapConstant g * (2-α) * Real.sqrt (square (1+β+g) f) := by
  have hμ : 1 + β < 1 + β + g/3 := lt_add_of_pos_right _ (by positivity)
  have hD : Real.sqrt g * embedding β (1+β+g/3) ≤
      Real.sqrt ((1 + annulusError) * g + 3 * π) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt hg.le]
    refine (mul_le_mul_of_nonneg_left (embedding_square_le hμ) hg.le).trans_eq ?_
    rw [add_sub_cancel_left]
    field_simp
  have hc : 0 ≤ (1 + annulusError) * g + 3 * π :=
    add_nonneg (mul_nonneg (add_nonneg zero_le_one annulusError_pos.le) hg.le) (by positivity)
  rw [loss,show 1+β+g-(1+β+g/3) = 2*g/3 by ring,
    Real.sqrt_mul (Real.exp_pos _).le,gapConstant,Real.sqrt_mul hc]
  have h := mul_le_mul_of_nonneg_right hD (show 0 ≤ 1536 * Real.sqrt (Real.exp (2*g/3)) *
      (2-α) * Real.sqrt (square (1+β+g) f) from
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (Real.sqrt_nonneg _))
  linarith only [h]

/-- The factor g times its square root is explicit. Taking β=α gives
the strict range above 1+α, while β=2 gives a simultaneous lower bound
for all exponents in the singular interval. -/
theorem necessary_gap (ha : 1 < α) (hu : α ≤ 2) (hb : α ≤ β) (hg : 0 < g)
    (hs : 1+β+g ≤ 5) (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (ht : t ∈ Ico 0 T) :
    g * Real.sqrt g ≤ gapConstant g * (2-α) * Real.sqrt (square (1+β+g) (θ t)) * (T-t) := by
  have h := necessary (μ := 1+β+g/3) ha hu hb (by linarith only [hg])
    (by linarith only [hg]) hs hm hT ht
  have h' := mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ (3/2) * Real.sqrt g by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (price_le hu hg β (θ t)) (sub_nonneg.mpr ht.2.le))
  linarith only [h']

theorem lifespan_gap (ha : 1 < α) (hu : α ≤ 2) (hb : α ≤ β) (hg : 0 < g)
    (hs : 1+β+g ≤ 5) (hf : SmoothPeriodic f) :
    ENNReal.ofReal (g * Real.sqrt g) /
        ENNReal.ofReal (gapConstant g * (2-α) * Real.sqrt (square (1+β+g) f)) ≤
      lifetime α f := by
  apply bound_of_finite ha hu hf (mul_pos hg (Real.sqrt_pos.mpr hg))
  intro T θ u hm hT hT₀ hi
  simpa only [hi,sub_zero] using necessary_gap ha hu hb hg hs hm hT
    (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,hT₀⟩)

end GsqgSingular.OffCenter.Order
