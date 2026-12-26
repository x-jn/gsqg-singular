/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzShear
public import GsqgSingular.LateGraphShear

@[expose] public section

/-!
# Pointwise evaluation of the lattice shear
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

open scoped ComplexConjugate
namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

variable {G : Grid} {K ε α : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    {P : Moving} (w : Propagator.StripProfile α ε φ)

theorem value_product (u v : Jet (domain ε) m) (y : domain ε) :
    value 0 (prodCLM (domain ε) m u v) y = value 0 u y * value 0 v y := by
  simp only [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)]
  exact coordCLM_zero_prod (domain ε) m y _ _

theorem shear_coeff (B : C(P.Time,ℝ)) (u : P.Paths G K (domain ε) m) (j : ℤ) (t : P.Time) :
    coeff ((Moving.vertical (Moving.shear w m B)).act G K u) j t =
      (B t:ℂ) • prodCLM (domain ε) m (w.heightJet m) (coeff u j t) := by
  rw [Moving.Diagonal.coefficient]
  change prodCLM (domain ε) m ((B t:ℂ) • w.heightJet m) (coeff u j t) = _
  rw [map_smul,smul_apply]


theorem shear_value (B : C(P.Time,ℝ)) (u : P.Paths G K (domain ε) m)
    (j : ℤ) (t : P.Time) (y : domain ε) :
    value 0 (coeff ((Moving.vertical (Moving.shear w m B)).act G K u) j t) y =
      ((B t * y.val : ℝ):ℂ) * value 0 (coeff u j t) y := by
  rw [Moving.Diagonal.coefficient]
  change value 0 (prodCLM _ m (Moving.shear w m B t) (coeff u j t)) y = _
  rw [value_product]
  refine congrArg (· * value 0 (coeff u j t) y) ?_
  rw [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)]
  exact Moving.shear_apply w m B t y

end GsqgSingular.LateAnalytic
