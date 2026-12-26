/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepLattice
public import GsqgSingular.Horizontal.LatticeConvergence

@[expose] public section

/-!
# Finite assembly of operators on coefficient paths

The output time interval can differ from the input interval. This
lemma only asserts boundedness at fixed scales and grid. The sharper
uniform estimates use the weighted source and graph sums instead.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000

namespace GsqgSingular.WeightedStep

open Set
open Horizontal (Weights)
open Horizontal.Capped Horizontal.VerticalJet
open scoped ENNReal

variable {ε s u : ℝ} {M m : ℕ}
    (G : Grid) (K : ℝ) (J H : ℝ≥0∞)
    (V : Weights (Icc s (0:ℝ))) (W : Weights (Icc u (0:ℝ)))
    (T : ℤ → Course ε M s →L[ℂ] Course ε m u)

def insertCLM (j : ℤ) : Course ε m u →L[ℂ] Space G H W (domain ε) m :=
  ⟨place G H W j,place_continuous G H W j⟩

def splice : Space G J V (domain ε) M →L[ℂ] Space G H W (domain ε) m :=
  ∑ j ∈ (labels_finite G K).toFinset, (insertCLM G H W j).comp
    ((T j).comp (atIndex G J V (domain ε) M j))

theorem splice_apply (X : Space G J V (domain ε) M) :
    splice G K J H V W T X = ∑ j ∈ (labels_finite G K).toFinset,
      place G H W j (T j (coeff X j)) := by
  unfold splice
  generalize (labels_finite G K).toFinset = A
  induction A using Finset.induction_on with
  | empty => simp
  | insert j I hj hI =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact congrArg (fun y => place G H W j (T j (coeff X j)) + y) hI

theorem splice_coeff (X : Space G J V (domain ε) M) (i : ℤ) :
    coeff (splice G K J H V W T X) i =
      (labels G K).indicator (fun j => T j (coeff X j)) i := by
  classical
  rw [splice_apply,coeff,map_sum]
  change (∑ j ∈ (labels_finite G K).toFinset,
    coeff (place G H W j (T j (coeff X j))) i) = _
  simp only [coeff_place,Finset.sum_ite_eq,(labels_finite G K).mem_toFinset,indicator]

end GsqgSingular.WeightedStep

