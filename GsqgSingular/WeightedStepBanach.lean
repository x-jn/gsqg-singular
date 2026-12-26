/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSourceMass
public import GsqgSingular.WeightedStepGrid
public import GsqgSingular.PropagatorSourceInverse
public import GsqgSingular.PropagatorMovingSpace

@[expose] public section

/-!
# The inverse between the two weighted Banach spaces

The source uses its original time interval and the output lives on the
fixed clock. The exact graph and source norms give the sharp estimate.
The ordinary operator norm is also controlled independently of the
grid denominator and the cutoff.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open Horizontal.Capped (Grid Space coeff finite_coeff)
open LateGraph (observation)
open scoped ENNReal LateGraph.Moving

variable {α ε R s δ L P f Q S H C D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    [IsProbabilityMeasure (density φ)]
    {T : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    (h : SelectedAt w σ T U Y L f S F) (hd : DiscardScale L P f Q S H s D)
    (G : Grid) (K : ℝ) (b c : ℕ)

def SelectedAt.cappedCLM :
    Space G (ENNReal.ofReal K) hd.weights (domain ε) M →L[ℂ]
    Space G (ENNReal.ofReal K) (GraphExtension.full (hd.output α b c)).W (domain ε) M :=
  h.gridCLM (u := -(Q^2)) (hd.start.2.trans (neg_nonpos.mpr hd.duration.le))
    G K (ENNReal.ofReal K) (ENNReal.ofReal K) hd.weights (GraphExtension.full (hd.output α b c)).W

theorem SelectedAt.capped_coeff
    (N : Space G (ENNReal.ofReal K) hd.weights (domain ε) M) (j : ℤ) :
    coeff (h.cappedCLM hd G K b c N) j = latticePath G K F (coeff N) (-(Q^2)) j :=
  h.gridCLM_coeff (u := -(Q^2)) (hd.start.2.trans (neg_nonpos.mpr hd.duration.le))
    G K _ _ hd.weights (GraphExtension.full (hd.output α b c)).W N j

theorem SelectedAt.capped_norm (hK : 0 ≤ K)
    (N : Space G (ENNReal.ofReal K) hd.weights (domain ε) M) :
    graphSeminorm ((GraphExtension.full (hd.output α b c)).Z (observation w σ M))
        G (ENNReal.ofReal K) (h.cappedCLM hd G K b c N) =
      ∑' j, movingMass w σ L P f Q S H b c (G.freq j)
        (latticePath G K F (coeff N) (-(Q^2)) j) := by
  rw [graphSeminorm_eq]
  refine tsum_congr fun j => ?_
  rw [h.capped_coeff]
  exact movingMass_exact w σ hd b c _ _ _ (lattice_cap G hK F (coeff N) (-(Q^2)) j)

theorem SelectedAt.capped_bound (hK : 0 ≤ K)
    (N : Space G (ENNReal.ofReal K) hd.weights (domain ε) M)
    (hb : MassEstimate w σ G K F (coeff N) L P f Q S H D C b c) :
    graphSeminorm ((GraphExtension.full (hd.output α b c)).Z (observation w σ M))
        G (ENNReal.ofReal K) (h.cappedCLM hd G K b c N) ≤
      C * sourceNorm w K L P f Q S H D b c G (coeff N) := by
  rw [h.capped_norm hd G K b c hK]
  exact hb.2

theorem SelectedAt.capped_operator_norm (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hb : ∀ N : Space G (ENNReal.ofReal K) hd.weights (domain ε) M,
      MassEstimate w σ G K F (coeff N) L P f Q S H D C b c) :
    ‖h.cappedCLM hd G K b c‖ ≤
      (GraphExtension.full (hd.output α b c)).jetCost M * (C * sourceCost M L P S H D) := by
  let A := GraphExtension.full (hd.output α b c)
  have hA := moving_compare G (ENNReal.ofReal K) A (observation w σ M)
  refine (h.cappedCLM hd G K b c).opNorm_le_bound
    (mul_nonneg hA.lower_pos.le (mul_nonneg hC (sourceCost_nonneg hd M))) fun N => ?_
  have hh := (finite_source w hd hK b c (finite_coeff N)).2
  rw [(finite_coeff N).norm,(Horizontal.Capped.hasSum_weight N).tsum_eq] at hh
  have ht := (h.capped_bound hd G K b c hK N (hb N)).trans
    (mul_le_mul_of_nonneg_left hh hC)
  exact (hA.lower _).trans ((mul_le_mul_of_nonneg_left ht hA.lower_pos.le).trans_eq
    (by simp only [A,mul_assoc]))

end GsqgSingular.WeightedStep

