module

public import GsqgSingular.PropagatorMovingSpace

@[expose] public section

/-! # Uniform extension of the physical lattice output

The sum here uses the exact energy discount. For the projected path
the cap does not alter the exponent at any active frequency. The
cost of extending every active path to the left is paid with the
initial support alone.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving observation)
open WeightedStep (Course Family energyMap sqrt_energyMap common extend_on
  latticePath lattice_high lattice_out projected projected_out labels_finite integrand_zero
  movingMass movingV movingJ)
open scoped ENNReal LateGraph.Moving

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {α ε R L P f Q S h s D : ℝ} {M : ℕ} {φ : ℝ → ℝ}
    (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)

namespace GraphExtension

theorem clamp_common (A : Moving) (u : Course ε M A.a) :
    u.comp (clamp A) = common (-(A.Q^2)) u := by
  refine ContinuousMap.ext fun t => ?_
  change u (clamp A t) = WeightedStep.extend u (max A.a t.val)
  rw [max_comm]
  exact (extend_on u (clamp A t).property).symm

theorem selected_mode (A : Moving) (ha : A.a < -A.S) (k : ℝ) (u : Course ε M A.a)
    (hu : 7/2 < |k| → WeightedStep.extend u A.a = 0) :
    graphIntegrand (energyMap w σ M) A.L A.radius A.v A.w k (common (-(A.Q^2)) u) ≤
      Real.exp (A.base*(7/2)) * graphIntegrand (energyMap w σ M) A.L A.radius A.v A.w k u := by
  let O := observation w σ M
  let ι := energyMap w σ M
  have hι : ∀ x, Real.sqrt 2 * ‖ι x‖ = ‖O.embed x‖ := sqrt_energyMap w σ
  have hz (hk : 7/2 < height ∞ k) : u (left A) = 0 :=
    (extend_on u (left A).property).symm.trans (hu (hk.trans_le (height_le _ _)))
  have he := mode_bound A O ha (by norm_num : (0:ℝ) ≤ 7/2) u hz
  rw [moving_graphMode ι (full A) O hι (height_top k),
    moving_graphMode ι A O hι (height_top k)] at he
  let V : Course ε M (-(A.Q^2)) → ℝ := graphIntegrand ι A.L A.radius A.v A.w k
  exact (congrArg V (clamp_common A u).symm).trans_le he

end GraphExtension

theorem projected_extension (H : DiscardScale L P f Q S h s D) (hs : s < -S)
    (b c : ℕ) (G : Grid) (K : ℝ) (F : Family ε M s) (N : ℤ → Course ε M s)
    (hz : ∀ k X, 7/2 < |k| → WeightedStep.extend (F k X) s = 0) :
    let X := projected G K F N
    let Y := latticePath G K F N (-(Q^2))
    let U := fun j => graphIntegrand (energyMap w σ M) L (movingRadius f P Q S)
      (movingV L Q h S b) (movingJ α L Q h S c) (G.freq j) (X j)
    let V := fun j => movingMass w σ L P f Q S h b c (G.freq j) (Y j)
    Summable U ∧ Summable V ∧
      (∑' j, V j) ≤ Real.exp (baseRadius f P*(7/2)) * ∑' j, U j := by
  intro X Y U V
  have hu : Summable U := by
    apply summable_of_ne_finset_zero (s := (labels_finite G K).toFinset)
    intro j hj
    unfold U X
    rw [projected_out G K F N (j := j) (by simpa using hj),
      integrand_zero (H.start.2.trans (neg_nonpos.mpr H.duration.le))]
  have hv : Summable V := by
    apply summable_of_ne_finset_zero (s := (labels_finite G K).toFinset)
    intro j hj
    unfold V Y movingMass
    rw [lattice_out G K F N (j := j) (by simpa using hj),
      integrand_zero (neg_nonpos.mpr (sq_nonneg Q))]
  refine ⟨hu,hv,(hv.tsum_le_tsum ?_ (hu.mul_left (Real.exp (baseRadius f P*(7/2))))).trans_eq
    (tsum_mul_left ..)⟩
  intro j
  have he := GraphExtension.selected_mode w σ (H.output α b c) hs (G.freq j) (X j)
    (lattice_high G K F N hz j)
  change graphIntegrand (energyMap w σ M) L (H.output α b c).radius
    (movingV L Q h S b) (movingJ α L Q h S c) (G.freq j) (Y j) ≤
    Real.exp ((H.output α b c).base*(7/2)) *
      graphIntegrand (energyMap w σ M) L (H.output α b c).radius
        (movingV L Q h S b) (movingJ α L Q h S c) (G.freq j) (X j) at he
  rw [H.output_radius,H.output_base] at he
  exact he

end GsqgSingular.Propagator
