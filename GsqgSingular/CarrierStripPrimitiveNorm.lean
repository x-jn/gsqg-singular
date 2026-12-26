/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripTransfer
public import GsqgSingular.CarrierStripPrimitive

@[expose] public section

/-!
# A quadratic estimate for the moving primitive

The time envelope is taken before the sum over harmonics. The constant
for the potential has no inverse power of the small spectral parameter.
Multiplying the primitive by μ gives the same estimate.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
    {S α ε ω μ Ω ρ C : ℝ} {m p : ℕ} {ν : Measure ℝ} {V : Weights (Time.J S)}
    {Z U X : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {r : C(T, ℝ)}

theorem finiteCost_add_mul (p : ℕ) (a b : ℝ) (X Y : ℕ → ℝ) :
    finiteCost 2 p a (fun j => X j + b * Y j) =
      finiteCost 2 p a X + b * finiteCost 2 p a Y := by
  unfold finiteCost
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold weighted; ring

theorem norm_tail_pair (hν : Integers ν) (m : ℕ)
    (hX : ∀ j k, Regular ε (X j k)) (hU : ∀ j k, Regular ε (U j k))
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hp : 1 ≤ p)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hμ : 0 < μ) (hw : ∀ t, |r t|^2 ≤ W.w t) (hr : ∀ t, |r t| ≤ μ)
    (hb : finiteCost 2 p (1*μ) (fun j => formNorm ε ρ m m X j +
      μ * formNorm ε ρ m m U j) ≤ C * μ^2) :
    ‖tail W hν m hX r p‖ + μ * ‖tail W hν m hU r p‖ ≤ (1+Ω)^m * C := by
  have hx := norm_tail_sum hν m hX h₀ hε hω hΩ hρ hp (B := 1) le_rfl
    (by positivity) hμ.le (quadratic_envelope hμ hr hw)
  have hu := norm_tail_sum hν m hU h₀ hε hω hΩ hρ hp (B := 1) le_rfl
    (by positivity) hμ.le (quadratic_envelope hμ hr hw)
  refine (add_le_add hx (mul_le_mul_of_nonneg_left hu hμ.le)).trans ?_
  rw [mul_left_comm μ,← mul_add,← finiteCost_add_mul]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [mul_assoc, mul_left_comm ((μ^2)⁻¹),inv_mul_cancel₀ (by positivity),mul_one]

theorem norm_moving_pair (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (hp : 1 ≤ p)
    (hω : ∀ t, ω ≤ V.ω t) (hscale : ∀ t, V.ω t ≤ Ω) (hΩ : 0 ≤ Ω)
    (hρ : ∀ t, V.ρ t ≤ ρ) (hμ : 0 < μ)
    {r : C(Time.J S, ℝ)} (hw : ∀ t, |r t|^2 ≤ V.w t) (hr : ∀ t, |r t| ≤ μ)
    (hb : finiteCost 2 p (1*μ) (fun j => formNorm ε ρ m m (bundle α ε ω φ p Z) j +
      μ * formNorm ε ρ m m (prim α ε ω μ φ p Z) j) ≤ C * μ^2) :
    ‖movingPrimitive hν m s H hω r‖ +
      μ * ‖tail V hν m (s.prim_regular H) r p‖ ≤ (1+Ω)^m * C :=
  (add_le_add (movingPrimitive_norm hν m s H hω r) le_rfl).trans
    (norm_tail_pair hν m (s.bundle_regular H) (s.prim_regular H)
      H.small H.upper hp hscale hΩ hρ hμ hw hr hb)

end GsqgSingular.Carrier.Lift
