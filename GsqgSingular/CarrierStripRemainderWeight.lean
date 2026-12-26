/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripRemainder
public import GsqgSingular.CarrierStripTransfer

@[expose] public section

/-!
# The positive omitted tail with a quadratic time weight

The time envelope is bounded shell by shell. The squared amplitude in
the original error estimate pays for the entire change in time weight.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ ρ Ω B r₀ C : ℝ} {m p : ℕ} {ν : Measure ℝ} {W : Weights T}
    {r : C(T, ℝ)} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}

theorem normalized_degree (hν : Integers ν) (m : ℕ) {j : ℕ}
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hB : 1 ≤ B) (hr₀ : 0 < r₀) (hw : ∀ t, |r t|^2 ≤ W.w t)
    (hr : ∀ t, |r t| ≤ r₀) (hj : 2 ≤ j) :
    ‖shellWave W hν m hZ r j‖ ≤ (1+Ω)^m * (r₀^2)⁻¹ *
      (r₀^j * weighted B (formNorm ε ρ m m Z) j) := by
  refine (norm_shellWave hν m hZ h₀ hε hω hΩ hρ (by positivity)
    (quadratic_envelope hr₀ hr hw j hj)).trans ?_
  rw [← mul_assoc, mul_assoc ((1+Ω)^m * (r₀^2)⁻¹),weighted]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_mul_of_one_le_left (shell_nonneg hZ h₀ hε m ρ j)
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hB))

theorem normalized_omitted (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (hp : 1 ≤ p)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hB : 1 ≤ B) (hr₀ : 0 < r₀) (hw : ∀ t, |r t|^2 ≤ W.w t)
    (hr : ∀ t, |r t| ≤ r₀)
    (hs : Summable (remainderMass p ε ρ B r₀ m m (form α ε ω φ p Z)))
    (hu : ∑' i, remainderMass p ε ρ B r₀ m m (form α ε ω φ p Z) i ≤ C * r₀^2) :
    Summable (fun i => ‖omitted W hν m s H r i‖) ∧
      ‖∑' i, omitted W hν m s H r i‖ ≤ (1+Ω)^m * C := by
  let a := remainderMass p ε ρ B r₀ m m (form α ε ω φ p Z)
  have hb (i : ℕ) : ‖omitted W hν m s H r i‖ ≤ (1+Ω)^m * (r₀^2)⁻¹ * a i :=
    normalized_degree hν m (s.potential H) H.small H.upper hω hΩ hρ hB hr₀ hw hr
      (by omega : 2 ≤ i+(p+1))
  have hsum := hs.mul_left ((1+Ω)^m * (r₀^2)⁻¹)
  have hi := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hsum
  refine ⟨hi,(norm_tsum_le_tsum_norm hi).trans ((hi.tsum_le_tsum hb hsum).trans ?_)⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  rw [mul_assoc,mul_left_comm ((r₀^2)⁻¹),inv_mul_cancel₀ (by positivity),mul_one]

end GsqgSingular.Carrier.Lift
