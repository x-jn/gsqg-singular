/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripTail

@[expose] public section

/-!
# Uniform constants for the full carrier and its first pair

The constants are computed from the coefficient budget alone.
They do not depend on the time interval, spacing or chosen
representatives.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
    {ν : Measure ℝ} {Z : Coeff} {p : ℕ} {r : C(T, ℝ)}
    {α ε ω μ Ω ρ B K r₀ U : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {D : coefficientData}

/-- The input from the finite-dimensional homological equations. -/
def Entries (p : ℕ) (ε μ : ℝ) (Z : Coeff) (D : coefficientData) : Prop :=
  ∀ b, ∀ z ∈ pairs p, amplitudeSize ε Z (b+1) z ≤ D b z * μ⁻¹^spent z.1 z.2

def tailCost (Ω ρ : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :=
  let X := spaceWeight ρ m (D m)
  restCost Ω m (finiteCost 2 p 1 (upperMass X)) (finiteCost 3 p 1 (firstMass X))

def totalCost (Ω ρ : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :=
  leadCost Ω ρ m D + tailCost Ω ρ p D m

theorem tailCost_nonneg (hΩ : 0 ≤ Ω) (ρ : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :
    0 ≤ tailCost Ω ρ p D m := restCost_nonneg hΩ _ _ _

theorem totalCost_nonneg (hΩ : 0 ≤ Ω) (ρ : ℝ) (p : ℕ) (D : coefficientData) (m : ℕ) :
    0 ≤ totalCost Ω ρ p D m :=
  add_nonneg (leadCost_nonneg hΩ _ _ _) (tailCost_nonneg hΩ _ _ _ _)

theorem tail_estimate (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω μ φ) (hp : 1 ≤ p)
    (hd : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (hsize : Entries p ε μ Z D)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hμ : 0 < μ) (hr₀ : 0 ≤ r₀) (hm : r₀ ≤ μ) (hU : 1 ≤ U) (hu : μ⁻¹^2 * r₀ ≤ U)
    (hK : 0 ≤ K)
    (hr : ∀ j : ℕ, 2 ≤ j → ∀ t, |r t|^j / W.w t ≤ K * r₀^j) :
    ‖wave W hν m s.regular r p - wave W hν m s.regular r 1‖ ≤
      tailCost Ω ρ p D m * U * (K * r₀^2) := by
  obtain ⟨h₂,h₁⟩ := weighted_finite_wave H s.regular zero_le_one hd hsize hμ hr₀ hm ρ m m
  exact tail_bounded hν m s.regular H.small H.upper (s.mean H res) hω hΩ hρ
    hp le_rfl hK hr₀ hr hU hu h₂ h₁

theorem strip_estimates (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω μ φ) (hp : 1 ≤ p)
    (hd : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (hsize : Entries p ε μ Z D)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hμ : 0 < μ) (hr₀ : 0 ≤ r₀) (hm : r₀ ≤ μ) (hU : 1 ≤ U)
    (hu : μ⁻¹^2 * r₀ ≤ U) (ha : U*r₀ ≤ 1)
    (hw : ∀ t, W.w t = 1) (hr : ∀ t, |r t| ≤ r₀) :
    let w := wave W hν m s.regular r p
    let v := wave W hν m s.regular r 1
    ‖v‖ ≤ leadCost Ω ρ m D * r₀ ∧
      ‖w-v‖ ≤ tailCost Ω ρ p D m * U * r₀^2 ∧
      ‖w‖ ≤ totalCost Ω ρ p D m * r₀ := by
  intro w v
  have hv : ‖v‖ ≤ leadCost Ω ρ m D * r₀ :=
    pair_bounded hν m s.regular H.small H.upper (s.mean H res) hsize hp hω hΩ hρ
      hr₀ (fun t => by rw [hw t, div_one]; exact hr t)
  have ht := tail_estimate hν m s H res hp hd hsize hω hΩ hρ hμ hr₀ hm hU hu
    zero_le_one (r := r) (fun j _ t => by rw [one_mul]; exact weight_one hw hr j t)
  rw [one_mul] at ht
  exact ⟨hv,ht,wave_bounded (tailCost_nonneg hΩ _ _ _ _) hr₀ ha hv ht⟩

omit [CompactSpace T] in
theorem quadratic_envelope (hr₀ : 0 < r₀) (hm : ∀ t, |r t| ≤ r₀)
    (hw : ∀ t, |r t|^2 ≤ W.w t) (j : ℕ) (hj : 2 ≤ j) (t : T) :
    |r t|^j / W.w t ≤ (r₀^2)⁻¹ * r₀^j := by
  refine (weight_power 2 hw hm hj t).trans_eq ?_
  rw [show r₀^j = r₀^2 * r₀^(j-2) by rw [← pow_add,Nat.add_sub_of_le hj],
    inv_mul_cancel_left₀ (by positivity : r₀^2 ≠ 0)]

theorem normalized_tail (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω μ φ) (hp : 1 ≤ p)
    (hd : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (hsize : Entries p ε μ Z D)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hμ : 0 < μ) (hr₀ : 0 < r₀) (hm : r₀ ≤ μ)
    (hU : 1 ≤ U) (hu : μ⁻¹^2 * r₀ ≤ U)
    (hw : ∀ t, |r t|^2 ≤ W.w t) (hr : ∀ t, |r t| ≤ r₀) :
    ‖wave W hν m s.regular r p - wave W hν m s.regular r 1‖ ≤
      tailCost Ω ρ p D m * U := by
  have ht := tail_estimate hν m s H res hp hd hsize hω hΩ hρ hμ hr₀.le hm hU hu
    (by positivity) (quadratic_envelope hr₀ hr hw)
  rwa [inv_mul_cancel₀ (by positivity : r₀^2 ≠ 0), mul_one] at ht

end GsqgSingular.Carrier.Lift
