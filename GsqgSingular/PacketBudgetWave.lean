/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetDefect

@[expose] public section

/-!
# Joint estimates in the Fourier norms of the finite wave theorem

All coefficients in the bounds refer to actual vertical representatives.
The zeroth vertical norm follows from the first one on the same strips.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Finset Filter Horizontal Horizontal.VerticalJet GraphKernel

variable {p n m a j : ℕ} {α ε ω Ω ρ Q t B L r μ : ℝ}
    {φ : ℝ → ℝ} {Z : Carrier.Coeff} {R : coefficientData}

def spaceWeight (ρ : ℝ) (a : ℕ) (X : ℕ × ℤ → ℝ) (z : ℕ × ℤ) :=
  spatial ρ a z.2 * X z

theorem spatial_nonneg (ρ : ℝ) (a : ℕ) (k : ℤ) : 0 ≤ spatial ρ a k :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (P_nonneg zero_le_one _) _)

theorem weighted_finite_wave (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * μ⁻¹^spent z.1 z.2)
    (hμ : 0 < μ) (hr : 0 ≤ r) (hu : r ≤ μ) (ρ : ℝ) (a m : ℕ) :
    let X := spaceWeight ρ a (amplitudeSize ε Z m)
    let A := spaceWeight ρ a (R m)
    finiteCost 2 p (B*r) (upperMass X) ≤ finiteCost 2 p B (upperMass A) * r^2 ∧
    finiteCost 2 p (B*r) (firstMass X) ≤ finiteCost 3 p B (firstMass A) * μ⁻¹^2 * r^3 := by
  intro X A
  refine split_tail hB hμ hr hu
    (fun z hz => mul_nonneg (spatial_nonneg _ _ _) (hR m z hz)) ?_
  intro z hz
  have ht := Carrier.size_mono H.small H.upper (hZ z.1 z.2) (Nat.le_succ m)
  exact (mul_le_mul_of_nonneg_left (ht.trans (hsize m z hz)) (spatial_nonneg ρ a z.2)).trans_eq
    (mul_assoc _ _ _).symm

theorem formNorm_mono (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) {m' : ℕ} (hl : m ≤ m') (a j : ℕ) :
    formNorm ε ρ a m Z j ≤ formNorm ε ρ a m' Z j :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (Carrier.size_mono H.small H.upper (hZ j k) hl) (spatial_nonneg ρ a k)

theorem waveConstant_nonneg (ha : 1 < α) (hb : α < 2) (hQ : 0 ≤ Q)
    (p a m : ℕ) (Ω ρ B : ℝ) (R : coefficientData) :
    0 ≤ waveConstant p a m α Ω Q ρ B R := by
  have h₀ := one_le_high p (B * Real.exp ρ) Ω R m
  have h₁ := scale_nonneg ha hb (m+1) hQ
  unfold waveConstant
  exact PacketBudget.majorant_nonneg _ _ (by positivity) _

theorem marked_defect (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * L^(-40:ℝ) ≤ 1/2)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * (L^(-40:ℝ))⁻¹^spent z.1 z.2)
    (a : ℕ) (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    (hr : 0 ≤ r) (hr₀ : r ≤ L^(-78:ℝ)) :
    let w := remainderMass p ε ρ B r a m (Carrier.form α ε ω φ p Z)
    Summable w ∧
    ∑' i, w i ≤ waveConstant p a m α Ω Q ρ B R * r^2 * (r/L^(-40:ℝ))^(p-1) ∧
    waveConstant p a m α Ω Q ρ B R * r^2 * (r/L^(-40:ℝ))^(p-1) ≤
      waveConstant p a m α Ω Q ρ B R * r^2 * L^defect p := by
  intro w
  obtain ⟨h₁,h₂⟩ := weighted_wave_remainder H hω hZ hB hρ hp hL hR hs hsize a hq hr hr₀
  have h₃ (i : ℕ) : w i ≤
      remainderMass p ε ρ B r a (m+1) (Carrier.form α ε ω φ p Z) i := by
    unfold w remainderMass weighted
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (formNorm_mono H (fun _ _ => H.form_regular (fun j _ k => hZ j k)) (Nat.le_succ m) a _)
      (by positivity)) (by positivity)
  have hw : Summable w := Summable.of_nonneg_of_le
    (remainderMass_nonneg H hZ hB hr a m p) h₃ h₁
  exact ⟨hw,(hw.tsum_le_tsum h₃ h₁).trans h₂,ratio_to_defect
    (waveConstant_nonneg H.ha H.hb (hq.profile (Nat.zero_le _)).nonneg _ _ _ _ _ _ _) hL hr hr₀⟩

end GsqgSingular.PacketBudget
