/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSolve

@[expose] public section

/-!
# Uniform radius from the vertical size of the finite polynomial

The fixed polynomial degree p and the first vertical coefficient
bounds determine the threshold in L. At order m+1 the auxiliary
parameter t is then chosen from the finite higher-order budget.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Finset Filter Horizontal Horizontal.VerticalJet GraphKernel

variable {p m : ℕ} {α ε ω Ω μ B L T r : ℝ} {φ : ℝ → ℝ} {Z : Carrier.Coeff}
    {Q : ℕ → ℝ} {R : coefficientData}

def liftedSize (p : ℕ) (Ω : ℝ) (R : coefficientData) (m : ℕ) (z : ℕ × ℤ) :=
  pitchFactor Ω p (m+1) * R m z

def waveRadius (p : ℕ) (B Ω : ℝ) (R : coefficientData) :=
  firstRadius p B (liftedSize p Ω R 0)

def highFactor (p : ℕ) (B Ω : ℝ) (R : coefficientData) (m : ℕ) :=
  max 1 (inputRadius p B (liftedSize p Ω R m))

theorem lifted_nonneg (Ω : ℝ) (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (m : ℕ) (z) (hz : z ∈ Carrier.pairs p) :
    0 ≤ liftedSize p Ω R m z := by
  exact mul_nonneg (by unfold pitchFactor; positivity) (hR m z hz)

theorem one_le_high (p : ℕ) (B Ω : ℝ) (R : coefficientData) (m : ℕ) :
    1 ≤ highFactor p B Ω R m := le_max_left _ _

theorem lifted_entry (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hμ : 0 < μ) (hu : μ ≤ 1) {u : pairJet ε (m+1)}
    {z : ℕ × ℤ} (hz : z ∈ Carrier.pairs p) (hR : 0 ≤ R m z)
    (hval : value 0 (u z) = Z z.1 z.2)
    (hsize : amplitudeSize ε Z (m+1) z ≤ R m z * μ⁻¹^spent z.1 z.2) :
    entry ω u z ≤ inputEnvelope (liftedSize p Ω R m) μ z := by
  have h : amplitudeSize ε Z (m+1) z ≤ R m z * μ⁻¹^(z.1-1) :=
    hsize.trans (mul_le_mul_of_nonneg_left (split_power hμ hu).1 hR)
  refine (entry_size H hω hz hval).trans ?_
  unfold inputEnvelope liftedSize
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by unfold pitchFactor; positivity)

theorem wave_input (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω) (hB : 0 ≤ B)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hμ : 0 < μ) (hu : μ ≤ 1)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * μ⁻¹^spent z.1 z.2)
    {u : pairJet ε (m+1)} (hval : ∀ z ∈ Carrier.pairs p, value 0 (u z) = Z z.1 z.2) :
    ∑ z ∈ Carrier.pairs p, (B*μ)^z.1 *
      mixedEntry (Nat.succ_pos m) (highFactor p B Ω R m) ω u z ≤ waveRadius p B Ω R * μ := by
  refine mixed_input (Y := liftedSize p Ω R m) (Nat.succ_pos m) hμ hB
    (one_le_high p B Ω R m) (le_max_right _ _) ?_ ?_
  · intro z hz
    exact lifted_entry (u := fun w => firstJet (Nat.succ_pos m) (u w)) (m := 0)
      H hω hμ hu hz (hR 0 z hz) ((firstJet_value _ _).trans (hval z hz)) (hsize 0 z hz)
  · exact fun z hz => lifted_entry H hω hμ hu hz (hR m z hz) (hval z hz) (hsize m z hz)

theorem wave_threshold (p : ℕ) (B Ω : ℝ) (R : coefficientData) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ waveRadius p B Ω R * L^(-40:ℝ) ≤ 1/2 :=
  threshold _

end GsqgSingular.PacketBudget
