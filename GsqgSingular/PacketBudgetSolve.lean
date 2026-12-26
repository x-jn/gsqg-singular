/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSize

@[expose] public section

/-!
# Quantitative coefficient induction for the actual nonlinear potential

The remaining analytic input is a bound on the linear homological inverses.
The index b denotes norm order b+1. Constants can grow with b and p.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Finset Filter Horizontal Horizontal.VerticalJet GraphKernel

variable {p b : ℕ} {α ε ω Ω μ B L T r : ℝ} {φ : ℝ → ℝ} {Z : Carrier.Coeff}
    {Q : ℕ → ℝ} {K base : coefficientData} {next : orderShift}

def solvedWeight (p : ℕ) (Ω α : ℝ) (Q : ℕ → ℝ) (K : coefficientData)
    (next : orderShift) : kernelData :=
  fun b z n v =>
    K b z * kernelWeight p Ω α (next b z + 1) (Q (next b z)) n v

def solvedCost (p : ℕ) (Ω α : ℝ) (Q : ℕ → ℝ) (K base : coefficientData)
    (next : orderShift) : coefficientData :=
  envelope p base (solvedWeight p Ω α Q K next) next p

theorem solved_weight_nonneg (ha : 1 < α) (hb : α < 2)
    (hQ : ∀ b, 0 ≤ Q b) (hK : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ K b z)
    (next : orderShift) (b : ℕ) (z) (hz : z ∈ Carrier.pairs p) (n : ℕ) (v : Carrier.Word n) :
    0 ≤ solvedWeight p Ω α Q K next b z n v :=
  mul_nonneg (hK b z hz) (kernelWeight_nonneg ha hb p _ (hQ _) n v)

theorem solved_nonneg (ha : 1 < α) (hb : α < 2)
    (hQ : ∀ b, 0 ≤ Q b) (hK : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ K b z)
    (hbase : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ base b z) (next : orderShift) (b : ℕ) :
    ∀ z ∈ Carrier.pairs p, 0 ≤ solvedCost p Ω α Q K base next b z :=
  envelope_nonneg next hbase
    (fun a z hz n _ v _ => solved_weight_nonneg ha hb hQ hK next a z hz n v) p b

theorem component_mul (p j : ℕ) (k : ℤ) (c : ℝ) (W : wordCost)
    (X : ℕ × ℤ → ℝ) :
    c * componentMass p j k (productMass W X) =
      componentMass p j k (productMass (fun n v => c * W n v) X) := by
  simp only [componentMass,productMass,mul_sum,mul_assoc]

theorem solved_bound (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hq : ∀ b, ProfileJet ε (b+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) (Q b))
    (hK : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ K b z)
    (hbase : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ base b z)
    (hμ : 0 < μ) (hu : μ ≤ 1) (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (h₀ : ∀ b, ∀ z ∈ Carrier.pairs p, z.1 = 1 → amplitudeSize ε Z (b+1) z ≤ base b z)
    (hlin : ∀ b, ∀ z ∈ Carrier.pairs p, 2 ≤ z.1 →
      amplitudeSize ε Z (b+1) z ≤ μ⁻¹^inverseLoss z.2 *
        (K b z * amplitudeSize ε (Carrier.form α ε ω φ p Z) (next b z + 1) z)) (b : ℕ) :
    ∀ z ∈ Carrier.pairs p, amplitudeSize ε Z (b+1) z ≤
      solvedCost p Ω α Q K base next b z * μ⁻¹^spent z.1 z.2 := by
  have hQ (a : ℕ) : 0 ≤ Q a := ((hq a).profile (Nat.zero_le _)).nonneg
  let X := fun a => amplitudeSize ε Z (a+1)
  let W := solvedWeight p Ω α Q K next
  have hstep (a : ℕ) (z) (hz : z ∈ Carrier.pairs p) (hj : 2 ≤ z.1) :
      X a z ≤ μ⁻¹^inverseLoss z.2 *
        componentMass p z.1 z.2 (productMass (W a z) (X (next a z))) := by
    refine (hlin a z hz hj).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (mul_le_mul_of_nonneg_left
      (size_form H hω (Nat.succ_pos _) (hq (next a z)) hZ p z.1 z.2)
      (hK a z hz)).trans_eq (component_mul _ _ _ _ _ _)
  intro z hz
  refine envelope_bound hμ hu hbase
    (fun a w hw n _ v _ => solved_weight_nonneg H.ha H.hb hQ hK next a w hw n v)
    (fun _ w _ => (hZ w.1 w.2).size_nonneg H.small H.upper)
    h₀ hstep p b z hz ?_
  exact (Carrier.mem_pairs.mp hz).2.1.trans (Nat.le_succ _)

end GsqgSingular.PacketBudget
