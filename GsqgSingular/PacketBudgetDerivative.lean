/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetDifferentiation
public import GsqgSingular.PacketBudgetLocalize

@[expose] public section

/-!
# An actual amplitude derivative for the omitted localized potential

The error is differentiated as a function with values in the vertical
jet space. The same constant bounds the error and the amplitude times
its derivative. At zero the result does not require a division by the
amplitude. At the ends of the interval the derivative is one-sided.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.VerticalJet GraphKernel Set

variable {p m a : ℕ} {α ε ω Ω ρ Q K B L r ξ x : ℝ}
    {φ : ℝ → ℝ} {Z F : Carrier.Coeff} {R : coefficientData}

def localCoefficient (p : ℕ) (X : pairJet ε m) (η : ℂ) (x : ℝ) (w : ℕ × ℤ) :=
  (phase (w.2*x) * η^powerIndex p w) • X w

theorem local_term_le (H : Carrier.Region α ε ω φ)
    {X : pairJet ε m} (hX : ∀ w, value 0 (X w) = F (powerIndex p w) w.2)
    {η : ℂ} (hη : ‖η‖ ≤ B) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (x : ℝ) (a : ℕ) (w : ℕ × ℤ) :
    markedSize (powerIndex p) (localCoefficient p X η x) r w ≤
      remainderEntry p ε ρ B r a m F w := by
  let j := powerIndex p w
  have h₀ : 1 ≤ spatial ρ a w.2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
      (one_le_pow₀ (one_le_P zero_le_one _))
  have hB := (norm_nonneg _).trans hη
  change (1+(j:ℝ))*r^j*‖(phase (w.2*x) * η^j) • X w‖ ≤
    r^j * ((1+(j:ℝ))*B^j * (spatial ρ a w.2 * Carrier.size ε m (F (powerIndex p w) w.2)))
  rw [← hX w,Carrier.size_value H.small H.upper,norm_smul,norm_mul,norm_phase,one_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hη j)
    (le_mul_of_one_le_left (norm_nonneg (X w)) h₀) (norm_nonneg _) (pow_nonneg hB j))
    (by positivity : 0 ≤ (1+(j:ℝ))*r^j)).trans_eq ?_
  ring

theorem local_marked (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hρ : 0 ≤ ρ)
    (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * L^(-40:ℝ) ≤ 1/2)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * (L^(-40:ℝ))⁻¹^spent z.1 z.2)
    (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    {X : pairJet ε m}
    (hX : ∀ w, value 0 (X w) = Carrier.form α ε ω φ p Z (powerIndex p w) w.2)
    {η : ℂ} (hη : ‖η‖ ≤ B) (x : ℝ) (a : ℕ) (hr : 0 ≤ r) (hr₀ : r ≤ L^(-78:ℝ)) :
    let M := markedSize (powerIndex p) (localCoefficient p X η x) r
    Summable M ∧ ∑' w, M w ≤ waveConstant p a m α Ω Q ρ B R * r^2 * (r/L^(-40:ℝ))^(p-1) := by
  intro M
  have hB := (norm_nonneg _).trans hη
  obtain ⟨hm,hb,_⟩ := marked_defect H hω hZ hB hρ hp hL hR hs hsize a hq hr hr₀
  obtain ⟨hw,he⟩ := remainderEntry_total H hZ hB hr hm
  have hh := local_term_le H hX hη hρ hr x a
  have hn (w) : 0 ≤ M w := by unfold M markedSize; positivity
  have hM := Summable.of_nonneg_of_le hn hh hw
  exact ⟨hM,(hM.tsum_le_tsum hh hw).trans (he.trans_le hb)⟩

theorem amplitude_derivative (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hρ : 0 ≤ ρ)
    (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * L^(-40:ℝ) ≤ 1/2)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * (L^(-40:ℝ))⁻¹^spent z.1 z.2)
    (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    {X : pairJet ε m}
    (hX : ∀ w, value 0 (X w) = Carrier.form α ε ω φ p Z (powerIndex p w) w.2)
    {η : ℂ} (hη : ‖η‖ ≤ B) (x : ℝ) (a : ℕ) (hr : |r| ≤ L^(-78:ℝ)) :
    let V := localCoefficient p X η x
    let U := amplitudeTerm (powerIndex p) V
    let D := derivativeTerm (powerIndex p) V
    let r₀ := L^(-78:ℝ)
    Summable (U r) ∧ Summable (D r) ∧
    HasDerivWithinAt (fun s => ∑' w, U s w) (∑' w, D r w) (Icc (-r₀) r₀) r ∧
    ‖∑' w, U r w‖ + |r| * ‖∑' w, D r w‖ ≤
      waveConstant p a m α Ω Q ρ B R * |r|^2 * (|r| / L^(-40:ℝ))^(p-1) := by
  intro V U D r₀
  have h₀ : 0 < r₀ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have h₁ := (local_marked H hω hZ hρ hp hL hR hs hsize hq hX hη x a h₀.le le_rfl).1
  have h₂ := (local_marked H hω hZ hρ hp hL hR hs hsize hq hX hη x a (abs_nonneg _) hr).2
  have hd (w) : 1 ≤ powerIndex p w := by unfold powerIndex; omega
  obtain ⟨hu,hv,he⟩ := graded_derivative hd h₀ h₁ hr
  exact ⟨hu,hv,he,(graded_sum hd h₀ h₁ hr).2.2.trans h₂⟩

end GsqgSingular.PacketBudget
