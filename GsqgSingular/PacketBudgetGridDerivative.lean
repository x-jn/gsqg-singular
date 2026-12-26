/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetDerivative
public import GsqgSingular.PacketBudgetWaveGrid

@[expose] public section

/-!
# Differentiating the lattice reconstruction in the real amplitude

This identity connects the convolution powers on the physical lattice,
the homogeneous expansion of the graph kernel and the marked jet series.
It does not require a time maximizer or a positive lower amplitude.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.VerticalJet Horizontal.Capped Set

variable {p m a : ℕ} {α ε ω Ω ρ Q K B L r r₀ : ℝ} {φ : ℝ → ℝ}
    {Z : Carrier.Coeff} {R : coefficientData} {C : ℤ → ℂ} {G : Grid}

def gridTerm (p : ℕ) (G : Grid) (C : ℤ → ℂ) (X : pairJet ε m)
    (r : ℝ) (w : ℕ × ℤ) (n : ℤ) :=
  maskPower C (powerIndex p w) (n-w.2*G.N) • amplitudeTerm (powerIndex p) X r w

def gridOutput (p : ℕ) (G : Grid) (C : ℤ → ℂ) (X : pairJet ε m)
    (x r : ℝ) (n : ℤ) :=
  GraphKernel.phase (G.freq n*x) • ∑' w, gridTerm p G C X r w n

theorem expansion_le (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C))
    (hb : ∑' n, windowCost G a K ρ C n ≤ B) (x : ℝ) : ‖expansion G C x‖ ≤ B := by
  have hs := (mask_series hK hρ hc x).1
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun n => ?_) hc).trans hb)
  rw [norm_mul,GraphKernel.norm_phase,one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (gridWeight_one G a hK hρ n)

theorem grid_to_series (H : Carrier.Region α ε ω φ) (hρ : 0 ≤ ρ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B)
    {X : pairJet ε m}
    (hX : ∀ w, value 0 (X w) = Carrier.form α ε ω φ p Z (powerIndex p w) w.2)
    (hK : 0 ≤ K) (hc : Summable (windowCost G a K ρ C))
    (hb : ∑' n, windowCost G a K ρ C n ≤ B)
    (hs : Summable (remainderMass p ε ρ B r₀ a m (Carrier.form α ε ω φ p Z)))
    (hr : |r| ≤ r₀) (x : ℝ) :
    let Y := gridOutput p G C X x r
    let V := localCoefficient p X (expansion G C x) x
    let U := amplitudeTerm (powerIndex p) V r
    (∀ n, Summable fun w => gridTerm p G C X r w n) ∧
    Summable Y ∧ Summable U ∧ ∑' n, Y n = ∑' w, U w := by
  intro Y V U
  let A := fun w => maskPower C (powerIndex p w)
  let W := fun w (_ : Unit) => amplitudeTerm (powerIndex p) X r w
  let P := remainderEntry p ε ρ B r₀ a m (Carrier.form α ε ω φ p Z)
  have h₀ := (abs_nonneg _).trans hr
  have h₁ : Summable P := (remainderEntry_total H hZ hB h₀ hs).1
  have hd (w) : 1 ≤ powerIndex p w := by unfold powerIndex; omega
  have hmag : ‖(B:ℂ)‖ ≤ B := by rw [Complex.norm_real,Real.norm_of_nonneg hB]
  have hP (w) (_ : Unit) : (∑' n, windowCost G a K ρ (A w) n) * ‖W w ()‖ ≤ P w := by
    refine (mul_le_mul (maskPower_cost hK hρ hc hb (powerIndex p w)).2
      (amplitude_limit hd X hr w) (norm_nonneg _) (pow_nonneg hB _)).trans ?_
    refine le_trans (le_of_eq ?_) (local_term_le H hX hmag hρ h₀ x a w)
    simp only [markedSize,localCoefficient,norm_smul,norm_mul,GraphKernel.norm_phase,
      one_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hB]
    ring
  obtain ⟨h₂,h₃,h₄,h₅⟩ := reconstruct (X := W) (A := A) (pitch := Prod.snd)
    hK hρ (fun w => (maskPower_cost hK hρ hc hb (powerIndex p w)).1) h₁ hP x ()
  have he (w : ℕ × ℤ) :
      (GraphKernel.phase (w.2*x) * expansion G (A w) x) • W w () = U w := by
    unfold A
    rw [maskPower_synth hK hρ hc]
    exact smul_comm _ _ _
  exact ⟨h₂,h₃,h₄.congr he,h₅.trans (tsum_congr he)⟩

theorem grid_derivative (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hρ : 0 ≤ ρ)
    (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * L^(-40:ℝ) ≤ 1/2)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * (L^(-40:ℝ))⁻¹^spent z.1 z.2)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    {X : pairJet ε m}
    (hX : ∀ w, value 0 (X w) = Carrier.form α ε ω φ p Z (powerIndex p w) w.2)
    (hK : 0 ≤ K) (hc : Summable (windowCost G a K ρ C))
    (hb : ∑' n, windowCost G a K ρ C n ≤ B) (x : ℝ) (hr : |r| ≤ L^(-78:ℝ)) :
    let Y := gridOutput p G C X x
    let V := localCoefficient p X (expansion G C x) x
    let D := derivativeTerm (powerIndex p) V r
    let r₀ := L^(-78:ℝ)
    (∀ n, Summable fun w => gridTerm p G C X r w n) ∧
    Summable (Y r) ∧ Summable D ∧
    HasDerivWithinAt (fun s => ∑' n, Y s n) (∑' w, D w) (Icc (-r₀) r₀) r ∧
    ‖∑' n, Y r n‖ + |r| * ‖∑' w, D w‖ ≤
      waveConstant p a m α Ω Q ρ B R * |r|^2 * (|r| / L^(-40:ℝ))^(p-1) := by
  intro Y V D r₀
  have hη := expansion_le hK hρ hc hb x
  have hB := (norm_nonneg _).trans hη
  have h₀ : 0 ≤ r₀ := (abs_nonneg _).trans hr
  have hM := (marked_defect H hω hZ hB hρ hp hL hR hs hsize a hq h₀ le_rfl).1
  have hrep {s} (hv : |s| ≤ r₀) := grid_to_series H hρ hZ hB hX hK hc hb hM hv x
  obtain ⟨_,h₁,h₂,h₃⟩ := amplitude_derivative H hω hZ hρ hp hL hR hs hsize hq hX hη x a hr
  obtain ⟨h₄,h₅,_,he⟩ := hrep hr
  refine ⟨h₄,h₅,h₁,h₂.congr_of_mem (fun s h => (hrep (abs_le.mpr h)).2.2.2) (abs_le.mp hr),?_⟩
  rw [he]
  exact h₃

end GsqgSingular.PacketBudget
