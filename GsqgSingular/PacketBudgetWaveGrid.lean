/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetReconstruct

@[expose] public section

/-!
# The localized high-degree defect on the moving grid

Only the cost of the original window is assumed. Its powers are genuine
products, and the two absolutely convergent series have identical values
in the Banach space of vertical jets. The estimate takes the supremum in
time before summing over the grid.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped

variable {T : Type*} [Nonempty T] {p m a : ℕ}
    {α ε ω Ω ρ Q K B L r₀ : ℝ} {φ : ℝ → ℝ} {Z : Carrier.Coeff}
    {R : coefficientData} {u : T → ℝ} {d : ℕ → ℝ}

def localSeries (p : ℕ) (X : pairJet ε m) (d : ℕ → ℝ) (r₀ : ℝ) (u : T → ℝ)
    (η : ℝ → ℂ) (x : ℝ) (t : T) (w : ℕ × ℤ) :=
  (GraphKernel.phase (w.2*x) * η x ^ powerIndex p w) • normalizedJet p X d r₀ u w t

theorem localized_defect (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 < B) (hρ : 0 ≤ ρ)
    (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * L^(-40:ℝ) ≤ 1/2)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * (L^(-40:ℝ))⁻¹^spent z.1 z.2)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    (hu : ∀ s, 0 < u s) (hmax : ∀ s, u s ≤ L^(-78:ℝ))
    (hd : ∀ j, |d j| ≤ 1+(j:ℝ)) {X : pairJet ε m}
    (hX : ∀ w, value 0 (X w) = Carrier.form α ε ω φ p Z (powerIndex p w) w.2)
    (G : Grid) (hK : 0 ≤ K) {C : ℤ → ℂ} {η : ℝ → ℂ}
    (hc : Summable (windowCost G a K ρ C))
    (hb : ∑' n, windowCost G a K ρ C n ≤ B)
    (hη : ∀ x, expansion G C x = η x) :
    let r₀ := L^(-78:ℝ)
    let F := masked p G (maskPower C) X d r₀ u
    (∀ n t, Summable (fun w => ‖F w n t‖) ∧ Summable (fun w => F w n t)) ∧
    (∀ n, BddAbove (Set.range fun t => ‖∑' w, F w n t‖)) ∧
    Summable (spreadPeak (gridWeight G a K ρ) F) ∧
    (∑' n, spreadPeak (gridWeight G a K ρ) F n) ≤ waveConstant p a m α Ω Q ρ B R * L^defect p ∧
    ∀ x t,
      let Y := fun n => GraphKernel.phase (G.freq n*x) • ∑' w, F w n t
      let U := localSeries p X d r₀ u η x t
      Summable Y ∧ Summable U ∧ ∑' n, Y n = ∑' w, U w := by
  intro r₀ F
  obtain ⟨h₁,h₂,h₃,h₄⟩ := localize_tail (C := maskPower C)
    H hω hZ hB hρ hp hL hR hs hsize hq hu hmax hd hX G hK
    (fun j _ => maskPower_cost hK hρ hc hb j)
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  intro x t Y U
  let P := peakEntry p ε ρ B r₀ a m (Carrier.form α ε ω φ p Z) u
  let A := fun w => maskPower C (powerIndex p w)
  let V := normalizedJet p X d r₀ u
  have h₀ : 0 < r₀ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  obtain ⟨hdd,_,hp₀,_⟩ := peak_wave H hω hZ hB.le hρ hp hL hR hs hsize a hq hu hmax
  have hP (w) (s) : (∑' n, windowCost G a K ρ (A w) n) * ‖V w s‖ ≤ P w := by
    have h₅ := normalizedJet_le H h₀ hu hB hd hX hdd w s
    have h₆ : 1 ≤ spatial ρ a w.2 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
        (one_le_pow₀ (one_le_P zero_le_one _))
    refine (mul_le_mul_of_nonneg_right
      (maskPower_cost hK hρ hc hb (powerIndex p w)).2 (norm_nonneg _)).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hB _)).mp
      ((le_mul_of_one_le_left (norm_nonneg _) h₆).trans h₅)
  obtain ⟨_,hy,hz,he⟩ := reconstruct (pitch := Prod.snd) hK hρ
    (fun w => (maskPower_cost hK hρ hc hb (powerIndex p w)).1) hp₀ hP x t
  have heq (w : ℕ × ℤ) : (GraphKernel.phase (w.2*x) * expansion G (A w) x) • V w t = U w := by
    unfold A
    rw [maskPower_synth hK hρ hc,hη x]
    rfl
  exact ⟨hy,hz.congr heq,he.trans (tsum_congr heq)⟩

end GsqgSingular.PacketBudget
