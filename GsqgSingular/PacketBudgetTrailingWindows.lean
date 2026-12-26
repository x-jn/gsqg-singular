/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrierScale
public import GsqgSingular.PacketBudgetTrailing

@[expose] public section

/-!
# The two amplitude regimes after removal of the fundamental linear term

All masks, vertical data and clocks use the same bounds as the full series.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Horizontal.Capped

variable {p m a : ℕ} {α ε R c A Ω B ρ : ℝ}
    {φ χ : ℝ → ℝ}

theorem trailing_windows (hp : 1 ≤ p) (s : Band.Scales (α-1) R ε) (hφ : Band.Bump ε φ)
    (hm : 0 < m) (a : ℕ)
    (hc : 0 < c) (hA : 0 < A) (hΩ : 1 ≤ Ω) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    {D : coefficientData} (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) :
    ∀ᶠ l : ℝ in atTop, ∀ (ω : ℝ) (Z : Carrier.Coeff),
      Carrier.Region α ε ω φ → (∀ j k, Carrier.Regular ε (Z j k)) →
      (∀ j, Z j 0 = 0) → (∀ u x y, (Carrier.displacement p Z u (x,y) : ℂ) =
        Carrier.polynomial p Z u x y) → Carrier.Controlled p ε (nextScale l ^ (-40:ℝ)) Z D →
      ∀ (G : Grid) (K : ℝ) (C : ℤ → ℂ) (η χ : ℝ → ℝ),
        0 ≤ K → Measurable χ → (∀ s, |χ s| ≤ 1) →
        (∀ s, |s| ≤ 1/2 → χ s = 1) → (∀ s, χ s ≠ 0 → |s| ≤ 1) →
        Summable (windowCost G (a+m+1) K ρ C) →
        (∑' k, windowCost G (a+m+1) K ρ C k) ≤ B →
        Summable (windowCost G (a+m+1) K ρ (freqWindow G C)) →
        (∑' k, windowCost G (a+m+1) K ρ (freqWindow G C) k) ≤ B / radius α 30 l →
        expansion G C = (fun x => (η x:ℂ)) →
        ∀ (S : Type*) [Nonempty S] (σ r : S → ℝ),
          (∀ t, 0 ≤ σ t) → (∀ t, 0 < r t) →
          ((∀ t, r t ≤ edge c l ∧ σ t ≤ q l ^ A) ∨
            (∀ t, r t ≤ start l ∧ σ t ≤ Ω)) →
          UniformError G a m K ρ ε σ r
            (fun v b => trailingError χ (radius α 20 l) α φ v Z p b η) (epsilon l^3) := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet hφ m
  have ha : 1 < α := by linarith only [s.exponent.1]
  have hu : α < 2 := by linarith only [s.exponent.2]
  have h₀ := carrier_room ha hu hc hA hΩ hB (hQ.profile (Nat.zero_le m)).nonneg hD a m ρ
  filter_upwards [h₀] with l hbudget ω Z H hZ hz hreal hsize
  intro G K C η χ hK hχ hχb hχ₀ hχ₁ hmask hmass hfreq hfirst hη S _ σ r hσ hr hcase
  obtain ⟨hd,hΔ,hμ,hμ₀,hroom⟩ := hbudget
  obtain ⟨W,Γ,hpair,ht⟩ : ∃ W Γ : ℝ,
      ((W = edge c l ∧ Γ = q l ^ A) ∨ (W = start l ∧ Γ = Ω)) ∧
      ∀ t, r t ≤ W ∧ σ t ≤ Γ := by
    rcases hcase with hi|hj
    · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,hi⟩
    · exact ⟨_,_,Or.inr ⟨rfl,rfl⟩,hj⟩
  obtain ⟨hΓ,hW,hs,hbound⟩ := hroom W Γ hpair
  exact (trailing_extract hp H hZ hz hreal hm hQ hχ hχb hχ₀ hχ₁
    hΓ hσ (fun t => (ht t).2) hK hρ hΔ hd hmask hmass hfreq hfirst hη hD hsize
    hμ hμ₀ hr (fun t => (ht t).1.trans hW) (fun t => (ht t).1) hs).mono hbound

end GsqgSingular.PacketBudget
