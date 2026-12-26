/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrierScale

@[expose] public section

/-!
# Cutoff bounds for the chosen finite wave on both clocks

The profile and degree are fixed first. The scale is then chosen once
for the frozen-wave construction, the two amplitude regimes and every
index set of times. The output is the actual difference of finite-range
graph potentials. The two input graphs use live and frozen amplitudes.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Horizontal.Capped

variable {p m a : ℕ} {α ε R c A Ω B ρ : ℝ}
    {φ χ : ℝ → ℝ}

theorem controlled_windows (s : Band.Scales (α-1) R ε) (hφ : Band.Bump ε φ)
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
          Extracted G a m K ρ χ η (radius α 20 l) α ε φ σ r Z p (epsilon l^3) := by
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
  exact (packet_extract H hZ hz hreal hm hQ hχ hχb hχ₀ hχ₁
    hΓ hσ (fun t => (ht t).2) hK hρ hΔ hd hmask hmass hfreq hfirst hη hD hsize
    hμ hμ₀ hr (fun t => (ht t).1.trans hW) (fun t => (ht t).1) hs).mono hbound

theorem carrier_windows (s : Band.Scales (α-1) R ε) (hφ : Band.Bump ε φ)
    (hp : 1 ≤ p) (hm : 0 < m) (a : ℕ)
    (hc : 0 < c) (hA : 0 < A) (hΩ : 1 ≤ Ω) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ (V c₀ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < V ∧ 0 < c₀ ∧ (∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) ∧
      ∀ᶠ l : ℝ in atTop,
        ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
          Carrier.WaveAt α ε R ρ (max 1 (2*B)) (nextScale l) V c₀ φ hφ p D C₂ C₁ CQ ω f Z ∧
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
              Extracted G a m K ρ χ η (radius α 20 l) α ε φ σ r Z p (epsilon l^3) := by
  obtain ⟨V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,hw⟩ :=
    Carrier.wave (α := α) s hφ hp (le_max_left 1 (2*B)) hρ
  have h₀ := controlled_windows s hφ hm a hc hA hΩ hB hρ hD
  refine ⟨V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,?_⟩
  filter_upwards [tendsto_next.eventually hw,h₀] with l hL hbudget
  obtain ⟨ω,f,Z,hsol⟩ := hL.2
  refine ⟨ω,f,Z,hsol,?_⟩
  obtain ⟨H,_,_,_,_,_,_,_,_,hZ,hsize,_,hband,hreal,_⟩ := hsol
  have hz (j) : Z j 0 = 0 := by
    by_contra hn
    exact (hband j 0 hn).2.2.1 rfl
  exact hbudget ω Z H hZ.regular hz hreal hsize

end GsqgSingular.PacketBudget
