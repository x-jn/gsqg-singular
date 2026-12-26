/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrierWindows
public import GsqgSingular.PacketBudgetLate

@[expose] public section

/-!
# The actual finite wave and the first periodic cutoff

The profile is fixed before the degree and every analytic weight.
A single lower bound on the starting scale handles every layer.
The wave, the signed grid and the Gevrey cutoff are constructed for
the same scale. Both time regimes use the same carrier and cutoff.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes
open LateGraph (CutBound eta)

theorem carrier_late {α : ℝ} (ha : 1 < α) (hu : α < 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (hφ : Band.Bump ε φ), Band.Scales (α-1) R ε ∧
    ∀ (M a m : ℕ) (H C ρ c A Ω : ℝ),
      0 < m → 0 ≤ H → 0 ≤ C → 0 < ρ → 0 < c → 0 < A → 1 ≤ Ω →
      let p := degree (ballPower α M)
      ∃ (B c₁ V c₀ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
        0 < B ∧ 0 < c₁ ∧ 0 < V ∧ 0 < c₀ ∧ (∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) ∧
        ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
          let l := Scales.L b i
          let G := LateGraph.grid H l
          let Δ := radius α 30 l
          let K := cap C l
          CutBound G Δ 0 (a+m+1) K ρ B c₁ ∧
          ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
            Carrier.WaveAt α ε R ρ (max 1 (2*B)) (nextScale l) V c₀ φ hφ p D C₂ C₁ CQ ω f Z ∧
            ∀ χ : ℝ → ℝ, Measurable χ → (∀ s, |χ s| ≤ 1) →
              (∀ s, |s| ≤ 1/2 → χ s = 1) → (∀ s, χ s ≠ 0 → |s| ≤ 1) →
              ∀ (S : Type*) [Nonempty S] (σ r : S → ℝ),
                (∀ t, 0 ≤ σ t) → (∀ t, 0 < r t) →
                ((∀ t, r t ≤ edge c l ∧ σ t ≤ q l ^ A) ∨
                  (∀ t, r t ≤ start l ∧ σ t ≤ Ω)) →
                Extracted G a m K ρ χ (eta G Δ 0) (radius α 20 l)
                  α ε φ σ r Z p (epsilon l^3) := by
  obtain ⟨R,ε,hε,h⟩ := Band.scales_exist (show α-1 ∈ Set.Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  have s := h ε hε le_rfl
  refine ⟨R,ε,φ,hφ,s,?_⟩
  intro M a m H C ρ c A Ω hm hH hC hρ hc hA hΩ p
  have hp : 1 ≤ p := (by decide : 1 ≤ 2).trans (degree_ge (ballPower α M))
  obtain ⟨B,c₁,hB,hc₁,ht⟩ := LateGraph.pk_cut ha hu hH hC hρ
  obtain ⟨V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,hw⟩ := carrier_windows s hφ hp hm a hc hA hΩ
    (hB (a+m+1)).le hρ.le
  refine ⟨B (a+m+1),c₁,V,c₀,D,C₂,C₁,CQ,hB _,hc₁,hV,hc₀,hD,?_⟩
  filter_upwards [Scales.eventually_all_L hw,Scales.eventually_all_L ht] with b hb ht i
  intro l G Δ K
  obtain ⟨ω,f,Z,hWave,hExt⟩ := hb i
  have hcut := ht i (a+m+1) 0 (Nat.zero_le _)
  have hK : 0 ≤ K := sq_nonneg _
  obtain ⟨hs,hb₀,hf,hb₁,hη⟩ := cut_zero hK hρ.le (hB _).le hcut
  refine ⟨hcut,ω,f,Z,hWave,?_⟩
  intro χ hχ hχb hχ₀ hχ₁
  exact hExt G K (LateGraph.etaCoeff G Δ 0) (eta G Δ 0) χ hK hχ hχb hχ₀ hχ₁
    hs hb₀ hf hb₁ hη

end GsqgSingular.PacketBudget
