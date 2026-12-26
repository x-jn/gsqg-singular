/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetPeaks
public import GsqgSingular.PacketBudgetEndpoints

@[expose] public section

/-!
# Connecting the carrier error to the layer budget

The input to the scalar iteration is a supremum over the late window.
Here the nonlinear high-degree part is actually summed first with an
independent supremum for every frequency and every amplitude degree.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes FirstScale GraphKernel

variable {p a m : ℕ} {α ε ω Ω ρ Q t B L r r₀ lo hi c d C G γ A P l lam σ : ℝ}
    {φ : ℝ → ℝ} {Z : Carrier.Coeff} {R : coefficientData}
    {I : Type*} [Nonempty I]

theorem first_peak_source (h : FirstTest α hi d G γ L) (hf : 0 < lam) (hu : lam ≤ hi)
    (hp : p = degree (ballPower α 14))
    (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * L^(-40:ℝ) ≤ 1/2)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * (L^(-40:ℝ))⁻¹^spent z.1 z.2)
    (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    (hconst : waveConstant p a m α Ω Q ρ B R ≤ G)
    {u : I → ℝ} (hu₀ : ∀ s, 0 < u s) (hmax : ∀ s, u s ≤ L^(-78:ℝ)) :
    let r₀ := L^(-78:ℝ)
    let S := 2*Real.pi / (lam / (waveCount α L : ℝ))
    let W := peakEntry p ε ρ B r₀ a m (Carrier.form α ε ω φ p Z) u
    Summable W ∧
    G * (r₀⁻¹)^2 * (S ^ (-(α-1)) * r₀ + Real.exp (-d * L / 2)) + ∑' w, W w ≤
      L^(-periodLoss α)/2 := by
  subst p
  have hd := degree_ge (ballPower α 14)
  obtain ⟨_,_,h₁,h₂⟩ := peak_wave (p := degree (ballPower α 14)) H hω hZ hB hρ (by omega) h.1 hR hs hsize a hq hu₀ hmax
  have hL := zero_lt_one.trans_le h.1
  exact ⟨h₁,first_distinct_source h hf hu
    (h₂.trans (mul_le_mul_of_nonneg_right hconst (by positivity)))⟩

theorem moving_peak_source (h : MovingTest α lo c d C σ G γ A P l) (hc : 0 < c)
    (hlo : 0 < lo) (hlam : lo ≤ lam) (hG : 0 ≤ G)
    (hp : p = degree (ballPower α 14))
    (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * nextScale l^(-40:ℝ) ≤ 1/2)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * (nextScale l^(-40:ℝ))⁻¹^spent z.1 z.2)
    (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    (hconst : waveConstant p a m α Ω Q ρ B R ≤ G)
    {u : I → ℝ} (hu₀ : ∀ s, 0 < u s) (hmax : ∀ s, u s ≤ start l) :
    let W := peakEntry p ε ρ B (start l) a m (Carrier.form α ε ω φ p Z) u
    Summable W ∧
    distinctCost α c d G A l (∑' w, W w) ≤ sSup (sourceSet α c d G A l lam) ∧
    sSup (sourceSet α c d G A l lam) ≤ nextScale l^(-2*ballPower α 14) := by
  subst p
  have hd := degree_ge (ballPower α 14)
  obtain ⟨_,_,h₁,h₂⟩ := peak_wave (p := degree (ballPower α 14)) H hω hZ hB hρ (by omega) h.1 hR hs hsize a hq hu₀ hmax
  have hL := zero_lt_one.trans_le h.1
  exact ⟨h₁, distinct_source h hc hlo hlam hG
    (h₂.trans (mul_le_mul_of_nonneg_right hconst (by positivity))),
    (sourceSup h hc hlo hlam).2.2⟩

/-- The first and moving waves can have different derivative budgets.
The same initial logarithmic scale b works for all subsequent strips. -/
theorem coupled_threshold (ha : 1 < α) (hu : α < 2)
    (hlo : 0 < lo) (hhi : 0 < hi) (hc : 0 < c) (hd : c < d/2)
    (hC : 0 < C) (hσ : 0 < σ) (hG : 0 < G) (hγ : 0 < γ)
    (A P D₁ D₂ Ω : ℝ) (R₁ R₂ : coefficientData) :
    let p := degree (ballPower α 14)
    ∀ᶠ b : ℝ in atTop,
      FirstTest α hi d G γ (Scales.L b 0) ∧
      waveRadius p D₁ Ω R₁ * Scales.L b 0 ^ (-40:ℝ) ≤ 1/2 ∧
      ∀ i, MovingTest α lo c d C σ G γ A P (Scales.L b i) ∧
        waveRadius p D₂ Ω R₂ * nextScale (Scales.L b i) ^ (-40:ℝ) ≤ 1/2 := by
  intro p
  filter_upwards [simultaneous ha hu hlo hhi hc hd hC hσ hG hγ A P,
    Scales.eventually_all_L (wave_threshold p D₁ Ω R₁),
    Scales.eventually_all_L (tendsto_next.eventually (wave_threshold p D₂ Ω R₂))]
    with b hb h₁ h₂
  exact ⟨hb.1,(h₁ 0).2,fun i => ⟨hb.2 i,(h₂ i).2⟩⟩

end GsqgSingular.PacketBudget
