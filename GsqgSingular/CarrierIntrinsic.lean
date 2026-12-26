/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierFlux
public import GsqgSingular.CarrierWave

@[expose] public section

/-!
# Existence and uniqueness for the physical Taylor equation

The hypothesis on the unknown is a real, smooth, finite table on the
prescribed shells, with first row given. The mean on the even shells is
unconstrained. The time scale and the prescribed linear coefficient
come from an actual selected growing mode.
-/

noncomputable section
namespace GsqgSingular.Carrier
open Horizontal.VerticalJet Filter PacketBudget

def Comparison (α ε ω μ : ℝ) (φ : ℝ → ℝ) (p : ℕ) (f : ℝ → ℂ)
    (r₀ : ℝ) (V : Coeff) : Prop :=
  V 1 = seed ε f ∧ (∀ j k, Regular ε (V j k)) ∧
    (∀ j k, V j k ≠ 0 → 1 ≤ j ∧ j ≤ p ∧ k ∈ shell j) ∧
    (∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
      (displacement p V r (x,y):ℂ) = polynomial p V r x y) ∧
    ClassicalFlux α ε ω μ φ p V r₀

variable {α ε R ρ B L Ω c ω r₀ : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {p : ℕ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
    {f : ℝ → ℂ} {Z : Coeff}

theorem WaveAt.unique_flux (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z)
    (hp : 1 ≤ p) (hr : 0 < r₀) :
    ∃! V, Comparison α ε ω (L^(-40:ℝ)) φ p f r₀ V := by
  have _hprob := h.probability
  obtain ⟨H,hω,_,ht,_,_,hf,_,hR,s,_⟩ := w
  refine ⟨Z,⟨s.first,s.regular,?_,fun r _ x y _ => s.real H hR hf r x y,
    s.classical_flux H hR hf hp r₀⟩,?_⟩
  · intro j k hne
    obtain ⟨h₁,h₂,_,h₃⟩ := s.band H hR hne
    exact ⟨h₁,h₂,mem_shell.mpr h₃⟩
  rintro V ⟨h₁,hV,hs,he,hd⟩
  exact s.unique_classical H hR hω ht.small.1 hp hr h₁ hV hs he hd

theorem WaveAt.flux_analytic (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z)
    (hp : 1 ≤ p) (x : ℝ) {y : ℝ} (hy : y ∈ domain ε) :
    AnalyticAt ℝ (fun r => potentialChange α ω φ p Z r x y) 0 := by
  obtain ⟨H,_,_,_,_,_,hf,_,hR,s,_⟩ := w
  exact ⟨_,full_taylor H hp s.regular (s.mean H hR) (s.real H hR hf) x hy⟩

theorem intrinsic_wave (ha : 1 < α) (hb : α < 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ), Band.Scales (α-1) R ε ∧ Band.Bump ε φ ∧
    ∀ p ≥ 1, ∃ c > 0, ∀ᶠ L : ℝ in atTop,
      ∃ (ω : ℝ) (f : ℝ → ℂ), 0 < ω ∧ Band.SmoothWave ε φ (α-1) ω (L^(-40:ℝ)) f ∧
        (∀ y ∈ Band.I ε, c ≤ (f y).re) ∧
        ∀ r₀ > 0, ∃! V, Comparison α ε ω (L^(-40:ℝ)) φ p f r₀ V := by
  obtain ⟨R,ε,φ,h,s,_⟩ := wave_all ha hb
  refine ⟨R,ε,φ,s,h,?_⟩
  intro p hp
  obtain ⟨Ω,c,D,C₂,C₁,CQ,_,hc,_,hw⟩ := wave s h hp (B := 1) le_rfl (ρ := 0) le_rfl
  refine ⟨c,hc,?_⟩
  filter_upwards [hw] with L hL
  obtain ⟨ω,f,Z,w⟩ := hL.2
  have hu (r₀ : ℝ) (hr : 0 < r₀) := w.unique_flux hp hr
  obtain ⟨_,hω,_,_,_,_,hf,hpos,_⟩ := w
  exact ⟨ω,f,hω,hf,hpos,hu⟩

end GsqgSingular.Carrier
