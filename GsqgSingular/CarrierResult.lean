/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierWave
public import GsqgSingular.CarrierUniformChoice
public import GsqgSingular.CarrierCoefficient
public import GsqgSingular.CarrierSmooth
public import GsqgSingular.CarrierWindow
public import GsqgSingular.CarrierRelative

@[expose] public section

/-!
# The finite wave and its initial traces

The wave, uniqueness statement, primitive and traces refer to the same
coefficients. The trace constants are independent of the frequency,
the time of observation and the cutoff within the stated derivative ball.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal.VerticalJet PacketBudget Filter

variable {α ε R ρ B L Ω c ω : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {p : ℕ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
    {f : ℝ → ℂ} {Z V : Coeff}

namespace WaveAt
variable (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z)

include w

theorem core :
    let μ := L^(-40:ℝ)
    Region α ε ω φ ∧ 0 < ω ∧ ω ≤ Ω ∧ 0 < μ ∧ μ ≤ 1 ∧
    Band.SmoothWave ε φ (α-1) ω μ f ∧ Resolves α ε ω μ φ ∧
    Solution α ε ω μ φ f p Z ∧ Controlled p ε μ Z D := by
  have hprob := h.probability
  obtain ⟨H,hω,hω',ht,_,_,hf,_,hr,hs,hc,_⟩ := w
  exact ⟨H,hω,hω',ht.small.1,ht.small.2,hf,hr,hs,hc⟩


theorem unique (hp : 1 ≤ p) {r₀ : ℝ} (hr : 0 < r₀) (h₁ : V 1 = seed ε f)
    (hV : ∀ j k, Regular ε (V j k))
    (hs : ∀ j k, V j k ≠ 0 → 1 ≤ j ∧ j ≤ p ∧ k ∈ harmonics j)
    (he : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
      (displacement p V r (x,y):ℂ) = polynomial p V r x y)
    (hd : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
      ω*L^(-40:ℝ)*r * deriv (fun t => displacement p V t (x,y)) r =
        ω * deriv (fun t => potentialChange α ω φ p V r t y -
          (truncationError α ε ω φ p V r t y).re) x) : V = Z := by
  obtain ⟨H,_,_,_,_,_,hr',s,_⟩ := w.core
  exact s.unique_actual H hr' hp hr h₁ hV hs he hd

theorem primitive (hD : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z)
    {m : ℕ} {Q : ℝ}
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    (σ : ℝ) (a : ℕ) {U r : ℝ} (hU : 0 ≤ U) (hr : 0 ≤ r) (hr' : r ≤ L^(-40:ℝ)) :
    let μ := L^(-40:ℝ)
    finiteCost 2 p (U*r) (fun j => formNorm ε σ a m (bundle α ε ω φ p Z) j +
      μ * formNorm ε σ a m (prim α ε ω μ φ p Z) j) ≤
      finiteCost 2 p U (primitiveCost p Ω α Q σ D a m) * r^2 := by
  obtain ⟨H,hω,hω',hμ,hu,_,hr'',s,hc⟩ := w.core
  exact s.primitive_tail H hr'' hω hω' hμ hu hD hc hq σ a hU hr hr'


theorem initial (hD : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z)
    {m : ℕ} {Q T r : ℝ} {η : ℝ → ℝ}
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    (hη : Cutoff η (m+1) T) (hr : 0 ≤ r) (hr' : r ≤ L^(-40:ℝ)) :
    let G := displacement p Z r
    let F := localizedDerivative p (prim α ε ω (L^(-40:ℝ)) φ p Z) η r
    ContDiffOn ℝ m G (Set.univ ×ˢ domain ε) ∧
    ContDiffOn ℝ m F (Set.univ ×ˢ domain ε) ∧
    ∀ a b : ℕ, a+b ≤ m → ∀ x, ∀ y ∈ domain ε,
      ‖mixed ε a b G x y‖ + ‖mixed ε a b F x y‖ ≤
        (waveTraceCost p m D + primitiveTraceCost p m Ω α Q T D) * r := by
  obtain ⟨H,hω,hω',hμ,hu,_,hr'',s,hc⟩ := w.core
  have hg := s.displacement_trace H hr'' hμ hu hD hc hr hr' m
  have hf := s.primitive_trace H hr'' hω hω' hμ hu hD hc hr hr' hq hη
  refine ⟨hg.1,hf.1,?_⟩
  intro a b hab x y hy
  rw [add_mul]
  exact add_le_add (hg.2 a b hab x y hy) (hf.2 a b hab x y hy)

end WaveAt


/-- Uniformity of the strip and of all time-zero constants. In particular
neither the derivative order nor the bound of the cutoff imposes any
new lower threshold on L. -/
theorem finite_wave (ha : 1 < α) (hb : α < 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (h : Band.Bump ε φ), Band.Scales (α-1) R ε ∧
      ∀ (M : ℕ) (ρ B : ℝ), 0 ≤ ρ → 1 ≤ B →
      let p := PacketBudget.degree (ballPower α M)
      ∃ (Ω c : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ)
        (K : ℕ → ℝ → ℝ),
        0 < Ω ∧ 0 < c ∧ (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
        ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Coeff),
          WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z ∧
          ∀ (m : ℕ) (T : ℝ) (η : ℝ → ℝ), Cutoff η (m+1) T →
          ∀ r ∈ Set.Icc (0:ℝ) (L^(-40:ℝ)),
          let G := displacement p Z r
          let F := localizedDerivative p (prim α ε ω (L^(-40:ℝ)) φ p Z) η r
          ContDiffOn ℝ m G (Set.univ ×ˢ domain ε) ∧
          ContDiffOn ℝ m F (Set.univ ×ˢ domain ε) ∧
          ∀ a b : ℕ, a+b ≤ m → ∀ x, ∀ y ∈ domain ε,
            ‖mixed ε a b G x y‖ + ‖mixed ε a b F x y‖ ≤ K m T * r := by
  obtain ⟨R,ε,φ,h,s,hs⟩ := wave_all ha hb
  refine ⟨R,ε,φ,h,s,?_⟩
  intro M ρ B hρ hB p
  choose Q hq using fun m : ℕ => GraphKernel.signed_profileJet h (m+1)
  obtain ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hD,hw⟩ := hs M ρ B hρ hB
  let K (m : ℕ) (T : ℝ) := waveTraceCost p m D + primitiveTraceCost p m Ω α (Q m) T D
  refine ⟨Ω,c,D,C₂,C₁,CQ,K,hΩ,hc,hD,?_⟩
  filter_upwards [hw] with L hL
  obtain ⟨ω,f,Z,w⟩ := hL.2
  exact ⟨hL.1,ω,f,Z,w,fun m _ _ hη _ hr => w.initial hD (hq m) hη hr.1 hr.2⟩

end GsqgSingular.Carrier
