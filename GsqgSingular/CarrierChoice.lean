/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrescribed
public import GsqgSingular.HyperplaneNormalized

@[expose] public section

/-!
# A single frequency and a single normalized principal vector

The first harmonic of the real nonlinear approximation is identified as
an element of the very same graph space as the moving linear solution.
The choice works before the moving schedule is specified.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Hyperplane MeasureTheory Set Filter
open PacketBudget (coefficientData)
open scoped ComplexConjugate RealInnerProductSpace
open Band (Scales Space both density SmoothWave JetBound Bump)
open FirstScale (duration)

variable {α ε R ρ B c₀ : ℝ} {φ : ℝ → ℝ} {p : ℕ}

theorem matched_wave (s : Scales (α-1) R ε) (h : Bump ε φ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hρ : 0 ≤ ρ) (E : ℝ) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    have _hprob := h.probability
    ∃ c > 0, ∃ (A : ℕ → ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      ∃ (l : ℝ) (x y : Space (density φ)) (z : ℝ) (f : ℝ → ℂ) (Z : Coeff),
        let g := graphMap s h.profile (z • growing x y)
        WaveAt α ε R ρ B L R c φ h p D C₂ C₁ CQ l f Z ∧
        Tuned (density φ) (α-1) R (scaleMu L) l ∧ ⟪Band.e (density φ),x⟫ = 1 ∧
        Band.Mode (density φ) (α-1) l 0 (scaleMu L) x y ∧
        Band.sigma (density φ) (α-1) l 0 = l * scaleMu L ∧
        z < 0 ∧ SmoothWave ε φ (α-1) l (scaleMu L) f ∧
        (∀ u ∈ Band.I ε, c ≤ (f u).re) ∧ (∀ m, JetBound ε f m (A m)) ∧
        ((g : ℝ → ℂ) =ᵐ[both (density φ)] -f) ∧
        ((g : ℝ → ℂ) =ᵐ[both (density φ)] Z 1 1) ∧
        Real.sqrt 2 * c ≤ ‖g‖ ∧ ‖g‖ ≤ Real.sqrt 2 ∧
        ∀ {a : ℝ} {lam β : ℝ → ℝ}
          (v : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam β),
        let w := clockSchedule v (scaleQ_pos L)
        let r₀ := (L ^ 78)⁻¹
        let Y := modeTerminal x y
        let P := principalProjection x y
        ∃ X : ℝ → FullGraph (density φ),
          w.GraphPrincipal s h.profile zero_le_one P Y g r₀ X ∧
          (∀ U, w.GraphPrincipal s h.profile zero_le_one P Y g r₀ U → EqOn U X (Icc a 0)) ∧
          (∀ r, ∀ᵐ u ∂both (density φ), X r (-u) = -conj (X r u)) ∧
          WaveBounds a (-2 * duration c₀ l L) (-duration c₀ l L) (scaleQ L)
            (scaleQ L ^ (30*⌈E⌉₊+200)) (Hyperplane.radius (l*scaleMu L) r₀) g X := by
  have hprob := h.probability
  obtain ⟨c,hc',A,hA⟩ := normalized_moving_wave s h E hc
  obtain ⟨D,C₂,C₁,CQ,hD,hW⟩ := prescribed_scaled s h hp hB hρ A
  refine ⟨c,hc',A,D,C₂,C₁,CQ,hD,?_⟩
  filter_upwards [hA,hW] with L hL hw
  obtain ⟨l,x,y,z,f,ht,hx,hm,hσ,hz,hf,hpos,hj,hg,hlo,hhi,hX⟩ := hL
  obtain ⟨Z,hZ⟩ := hw.2 ht hx hm hf hpos hj
  refine ⟨hw.1,l,x,y,z,f,Z,hZ,ht,hx,hm,hσ,hz,hf,hpos,hj,hg,?_,hlo,hhi,hX⟩
  obtain ⟨H,_,_,_,_,_,_,_,_,hS,_⟩ := hZ
  filter_upwards [hg,GraphKernel.signed_ae_domain h H.upper] with u hu hu'
  rw [hS.first,seed,ite_eq_left rfl,Pi.neg_apply,cut,indicator_of_mem hu']
  exact hu

end GsqgSingular.Carrier
