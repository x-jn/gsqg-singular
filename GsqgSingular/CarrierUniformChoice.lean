/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierChoice

@[expose] public section

/-!
# Uniform normalization before the packet parameters

The first harmonic of the real nonlinear approximation is identified as
an element of the very same graph space as the moving linear solution.
Both normalization constants precede all packet and clock parameters.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Hyperplane MeasureTheory Set Filter
open PacketBudget (coefficientData)
open scoped ComplexConjugate RealInnerProductSpace
open Band (Scales Space both density SmoothWave JetBound Bump)
open FirstScale (duration)

variable {α ε R : ℝ} {φ : ℝ → ℝ}

theorem uniform_matched_wave (s : Scales (α-1) R ε) (h : Bump ε φ) :
    have _hprob := h.probability
    ∃ c > 0, ∃ A : ℕ → ℝ,
    ∀ {p : ℕ} {B ρ : ℝ}, 1 ≤ p → 1 ≤ B → 0 ≤ ρ →
    ∀ (E : ℝ) {c₀ : ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
    ∃ (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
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
  obtain ⟨c,hc',A,hA⟩ := Band.smooth_high_line s h
  refine ⟨c,hc',A,?_⟩
  intro p B ρ hp hB hρ E c₀ hc
  obtain ⟨D,C₂,C₁,CQ,hD,hW⟩ := prescribed_scaled s h hp hB hρ A
  refine ⟨D,C₂,C₁,CQ,hD,?_⟩
  filter_upwards [Hyperplane.moving_wave s h.profile E hc,hW] with L ht hw
  obtain ⟨l,x,y,v,hx,hm,hσ,hv⟩ := ht
  obtain ⟨f,d,hd,he,hf,hpos,hj⟩ := hA l (scaleMu L) x y v.lower v.small.1 hx hm
  have hg := negative_graph s h he
  obtain ⟨hlo,hhi⟩ := normalized_norm h hc' hf hpos hg
  obtain ⟨Z,hZ⟩ := hw.2 v hx hm hf hpos hj
  refine ⟨hw.1,l,x,y,-d,f,Z,?_⟩
  intro g
  refine ⟨hZ,v,hx,hm,hσ,neg_lt_zero.mpr hd,hf,hpos,hj,hg,?_,hlo,hhi,?_⟩
  · obtain ⟨H,_,_,_,_,_,_,_,_,hS,_⟩ := hZ
    filter_upwards [hg,GraphKernel.signed_ae_domain h H.upper] with u hu hu'
    rw [hS.first,seed,ite_eq_left rfl,Pi.neg_apply,cut,indicator_of_mem hu']
    exact hu
  · intro a lam β htime w r₀ Y P
    have ha : a ≤ 0 := by
      linarith only [htime.start,(scale_duration (v.pos s h.profile) hw.1 hc).1]
    obtain ⟨hX,_,hB'⟩ := hv htime (-d)

    obtain ⟨hp',hu,hr⟩ := principal_graph s h.profile (w := w) ha (v.pos s h.profile)
      v.small.1 hx hm hX
    exact ⟨_,hp',hu,hr,hB'.graph s h.profile⟩

end GsqgSingular.Carrier
