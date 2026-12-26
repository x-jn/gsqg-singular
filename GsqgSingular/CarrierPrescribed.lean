/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierWave
public import GsqgSingular.HyperplaneScale

@[expose] public section

/-!
# Finite approximation with a prescribed principal mode

The moving principal solution and the nonlinear carrier can be built
from exactly the same wave. Neither the frequency nor the phase is
selected a second time. All constants precede this choice.
-/

noncomputable section
namespace GsqgSingular.Carrier

open PacketBudget Hyperplane Filter MeasureTheory
open scoped RealInnerProductSpace
open Band (Scales density)

variable {α ε R ρ B L : ℝ} {φ : ℝ → ℝ} {p : ℕ}

/-- The two conventions for the moving clock and the carrier agree
on every strictly positive scale. -/
theorem scale_mu (hL : 0 < L) : scaleMu L = L^(-40:ℝ) := by
  rw [scaleMu,Real.rpow_neg hL.le,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]

theorem prescribed_wave (s : Scales (α-1) R ε) (h : Band.Bump ε φ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hρ : 0 ≤ ρ) (A : ℕ → ℝ) :
    have _hprob := h.probability
    ∃ (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
        ∀ {ω c : ℝ} {f : ℝ → ℂ} {x y : Band.Space (density φ)},
          let μ := L^(-40:ℝ)
          Tuned (density φ) (α-1) R μ ω → ⟪Band.e (density φ),x⟫ = 1 →
          Band.Mode (density φ) (α-1) ω 0 μ x y → Band.SmoothWave ε φ (α-1) ω μ f →
          (∀ z ∈ Band.I ε, c ≤ (f z).re) → (∀ m, Band.JetBound ε f m (A m)) →
          ∃ Z : Coeff, WaveAt α ε R ρ B L R c φ h p D C₂ C₁ CQ ω f Z := by
  have hprob := h.probability
  obtain ⟨C,hC,hI⟩ := Carrier.harmonic_inverse s h
  choose Q hq using fun m : ℕ => GraphKernel.signed_profileJet h (m+1)
  let A' (m : ℕ) := max (A m) 0
  have hC' (m : ℕ) : 0 ≤ A' m ∧ 0 < C m := ⟨le_max_right _ _,hC m⟩
  let D := budget p R α Q A' C
  have ha : 1 < α := by linarith [s.exponent.1]
  have hb : α < 2 := by linarith [s.exponent.2]
  have hD : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z := budget_nonneg ha hb hq hC'
  let C₂ (a m : ℕ) := finiteCost 2 p B (upperMass (spaceWeight ρ a (D m)))
  let C₁ (a m : ℕ) := finiteCost 3 p B (firstMass (spaceWeight ρ a (D m)))
  let CQ (a m : ℕ) := waveConstant p a m α R (Q m) ρ B D
  refine ⟨D,C₂,C₁,CQ,hD,?_⟩
  filter_upwards [PacketBudget.threshold (2 * waveRadius p 1 R D),
    wave_threshold p (B*Real.exp ρ) R D] with L hL hs
  refine ⟨hL.1,?_⟩
  intro ω c f x y μ ht hx hm hf hpos hA
  have hω := ht.pos s h.profile
  have hω' : ω ≤ R := ht.upper.trans (Band.kc_lt s h.profile le_rfl).le
  have hμ := ht.small.1
  have H := region_of_scales s h hω.le
  have hτ := ((hm.level s h.profile hμ hx).eq_tauSq s h.profile hω le_rfl).symm
  have hσ := mode_sigma s h.profile hω hμ hx hm
  obtain ⟨hr,hb'⟩ := hI ht hx hm
  obtain ⟨Z,hZ,_⟩ := solution_of_resolves H hr hf hp
  have hseed (m : ℕ) (k : ℤ) : size ε m (seed ε f k) ≤ A' m :=
    (seed_bound H hf (hA m) k).trans (le_max_left _ _)
  have hsize := hZ.controlled H hω' hμ ht.small.2 hq hC' hseed hb'
  refine ⟨Z,H,hω,hω',ht,hτ,hσ,hf,hpos,hr,hZ,hsize,
    fun V hV => hV.unique H hr hZ,fun _ _ => hZ.band H hr,hZ.real H hr hf,hZ.odd H hr hf,
    fun x _ => hZ.first_wave x,?_⟩
  intro r h'
  have hu : r ≤ L^(-40:ℝ) :=
    h'.2.trans (Real.rpow_le_rpow_of_exponent_le hL.1 (by norm_num))
  have har : |r| ≤ L^(-78:ℝ) := (abs_of_nonneg h'.1).trans_le h'.2
  constructor
  · intro a m
    obtain ⟨h₁,h₂⟩ := weighted_finite_wave H hZ.regular (zero_le_one.trans hB) hD
      hsize hμ h'.1 hu ρ a m
    exact ⟨h₁,h₂,marked_defect H hω' hZ.regular (zero_le_one.trans hB)
      hρ hp hL.1 hD hs.2 hsize a (hq m) h'.1 h'.2⟩
  · intro x y hy
    have hi := hZ.actual_series H hω' hL.1 hp hf hr hD hsize hL.2 har x hy
    exact ⟨hi,tail_identity hi,hZ.actual_truncated H hω' hL.1 hp hf hr hD hsize hL.2 har x hy⟩

theorem prescribed_scaled (s : Scales (α-1) R ε) (h : Band.Bump ε φ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hρ : 0 ≤ ρ) (A : ℕ → ℝ) :
    have _hprob := h.probability
    ∃ (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
        ∀ {ω c : ℝ} {f : ℝ → ℂ} {x y : Band.Space (density φ)},
          let μ := scaleMu L
          Tuned (density φ) (α-1) R μ ω → ⟪Band.e (density φ),x⟫ = 1 →
          Band.Mode (density φ) (α-1) ω 0 μ x y → Band.SmoothWave ε φ (α-1) ω μ f →
          (∀ z ∈ Band.I ε, c ≤ (f z).re) → (∀ m, Band.JetBound ε f m (A m)) →
          ∃ Z : Coeff, WaveAt α ε R ρ B L R c φ h p D C₂ C₁ CQ ω f Z := by
  have hprob := h.probability
  obtain ⟨D,C₂,C₁,CQ,hD,hw⟩ := prescribed_wave s h hp hB hρ A
  refine ⟨D,C₂,C₁,CQ,hD,?_⟩
  filter_upwards [hw] with L hL
  rw [scale_mu (zero_lt_one.trans_le hL.1)]
  exact hL

end GsqgSingular.Carrier
