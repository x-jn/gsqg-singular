/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierActual
public import GsqgSingular.PacketBudgetWave

@[expose] public section

/-!
# Finite approximation and graph potential error

The constants can depend on the degree and on the horizontal weights.
They are chosen before the amplitude and frequency. The threshold on L
is common to all orders of differentiation. The potential in the
differential identity is the uncut physical primitive.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal Horizontal.VerticalJet PacketBudget MeasureTheory Filter Hyperplane
open Band (Scales density)

variable {α ε R B ρ L : ℝ} {φ : ℝ → ℝ} {p : ℕ}

/-- The sums include the factor 1+j, simultaneously controlling the
unmarked sums and their radial derivatives multiplied by the radius. -/
def Estimates (α ε ω ρ B L r : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (C₂ C₁ CQ : ℕ → ℕ → ℝ) : Prop :=
  ∀ a m : ℕ,
    let X := spaceWeight ρ a (amplitudeSize ε Z m)
    let w := remainderMass p ε ρ B r a m (form α ε ω φ p Z)
    finiteCost 2 p (B*r) (upperMass X) ≤ C₂ a m * r^2 ∧
    finiteCost 2 p (B*r) (firstMass X) ≤ C₁ a m * (L^(-40:ℝ))⁻¹^2 * r^3 ∧
    Summable w ∧
    ∑' i, w i ≤ CQ a m * r^2 * (r/L^(-40:ℝ))^(p-1) ∧
    CQ a m * r^2 * (r/L^(-40:ℝ))^(p-1) ≤ CQ a m * r^2 * L^defect p

/-- All conclusions at a given L, using a single coefficient table. -/
def WaveAt (α ε R ρ B L Ω c : ℝ) (φ : ℝ → ℝ) (h : Band.Bump ε φ)
    (p : ℕ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ)
    (ω : ℝ) (f : ℝ → ℂ) (Z : Coeff) : Prop :=
  have _hprob := h.probability
  let μ := L^(-40:ℝ)
  Region α ε ω φ ∧ 0 < ω ∧ ω ≤ Ω ∧
    Tuned (density φ) (α-1) R μ ω ∧ Band.tauSq (density φ) (α-1) ω 0 = μ^2 ∧
    Band.sigma (density φ) (α-1) ω 0 = ω*μ ∧
    Band.SmoothWave ε φ (α-1) ω μ f ∧ (∀ z ∈ Band.I ε, c ≤ (f z).re) ∧
    Resolves α ε ω μ φ ∧ Solution α ε ω μ φ f p Z ∧ Controlled p ε μ Z D ∧
    (∀ V, Solution α ε ω μ φ f p V → V = Z) ∧
    (∀ j k, Z j k ≠ 0 →
      1 ≤ j ∧ j ≤ p ∧ k ≠ 0 ∧ |k| ≤ (j : ℤ) ∧ k ≡ (j : ℤ) [ZMOD 2]) ∧
    (∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y) ∧
    (∀ r x y, displacement p Z r (-x,-y) = -displacement p Z r (x,y)) ∧
    (∀ x, ∀ y ∈ domain ε, synth Z 1 x y = (GraphKernel.firstWave f (x,y):ℂ)) ∧
    ∀ r ∈ Set.Icc (0:ℝ) (L^(-78:ℝ)), Estimates α ε ω ρ B L r φ p Z C₂ C₁ CQ ∧
      ∀ x, ∀ y ∈ domain ε,
        HasSum (correction α ε ω φ p Z r x y)
          ((potentialChange α ω φ p Z r x y : ℂ) - polynomial p (line α ε ω φ Z) r x y) ∧
        HasSum (fun n => correction α ε ω φ p Z r x y (n+(p+1)))
          ((potentialChange α ω φ p Z r x y : ℂ) - polynomial p (bundle α ε ω φ p Z) r x y) ∧
        ω*μ*r * deriv (fun t => displacement p Z t (x,y)) r =
          ω * deriv (fun t => potentialChange α ω φ p Z r t y -
            (truncationError α ε ω φ p Z r t y).re) x


def Wave (α ε R ρ B L Ω c : ℝ) (φ : ℝ → ℝ) (h : Band.Bump ε φ)
    (p : ℕ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ) : Prop :=
  ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Coeff), WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z

theorem wave (s : Scales (α-1) R ε) (h : Band.Bump ε φ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ (Ω c : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < Ω ∧ 0 < c ∧ (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
        ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ Wave α ε R ρ B L Ω c φ h p D C₂ C₁ CQ := by
  have hprob := h.probability
  obtain ⟨μ₀,Ω,c,D,hμ₀,hΩ,hc,hD,hw⟩ := controlled_family s h hp
  choose Q hq using fun m : ℕ => GraphKernel.signed_profileJet h (m+1)
  let C₂ (a m : ℕ) := finiteCost 2 p B (upperMass (spaceWeight ρ a (D m)))
  let C₁ (a m : ℕ) := finiteCost 3 p B (firstMass (spaceWeight ρ a (D m)))
  let CQ (a m : ℕ) := waveConstant p a m α Ω (Q m) ρ B D
  refine ⟨Ω,c,D,C₂,C₁,CQ,hΩ,hc,hD,?_⟩
  filter_upwards [PacketBudget.threshold (2 * waveRadius p 1 Ω D),
    wave_threshold p (B*Real.exp ρ) Ω D,
    power_small 1 (by norm_num : (-40:ℝ) < 0) (by positivity : 0 < μ₀/2)] with L hL hs hu
  rw [one_mul,Real.rpow_zero,mul_one] at hu
  have hμ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL.1) (-40:ℝ)
  obtain ⟨ω,f,Z,H,hω,hω',_,hf,hr,hZ,hsize,hpos,ht,hτ,hσ⟩ :=
    hw _ ⟨hμ,hu.trans_lt (half_lt_self hμ₀)⟩
  refine ⟨hL.1,ω,f,Z,H,hω,hω',ht,hτ,hσ,hf,hpos,hr,hZ,hsize,
    fun V hV => hV.unique H hr hZ,fun _ _ => hZ.band H hr,hZ.real H hr hf,hZ.odd H hr hf,
    fun x _ => hZ.first_wave x,?_⟩
  intro r h
  have hu' : r ≤ L^(-40:ℝ) :=
    h.2.trans (Real.rpow_le_rpow_of_exponent_le hL.1 (by norm_num))
  have ha : |r| ≤ L^(-78:ℝ) := (abs_of_nonneg h.1).trans_le h.2
  constructor
  · intro a m
    obtain ⟨h₁,h₂⟩ := weighted_finite_wave H hZ.regular (zero_le_one.trans hB) hD
      hsize hμ h.1 hu' ρ a m
    exact ⟨h₁,h₂,marked_defect H hω' hZ.regular (zero_le_one.trans hB)
      hρ hp hL.1 hD hs.2 hsize a (hq m) h.1 h.2⟩
  · intro x y hy
    have hi := hZ.actual_series H hω' hL.1 hp hf hr hD hsize hL.2 ha x hy
    exact ⟨hi,tail_identity hi,hZ.actual_truncated H hω' hL.1 hp hf hr hD hsize hL.2 ha x hy⟩

/-- The specified degree, valid for any M and every exponent 1 < α < 2.
The strip and the bump can be fixed before choosing the horizontal weights. -/
theorem wave_all (ha : 1 < α) (hb : α < 2) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (h : Band.Bump ε φ), Scales (α-1) R ε ∧
      ∀ (M : ℕ) (ρ B : ℝ), 0 ≤ ρ → 1 ≤ B →
      let p := PacketBudget.degree (ballPower α M)
      ∃ (Ω c : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
        0 < Ω ∧ 0 < c ∧ (∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) ∧
        ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ Wave α ε R ρ B L Ω c φ h p D C₂ C₁ CQ := by
  obtain ⟨R,ε,hε,h⟩ := Band.scales_exist (show α-1 ∈ Set.Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  have s := h ε hε le_rfl
  exact ⟨R,ε,φ,hφ,s,fun M ρ B hρ hB => wave s hφ
    (Nat.le_trans (by decide : 1 ≤ 2) (degree_ge (ballPower α M))) hB hρ⟩

end GsqgSingular.Carrier
