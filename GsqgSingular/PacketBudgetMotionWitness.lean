/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotionEstimate

@[expose] public section

/-!
# A single threshold for the actual extracted graph error

The strip, kernel, coefficient prices and frequency band are chosen
before the starting scale. At every subsequent scale the same tuned
carrier works for every motion with this terminal frequency. At least
one such motion exists and its initial portion may be removed.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Set
open LateGraph (Motion)
open PV.Convolution (taper)
open Propagator (StripProfile signedProfile)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

variable {α H C c : ℝ}

theorem physical_witness (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : c ∈ Ioc (0:ℝ) 1) :
    let p := degree (ballPower α 14)
    let E := 2 * exponent α + 3
    let hm : 0 < (14:ℕ) := by decide
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ)
      (Q : ℝ) (hQ : GraphKernel.ProfileJet ε 14 (signedProfile φ) Q),
      Band.Scales (α-1) R ε ∧
      ∃ (V c₀ δ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
        0 < V ∧ 0 < c₀ ∧ 0 < δ ∧ (∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) ∧
        ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
          let l := Scales.L b i
          ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
            ω ∈ Icc δ R ∧
            Carrier.WaveAt α ε R R 1 (nextScale l) V c₀ φ w.bump p D C₂ C₁ CQ ω f Z ∧
            EveryClock l α ε H C E c ω 14 p φ Z ∧
            TrackedAt.{0} l α ε H C E c ω 14 p φ taper Z ∧
            ∃ hZ : ∀ i k, Carrier.Regular ε (Z i k),
              ResidualAt w hm hQ l H C E c ω p hZ ∧
              ∃ A : Motion (nextScale l) E, A.f = ω ∧ A.c₀ = c ∧
                ∀ b j : ℕ, ∃! U, IsResidual w hm hQ H C p hZ A b j U := by
  intro p E hm
  have hp : 1 ≤ p := (by decide : 1 ≤ 2).trans (degree_ge (ballPower α 14))
  obtain ⟨R,ε,φ,hφ,s,V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,hw⟩ :=
    tracked_witness ha hu hH hC hc.1
  let w : StripProfile α ε φ := ⟨ha,hu,hφ,s.pos,s.thin⟩
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet hφ 14
  let := hφ.probability
  let δ := 3/4 * Band.kc (Band.density φ) (α-1) 0
  have hδ : 0 < δ :=
    mul_pos (by norm_num) (Band.kc_pos s hφ.profile le_rfl (Band.Bstar_pos s hφ.profile))
  have hU := Band.kc_lt s hφ.profile le_rfl
  have hr := residual_identity w hm hQ hH hC s.Rpos hc.1 hδ E hp hD
  refine ⟨R,ε,φ,w,Q,hQ,s,V,c₀,δ,D,C₂,C₁,CQ,hV,hc₀,hδ,hD,?_⟩
  filter_upwards [hw,Scales.eventually_all_L hr] with b h hh i
  obtain ⟨ω,f,Z,hsol,he,ht,hwit,_⟩ := h i
  obtain ⟨A,hf,hc',_⟩ := hwit.motion he hc
  have hsol' := hsol
  obtain ⟨H₀,_,_,htun,_,_,_,_,hres,hZ,hsize,_,_,hreal,_⟩ := hsol'
  have hband : ω ∈ Icc δ R := ⟨htun.lower,htun.upper.trans hU.le⟩
  have hr' : ResidualAt w hm hQ (Scales.L b i) H C E c ω p hZ.regular := by
    intro A' hf' hc''
    clear hf
    subst ω
    exact hh i A' hc'' hband.1 hband.2 f Z hZ H₀ hres hsize hreal
  exact ⟨ω,f,Z,hband,hsol,he,ht,hZ.regular,hr',A,hf,hc',hr'.estimate he A hf hc'.symm.le⟩

end GsqgSingular.PacketBudget
