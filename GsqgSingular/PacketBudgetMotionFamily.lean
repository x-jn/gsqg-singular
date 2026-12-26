/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotionWitness

@[expose] public section

/-!
# A continuum of actual initial segments

For each scale the error in the finite-range graph expansion is
uniquely determined in the work space. All choices of the initial
segment lie on the same clamped, norm-continuous family.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Set
open LateIteration (Tracked)
open LateGraph (Motion)
open PV.Convolution (taper)
open Propagator (StripProfile signedProfile)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

variable {α H C c : ℝ}

theorem physical_family (ha : 1 < α) (hu : α < 2)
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
            ∃ (hZ : ∀ i k, Carrier.Regular ε (Z i k)) (A : Motion (nextScale l) E),
              A.f = ω ∧ A.c₀ = c ∧
              let M := submotion A α
              (∃ x y, (M x).s = A.s ∧ (M x).s < (M y).s) ∧
              ∀ b j : ℕ,
                ∃! U : ∀ x, LayerWork ((M x).clock α b j) l H C ε 14,
                  Tracked (Icc A.s 0) U ∧
                    ∀ x, IsResidual w hm hQ H C p hZ (M x) b j (U x) := by
  intro p E hm
  obtain ⟨R,ε,φ,w,Q,hQ,s,V,c₀,δ,D,C₂,C₁,CQ,hV,hc₀,hδ,hD,hw⟩ :=
    physical_witness ha hu hH hC hc
  refine ⟨R,ε,φ,w,Q,hQ,s,V,c₀,δ,D,C₂,C₁,CQ,hV,hc₀,hδ,hD,?_⟩
  filter_upwards [hw] with b h i
  obtain ⟨ω,f,Z,hω,hsol,_,ht,hZ,hr,A,hf,hc',_⟩ := h i
  refine ⟨ω,f,Z,hω,hsol,hZ,A,hf,hc',(ht.motion_cuts A hf hc'.symm.le).1,?_⟩
  intro b j
  obtain ⟨U,hu⟩ := hr.tracked ht (submotion_parametric A α)
    (fun _ => hf) (fun _ => hc'.symm.le) b j
  refine ⟨U,hu,fun V hV => ?_⟩
  funext x
  exact residual_unique (hV.2 x).2.2 (hu.2 x).2.2

end GsqgSingular.PacketBudget
