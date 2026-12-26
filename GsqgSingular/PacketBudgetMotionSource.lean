/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotionFamily
public import GsqgSingular.PacketBudgetSourcePrice

@[expose] public section

/-!
# Source estimate on a nonempty family

Fix the early exponent b before taking the starting scale large.
The second integer j, the cut time, the observation and the layer index
may all be chosen afterwards. Only the contribution of the extracted
packet to the residual is estimated here.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Set
open LateIteration (Tracked)
open LateGraph (Motion Observation)
open Horizontal.VerticalJet (domain)
open PV.Convolution (taper)
open Propagator (StripProfile signedProfile)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

variable {α H C c : ℝ}

theorem physical_source (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : c ∈ Ioc (0:ℝ) 1)
    (b : ℕ) (σ : ℝ) {η : ℝ} (hη : 0 < η) :
    let p := degree (ballPower α 14)
    let E := 2 * exponent α + 3
    let hm : 0 < (14:ℕ) := by decide
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ)
      (Q : ℝ) (hQ : GraphKernel.ProfileJet ε 14 (signedProfile φ) Q),
      Band.Scales (α-1) R ε ∧
      ∃ (V c₀ δ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
        0 < V ∧ 0 < c₀ ∧ 0 < δ ∧ (∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) ∧
        ∀ᶠ s : ℝ in atTop, ∀ i : ℕ,
          let l := Scales.L s i
          ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
            ω ∈ Icc δ R ∧
            Carrier.WaveAt α ε R R 1 (nextScale l) V c₀ φ w.bump p D C₂ C₁ CQ ω f Z ∧
            ∃ (hZ : ∀ i k, Carrier.Regular ε (Z i k)) (A : Motion (nextScale l) E),
              A.f = ω ∧ A.c₀ = c ∧
              let M := submotion A α
              (∃ x y, (M x).s = A.s ∧ (M x).s < (M y).s) ∧
              ∀ j : ℕ,
                ∃! U : ∀ x, LayerWork ((M x).clock α b j) l H C ε 14,
                  Tracked (Icc A.s 0) U ∧
                    ∀ x, IsResidual w hm hQ H C p hZ (M x) b j (U x) ∧
                      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
                        (O : Observation (domain ε) 14 X),
                        ((M x).clock α b j).Y O (U x) ≤ η * q l ^ σ := by
  intro p E hm
  obtain ⟨R,ε,φ,w,Q,hQ,hs,V,c₀,δ,D,C₂,C₁,CQ,hV,hc₀,hδ,hD,hw⟩ :=
    physical_family ha hu hH hC hc
  refine ⟨R,ε,φ,w,Q,hQ,hs,V,c₀,δ,D,C₂,C₁,CQ,hV,hc₀,hδ,hD,?_⟩
  have ht := source_room 14 (WeightedStep.earlyExp E b) σ hη
  filter_upwards [hw,Scales.eventually_all_L ht] with s h hh i
  obtain ⟨ω,f,Z,hω,hsol,hZ,A,hf,hc',hcuts,hfamily⟩ := h i
  refine ⟨ω,f,Z,hω,hsol,hZ,A,hf,hc',hcuts,?_⟩
  intro j
  obtain ⟨U,hu,huniq⟩ := hfamily b j
  refine ⟨U,⟨hu.1,fun x => ⟨hu.2 x,?_⟩⟩,fun V hv =>
    huniq V ⟨hv.1,fun x => (hv.2 x).1⟩⟩
  intro X _ _ O
  let B := submotion A α x
  let P := B.clock α b j
  have hc₁ := hh i P (motion_start B α b j) le_rfl
  exact (P.Y_upper O (U x)).trans
    ((mul_le_mul_of_nonneg_left (hu.2 x).1 (P.yCost_pos _).le).trans hc₁)

end GsqgSingular.PacketBudget
