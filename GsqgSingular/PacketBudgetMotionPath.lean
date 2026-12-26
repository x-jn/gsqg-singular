/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotionTests
public import GsqgSingular.PacketBudgetWaveTests

@[expose] public section

/-!
# The chosen carrier on arbitrary prescribed exterior paths

The same estimate applies to any family sharing its terminal frequency.
The selection of the error precedes the projections of the linear solver.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open StripTimes Filter Set
open LateGraph (Motion)
open LateIteration (Tracked)
open Propagator (StripProfile signedProfile)
open PV.Convolution (taper)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

universe u

variable {α ε R Q H C c E η : ℝ} {φ : ℝ → ℝ} {m p : ℕ} {D : coefficientData}

theorem extraction_path (w : StripProfile α ε φ) (s : Band.Scales (α-1) R ε)
    (hm : 0 < m) (hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hp : 1 ≤ p) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : 0 < c) (hE : 0 < E)
    (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z)
    (V c₀ ρ B : ℝ) (C₂ C₁ CQ : ℕ → ℕ → ℝ)
    (n : ℕ) (σ : ℝ) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, ∀ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
      Carrier.WaveAt α ε R ρ B (nextScale l) V c₀ φ w.bump p D C₂ C₁ CQ ω f Z →
      ∃ hZ : ∀ i k, Carrier.Regular ε (Z i k),
        ∀ {F : Type u} [TopologicalSpace F] {a : ℝ} {M : F → Motion (nextScale l) E},
          Motion.Parametric M a → (∀ x, (M x).f = ω) → (∀ x, c ≤ (M x).c₀) →
          ∀ j : ℕ,
            ∃! U : ∀ x, LayerWork ((M x).clock α n j) l H C ε m,
              Tracked (Icc a 0) U ∧
              ∀ x, IsResidual w hm hQ H C p hZ (M x) n j (U x) ∧
                ((M x).clock α n j).Y (LateGraph.observation w s m) (U x) ≤ η * q l ^ σ := by
  let := w.bump.probability
  let δ := 3/4 * Band.kc (Band.density φ) (α-1) 0
  have hδ : 0 < δ :=
    mul_pos (by norm_num) (Band.kc_pos s w.bump.profile le_rfl (Band.Bstar_pos s w.bump.profile))
  have hU := Band.kc_lt s w.bump.profile le_rfl
  have hh := residual_tests w hm hQ hH hC s.Rpos hc hδ E hp hD V c₀ ρ B C₂ C₁ CQ
  have ht := wave_tests.{u} s w.bump hp hm hH hC hc hE hD V c₀ ρ B C₂ C₁ CQ
  filter_upwards [hh,ht,source_room m (WeightedStep.earlyExp E n) σ hη]
    with l hr ht hy ω f Z hsol
  have hband : ω ∈ Icc δ R := by
    obtain ⟨_,_,_,htun,_⟩ := hsol
    exact ⟨htun.lower,htun.upper.trans hU.le⟩
  obtain ⟨hZ,he⟩ := hr ω f Z hband hsol
  refine ⟨hZ,?_⟩
  intro F _ a M hM hf hg j
  obtain ⟨U,hu,hX⟩ := he.tracked (ht ω f Z hsol).2 hM hf hg n j
  refine ⟨U,⟨hu,?_⟩,?_⟩
  · intro x
    let P := (M x).clock α n j
    have hb := hy P (motion_start (M x) α n j) le_rfl
    exact ⟨hX x,(P.Y_upper (LateGraph.observation w s m) (U x)).trans
      ((mul_le_mul_of_nonneg_left (hX x).1 (P.yCost_pos m).le).trans hb)⟩
  · intro V hv
    funext x
    exact residual_unique (hv.2 x).1.2.2 (hX x).2.2

end GsqgSingular.PacketBudget
