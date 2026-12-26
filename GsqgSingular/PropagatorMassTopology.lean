module

public import GsqgSingular.PropagatorFirstPhysical
public import GsqgSingular.PropagatorMovingSpace

@[expose] public section

/-! # The norm topology behind the mass convergence in ev:cont -/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (observation)
open WeightedStep (energyMap sqrt_energyMap movingMass firstMass firstPrice)
open FirstWeights (physical)
open scoped ENNReal Topology LateGraph.Moving

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {α ε R L P f Q S h s D : ℝ} {M : ℕ} {φ : ℝ → ℝ}
    {I : Type*} {p : Filter I} {G : Grid} {J : ℝ≥0∞}
    (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)

theorem movingMass_tendsto_iff (H : DiscardScale L P f Q S h s D) (b c : ℕ)
    {X : I → Space G J (GraphExtension.full (H.output α b c)).W (domain ε) M}
    {x : Space G J (GraphExtension.full (H.output α b c)).W (domain ε) M}
    (hx : ∀ j, height J (G.freq j) ≠ |G.freq j| → coeff x j = 0)
    (hX : ∀ i j, height J (G.freq j) ≠ |G.freq j| → coeff (X i) j = 0) :
    Tendsto X p (𝓝 x) ↔ Tendsto (fun i => ∑' j,
      movingMass w σ L P f Q S h b c (G.freq j) (coeff (X i) j - coeff x j)) p (𝓝 0) := by
  let A := GraphExtension.full (H.output α b c)
  have he (i : I) : graphSeminorm (A.Z (observation w σ M)) G J (X i - x) =
      ∑' j, movingMass w σ L P f Q S h b c (G.freq j) (coeff (X i) j - coeff x j) := by
    rw [graphSeminorm_eq]
    apply tsum_congr
    intro j
    rw [coeff_sub]
    refine movingMass_exact w σ H b c (G.freq j) (coeff (X i) j - coeff x j) J ?_
    intro hj
    exact sub_eq_zero.mpr ((hX i j hj).trans (hx j hj).symm)
  refine ((moving_compare G J A (observation w σ M)).tendsto_iff
    (l := p) (u := X) (x := x)).trans ?_
  exact Iff.of_eq (congrArg (fun g : I → ℝ => Tendsto g p (𝓝 0)) (funext he))

variable (hL : 1 ≤ L) (hf : 0 < f) (hp : 0 < P)
    {Y : I → Space G ∞ (physical α hL hf hp).weights (domain ε) M}
    {y : Space G ∞ (physical α hL hf hp).weights (domain ε) M}

theorem firstMass_tendsto_iff :
    Tendsto Y p (𝓝 y) ↔ Tendsto (fun i => ∑' j,
      firstMass w σ L P f (G.freq j) (coeff (Y i) j - coeff y j)) p (𝓝 0) := by
  let A := physical α hL hf hp
  have he (i : I) : A.seminorm (observation w σ M) G ∞ (Y i - y) =
      ∑' j, firstMass w σ L P f (G.freq j) (coeff (Y i) j - coeff y j) := by
    rw [A.norm_eq G (energyMap w σ M) (observation w σ M) (sqrt_energyMap w σ)]
    simp only [coeff_sub,firstMass]
  refine ((A.comparison (observation w σ M) G ∞).tendsto_iff
    (l := p) (u := Y) (x := y)).trans ?_
  exact Iff.of_eq (congrArg (fun g : I → ℝ => Tendsto g p (𝓝 0)) (funext he))

theorem firstPrice_tendsto_iff (hP : P ∈ Icc 1 (L^20)) :
    Tendsto Y p (𝓝 y) ↔ Tendsto (fun i => ∑' j,
      firstPrice w σ L P f (G.freq j) (coeff (Y i) j - coeff y j)) p (𝓝 0) := by
  let A := physical α hL hf hp
  have he (i : I) : A.sourceSeminorm (observation w σ M) G hP (Y i - y) =
      ∑' j, firstPrice w σ L P f (G.freq j) (coeff (Y i) j - coeff y j) := by
    rw [FirstWeights.source_norm]
    apply tsum_congr
    intro j
    rw [coeff_sub]
    exact firstPrice_exact w σ hL hf hp _ _
  refine ((A.source_comparison (observation w σ M) G hP).tendsto_iff
    (l := p) (u := Y) (x := y)).trans ?_
  exact Iff.of_eq (congrArg (fun g : I → ℝ => Tendsto g p (𝓝 0)) (funext he))

end GsqgSingular.Propagator
