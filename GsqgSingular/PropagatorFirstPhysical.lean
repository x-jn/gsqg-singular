module

public import GsqgSingular.PropagatorFirstSource
public import GsqgSingular.LateGraphObserve
public import GsqgSingular.WeightedStepFirstMass

@[expose] public section

/-! # Exact mass and source norm of the untruncated first strip -/

noncomputable section
namespace GsqgSingular.Propagator

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (observation)
open WeightedStep (Course energyMap sqrt_energyMap firstPrice firstMass price)
open FirstWeights (physical)
open scoped ENNReal

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {α ε R L P f : ℝ} {M : ℕ} {φ : ℝ → ℝ}
    (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (hL : 1 ≤ L) (hf : 0 < f) (hp : 0 < P)

theorem firstPrice_exact (k : ℝ) (u : Course ε M (-(L^40))) :
    (physical α hL hf hp).sourceMode (observation w σ M) P k u =
      firstPrice w σ L P f k u := by
  let D := physical α hL hf hp
  let O := observation w σ M
  let ρ := firstRadius f P (L^40)
  let W := firstJetWeight (jetRatio α L) (1/L^78)
  have he : (D.graph O).energy.value (height ∞ k) k u =
      graphEnergy (energyMap w σ M) ρ (fun _ => 1/L^78) k u :=
    congrArg sSup (congrArg range (funext (D.energy_point (energyMap w σ M) O
      (sqrt_energyMap w σ) k u)))
  have hj (j : ℕ) : ((D.graph O).jet j).value (height ∞ k) k u =
      graphJets ρ W k u j :=
    congrArg sSup (congrArg range (funext (D.jet_point O k u j)))
  change D.sourceMode O P k u = price M L P 0 k
    (L^78 * graphEnergy (energyMap w σ M) ρ (fun _ => 1/L^78) k u) 0
    (fun j => L^78 * graphJets ρ W k u j)
  simp only [FirstWeights.sourceMode,he,hj,price,zero_mul,add_zero,← Finset.mul_sum]
  ring

variable (G : Grid) (X : ℤ → Course ε M (-(L^40)))

theorem firstMass_finite_iff :
    Capped.Finite G ∞ (physical α hL hf hp).weights X ↔
      Summable (fun j => firstMass w σ L P f (G.freq j) (X j)) :=
  (physical α hL hf hp).finite_iff_integrand G (energyMap w σ M)
    (observation w σ M) (sqrt_energyMap w σ) X

theorem firstMass_norm (hu : Capped.Finite G ∞ (physical α hL hf hp).weights X) :
    (physical α hL hf hp).seminorm (observation w σ M) G ∞ hu.toSpace =
      ∑' j, firstMass w σ L P f (G.freq j) (X j) := by
  rw [(physical α hL hf hp).norm_eq G (energyMap w σ M) (observation w σ M)
    (sqrt_energyMap w σ),hu.coefficient]
  rfl

theorem firstPrice_finite_iff (hP : P ∈ Icc 1 (L^20)) :
    Capped.Finite G ∞ (physical α hL hf hp).weights X ↔
      Summable (fun j => firstPrice w σ L P f (G.freq j) (X j)) := by
  rw [(physical α hL hf hp).finite_iff_source (observation w σ M) G hP]
  exact Iff.of_eq (congrArg (fun g : ℤ → ℝ => Summable g) (funext fun j =>
    firstPrice_exact w σ hL hf hp (G.freq j) (X j)))

theorem firstPrice_norm (hP : P ∈ Icc 1 (L^20))
    (hu : Capped.Finite G ∞ (physical α hL hf hp).weights X) :
    (physical α hL hf hp).sourceSeminorm (observation w σ M) G hP hu.toSpace =
      ∑' j, firstPrice w σ L P f (G.freq j) (X j) := by
  rw [FirstWeights.source_norm,hu.coefficient]
  exact tsum_congr fun j => firstPrice_exact w σ hL hf hp (G.freq j) (X j)

end GsqgSingular.Propagator
