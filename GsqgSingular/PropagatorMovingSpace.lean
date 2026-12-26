module

public import GsqgSingular.PropagatorGraphPaths
public import GsqgSingular.PropagatorGraphSupport
public import GsqgSingular.PropagatorDiscard
public import GsqgSingular.LateGraphObserve
public import GsqgSingular.WeightedStepLattice

@[expose] public section

/-! # The graph norm of the projected moving response

A thinner radius is encoded by changing just the numerator used for
the analytic radius. The prescribed growth rate h and the time S
are unchanged. This identifies the output of the linear selection
with a path on the common interval.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving observation)
open WeightedStep (Course energyMap sqrt_energyMap movingV movingJ movingMass Family
  latticePath label_height lattice_out)
open scoped ENNReal LateGraph.Moving

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {α ε R L P f Q S h s D K : ℝ} {M : ℕ} {φ : ℝ → ℝ}

namespace DiscardScale

variable (H : DiscardScale L P f Q S h s D)

def output (α : ℝ) (b c : ℕ) : Moving where
  a := s
  Q := Q
  S := S
  f := f/P
  L := L
  Γ := Q^b
  B := Q^c
  η := jetRatio α L
  D := D
  r₀ := 1/L^78
  h := h
  start := H.start.1
  early := H.start.2
  Qpos := zero_lt_one.trans_le (one_le_two.trans H.scale)
  Spos := H.duration
  fpos := div_pos H.frequency (zero_lt_one.trans_le H.divisor)
  large := H.large
  energy := one_le_pow₀ (one_le_two.trans H.scale)
  jet := one_le_pow₀ (one_le_two.trans H.scale)
  step := jetRatio_bounds H.large α
  source := H.early
  rpos := div_pos zero_lt_one (pow_pos (zero_lt_one.trans_le H.large) _)
  growth := H.growth

theorem output_base (α : ℝ) (b c : ℕ) : (H.output α b c).base = baseRadius f P := by
  change f/P/16 = f/(16*P)
  rw [← div_mul_eq_div_div,mul_comm P]

theorem output_radius (α : ℝ) (b c : ℕ) : (H.output α b c).radius = movingRadius f P Q S := by
  have he : baseRadius (f/P) 1 = baseRadius f P := by
    rw [baseRadius,mul_one]
    exact H.output_base α b c
  change movingRadius (f/P) 1 Q S = _
  funext t
  simp only [movingRadius,rate,he]

theorem output_energy (α : ℝ) (b c : ℕ) : (H.output α b c).v = movingV L Q h S b := rfl

theorem output_jet (α : ℝ) (b c : ℕ) : (H.output α b c).w = movingJ α L Q h S c := rfl

end DiscardScale

variable (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (H : DiscardScale L P f Q S h s D) (b c : ℕ) (G : Grid)

theorem movingMass_exact (k : ℝ) (u : Course ε M (-(Q^2))) (J : ℝ≥0∞)
    (hu : height J k ≠ |k| → u = 0) :
    graphMode ((GraphExtension.full (H.output α b c)).Z (observation w σ M)) J k u =
      movingMass w σ L P f Q S h b c k u := by
  rw [moving_mode_on_support J (energyMap w σ M) (observation w σ M) (sqrt_energyMap w σ)
    (GraphExtension.full (H.output α b c)) k u hu]
  change graphIntegrand (energyMap w σ M) L (H.output α b c).radius
    (movingV L Q h S b) (movingJ α L Q h S c) k u = _
  rw [H.output_radius]
  rfl

theorem movingMass_finite_iff (J : ℝ≥0∞) (X : ℤ → Course ε M (-(Q^2)))
    (hx : ∀ j, height J (G.freq j) ≠ |G.freq j| → X j = 0) :
    Capped.Finite G J (GraphExtension.full (H.output α b c)).W X ↔
      Summable (fun j => movingMass w σ L P f Q S h b c (G.freq j) (X j)) := by
  refine (finite_iff_moving G J (GraphExtension.full (H.output α b c))
    (observation w σ M) X).trans ?_
  exact Iff.of_eq (congrArg (fun f : ℤ → ℝ => Summable f) (funext fun j =>
    movingMass_exact w σ H b c _ _ J (hx j)))

theorem movingMass_norm (J : ℝ≥0∞) (X : ℤ → Course ε M (-(Q^2)))
    (hx : ∀ j, height J (G.freq j) ≠ |G.freq j| → X j = 0)
    (hu : Capped.Finite G J (GraphExtension.full (H.output α b c)).W X) :
    graphSeminorm ((GraphExtension.full (H.output α b c)).Z (observation w σ M)) G J
      hu.toSpace = ∑' j, movingMass w σ L P f Q S h b c (G.freq j) (X j) := by
  rw [graphSeminorm_eq,hu.coefficient]
  exact tsum_congr fun j => movingMass_exact w σ H b c _ _ J (hx j)

theorem lattice_cap (hK : 0 ≤ K) (F : Family ε M s) (N : ℤ → Course ε M s) (a : ℝ)
    (j : ℤ) (hj : height (ENNReal.ofReal K) (G.freq j) ≠ |G.freq j|) :
    latticePath G K F N a j = 0 :=
  lattice_out G K F N (fun h => hj (label_height G hK j h)) a

end GsqgSingular.Propagator
