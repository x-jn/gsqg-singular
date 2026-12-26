/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationParity
public import GsqgSingular.LateIterationTracked
public import GsqgSingular.LateGraphSelected
public import GsqgSingular.Horizontal.LatticeTime

@[expose] public section

/-!
# Band projection and a real clock on the common interval
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open scoped ComplexConjugate
variable {X : Type*} [TopologicalSpace X] {Q : X → Moving}
    {P : Moving} {G : Grid} {K ε : ℝ} {m : ℕ} {σ : ℂ}
    {I E : Set ℝ} [CompactSpace I] [CompactSpace E]

def low (u : P.Paths G K E m) :=
  (project G (ENNReal.ofReal K) P.W (band G K)).map E m u

theorem low_coeff (u : P.Paths G K E m) (j : ℤ) :
    coeff (low u) j = (band G K).indicator (coeff u) j := project_coeff _ _ _

theorem Parity.low {u : P.Paths G K (domain ε) m} (hu : Parity σ u) :
    Parity σ (LateIteration.low u) := by
  have h (j : ℤ) : -j ∈ band G K ↔ j ∈ band G K := by
    simp only [band,mem_ofPred_eq,G.freq_neg,abs_neg]
  constructor
  · intro j t y
    by_cases hj : j ∈ band G K
    · rw [low_coeff,low_coeff,indicator_of_mem ((h j).mpr hj),indicator_of_mem hj,hu.1]
    simp [low_coeff,indicator_of_notMem (mt (h j).mp hj),indicator_of_notMem hj,
      value,y.property]
  · intro j t y
    by_cases hj : j ∈ band G K
    · rw [low_coeff,low_coeff,indicator_of_mem ((h j).mpr hj),indicator_of_mem hj,hu.2]
    simp [low_coeff,indicator_of_notMem (mt (h j).mp hj),indicator_of_notMem hj,
      value, y.property,band_neg y.property]

theorem Tracked.low {u : ∀ x, (Q x).Paths G K E m} (hu : Tracked I u) :
    Tracked I (fun x => LateIteration.low (u x)) := by
  refine tracked_finite (band_finite G K) (fun x j hj => ?_) fun j => ?_
  · rw [low_coeff,indicator_of_notMem hj]
  simp_rw [low_coeff]
  by_cases hj : j ∈ band G K
  · simp only [indicator_of_mem hj]
    exact hu.coefficient j
  simp only [indicator_of_notMem hj]
  change Continuous (fun _ : X => (0 : C(I,Jet E m)))
  exact continuous_const

theorem Parity.real_clock {u : P.Paths G K (domain ε) m} (hu : Parity σ u)
    (c : C(P.Time,ℂ)) (hc : ∀ t, conj (c t) = c t) :
    Parity σ ((clock G (ENNReal.ofReal K) P.W (domain ε) m c).map u) := by
  constructor
  · intro j t y
    simp only [clock_coeff,value_smul,Pi.smul_apply,smul_eq_mul,hc,map_mul,hu.1]
  · intro j t y
    simp only [clock_coeff,value_smul,Pi.smul_apply,smul_eq_mul,hu.2]
    ring

theorem Tracked.finite_clock {u : ∀ x, (Q x).Paths G K E m} (hu : Tracked I u)
    {c : ∀ x, C((Q x).Time,ℂ)} (hc : Continuous fun x => (c x).comp (clamp I (Q x)))
    (hz : ∀ x j, j ∉ band G K →
      coeff ((clock G (ENNReal.ofReal K) (Q x).W E m (c x)).map (u x)) j = 0) :
    Tracked I (fun x => (clock G (ENNReal.ofReal K) (Q x).W E m (c x)).map (u x)) := by
  refine tracked_finite (band_finite G K) hz fun j => ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc' : Continuous (fun p : X × I => (c p.1) (clamp I (Q p.1) p.2)) :=
    (hc.comp continuous_fst).eval continuous_snd
  have hu' : Continuous (fun p : X × I => coeff (u p.1) j (clamp I (Q p.1) p.2)) :=
    ((hu.coefficient j).comp continuous_fst).eval continuous_snd
  simp only [ContinuousMap.comp_apply,clock_coeff]
  exact hc'.smul hu'

end GsqgSingular.LateIteration
