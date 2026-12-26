/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileResult
public import GsqgSingular.FrameExistence
public import GsqgSingular.WaveClockGraph
public import GsqgSingular.OldFlowCrossing

@[expose] public section

/-!
# The clock and frequency of the actual preceding frame
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open TimeChange (freq longitudinal transverse Late H2)
open StripTimes (q nextScale)
open OldFlow (Crossing)

variable {b a c C τ c₀ α f : ℝ} {i : ℕ} {y : Stage b} {d : WaveBounds}

theorem stage_frequency (h : y.admissible c C τ i) (ha : 0 ≤ a) (f : ℝ) :
    ContDiffOn ℝ 1 (TimeChange.freq f (T b) y.F.g) (Icc a (T b)) := by
  have hm : Continuous (fun t : Icc (0:ℝ) (T b) => y.M t) :=
    continuousOn_iff_continuous_domRestrict.mp h.cont
  have he : Continuous (fun t : Icc (0:ℝ) (T b) => y.F.e t) :=
    continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn y.F.e (Icc 0 (T b))
      from fun t ht => (y.F.de t ht).continuousWithinAt)
  have hχ : ContinuousOn (longitudinal y.F) (Icc 0 (T b)) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (FrameExistence.dot_continuous he (hm.clm_apply he))
  exact (TimeChange.frequency_C1 (f := f) (T_pos _) y.F.positive hχ y.F.dg).mono
    (Icc_subset_Icc_left ha)

theorem stage_late (hd : d.good) (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (hτ : 0 < τ) (hτ' : τ ≤ 1) (h₀ : 0 < c₀) :
    ∀ᶠ b : ℝ in atTop, ∀ i (y : Stage b), y.admissible c C τ i →
      ∀ f ∈ Icc d.lo d.hi, ∀ a, Crossing α τ f i y a →
      let l := L b i
      let S := FirstScale.duration c₀ f (nextScale l)
      0 < a ∧
      H2 a (T b) c C (H b i) l (longitudinal y.F) y.ref (transverse y.F) ∧
      Late a (T b) α C l (q l) S f y.F.g y.ref (transverse y.F) (y.speed α i) := by
  filter_upwards [eventually_ge_atTop 8,eventually_all_L (eventually_ge_atTop (2:ℝ)),
    OldFlow.eventually_row_clocks hd ha hu hc hC hτ hτ' h₀] with b hb hL H
  intro i y hy f hf a hcross l S
  obtain ⟨ha',_,_,hlate⟩ := (H i y hy f hf).2 a hcross
  have h := OldFlow.row_data hb (hL i) hτ hτ' hy
  rw [successor_L,successor_Q] at hlate
  exact ⟨ha',h.h2.restrict hcross.1.1.le,hlate⟩

end GsqgSingular.MovingProfile
end
