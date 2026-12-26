/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepPhysicalRecover

@[expose] public section

/-!
# A real two-mode test in the strip symmetry class

The potential has value one on each band at the two fundamental
frequencies. The real solution vanishes on the entire physical strip
exactly when the cap excludes these frequencies.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (Weights value)
open Horizontal.Capped (Grid Space coeff place coeff_place)
open Band (Scales density)
open scoped ENNReal

variable {α ε R s u δ L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ)

theorem probe_bar (M : ℕ) (s : ℝ) : barPath (probe w M s) = probe w M s := by
  refine ContinuousMap.ext fun t => jet_eq_of_value w ?_
  intro y hy
  rw [barPath_apply,value_bar,probe_value w M t hy,map_one]

theorem label_one (G : Grid) (K : ℝ) : (1:ℤ) ∈ labels G K ↔ 1/(G.N:ℝ) ≤ K := by
  have hp : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  change ((1:ℤ) ≠ 0 ∧ |G.freq 1| ≤ K) ↔ _
  rw [Grid.freq,Int.cast_one,abs_of_pos (one_div_pos.mpr hp),and_iff_right one_ne_zero]

section Probe

variable (n : ℕ) (G : Grid) (J : ℝ≥0∞) (V : Weights (Icc s (0:ℝ)))

def realProbe : Space G J V (domain ε) n :=
  place G J V 1 (probe w n s) + place G J V (-1) (probe w n s)

theorem coeff_realProbe (j : ℤ) :
    coeff (realProbe w n G J V) j =
      if j = 1 ∨ j = -1 then probe w n s else 0 := by
  rw [realProbe,Horizontal.Capped.coeff_add,coeff_place,coeff_place]
  by_cases hj : j = 1
  · have hn : j ≠ -1 := by omega
    rw [ite_eq_left hj,ite_eq_right hn,ite_eq_left (Or.inl hj),add_zero]
  by_cases hn : j = -1
  · rw [ite_eq_right hj,ite_eq_left hn,ite_eq_left (Or.inr hn),zero_add]
  have hh : ¬ (j = 1 ∨ j = -1) := by omega
  rw [ite_eq_right hj,ite_eq_right hn,ite_eq_right hh,zero_add]

theorem realProbe_hermitian (j : ℤ) :
    coeff (realProbe w n G J V) (-j) = barPath (coeff (realProbe w n G J V) j) := by
  rw [coeff_realProbe,coeff_realProbe]
  by_cases hj : j = 1 ∨ j = -1
  · have hj' : -j = 1 ∨ -j = -1 := by omega
    rw [ite_eq_left hj',ite_eq_left hj,probe_bar]
  · have hj' : ¬ (-j = 1 ∨ -j = -1) := by omega
    rw [ite_eq_right hj',ite_eq_right hj,barPath_zero]

theorem realProbe_even (j : ℤ) :
    EvenPotential (coeff (realProbe w n G J V) j) := by
  rw [coeff_realProbe]
  split
  · exact probe_even w n s
  · intro t y _
    simp [value,rep_zero]

end Probe

variable [IsProbabilityMeasure (density φ)]
    {w} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : Family ε M s}
    (h : SelectedAt w σ S U Y L f D F) (hs : s < 0)
    (G : Grid) (K : ℝ) (J H : ℝ≥0∞)
    (V : Weights (Icc s (0:ℝ))) (W : Weights (Icc u (0:ℝ)))

theorem SelectedAt.responds_real (hu : u ≤ s) (hf : ∀ t ∈ Icc s 0, 0 < S.lam t) :
    let N := realProbe w M G J V
    let X := h.gridCLM hs.le G K J H V W N
    (∃ t, ∃ x ∈ G.cell, ∃ y ∈ domain ε, physical X t x y ≠ 0) ↔ 1/(G.N:ℝ) ≤ K := by
  intro N X
  constructor
  · rintro ⟨t,x,_,y,_,hne⟩
    apply (h.grid_ne_zero_iff hs G K J H V W hu hf).mp
    intro hz
    apply hne
    unfold X
    rw [hz]
    exact physical_zero _ _ _ _ _ _
  intro hK
  by_contra! hn
  have hr : ∀ j, coeff (0 : Space G J V (domain ε) M) (-j) =
      barPath (coeff (0 : Space G J V (domain ε) M) j) := by
    intro j
    simp only [coeff,map_zero,barPath_zero]
  have he := (h.physical_eq_iff hs G K J H V W hu hf N 0
    (realProbe_hermitian w M G J V) hr).mp (by
      intro t x hx y hy
      rw [map_zero,physical_zero]
      exact hn t x hx y hy) 1 ((label_one G K).mpr hK)
  unfold N at he
  have hpos : (1:ℤ) = 1 ∨ (1:ℤ) = -1 := Or.inl rfl
  rw [coeff_realProbe,ite_eq_left hpos,coeff,map_zero] at he
  exact probe_nonzero w M hs.le (by rw [he,extend_zero]; rfl)

end GsqgSingular.WeightedStep
