module

public import GsqgSingular.ActualBound
public import GsqgSingular.FiniteODE
public import GsqgSingular.GalerkinBounds
public import GsqgSingular.GalerkinLimit
public import GsqgSingular.ModeRegularity
public import GsqgSingular.Stability
public import GsqgSingular.Conservation

@[expose] public section

/-! # Periodic smooth local theory in the singular range -/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular
open Galerkin

variable {α T : ℝ} {f : Field}

/-- A common positive interval for any collection of smooth periodic data
with bounded inhomogeneous H⁴ norm. -/
theorem uniformDuration (hα : 1 < α) (hu : α ≤ 2) :
    Lifetime.UniformDuration α (fun g => hsEnergy 4 (fourier g)) := by
  intro K
  obtain ⟨S, hS, hB⟩ := uniform_bounds hα hu K
  refine ⟨S, hS, ?_⟩
  intro g hg hK
  choose a ha using fun N => truncated_exists hα hu hS N (fourier g)
    (Synthesis.fourier_symmetric g)
  obtain ⟨b, hi, hs, hr, ho⟩ := limit_exists hu hS ha (hB g hg hK a ha)
  exact existsThrough_of_modes hu hS hg hi hs hr ho

/-- The maximal pair exists and is unique. Finite lifetime forces
divergence of the integral of the order-α Wiener seminorm. -/
theorem localTheory (hα : 1 < α) (hu : α ≤ 2) : LocalTheory α :=
  Lifetime.local_theory_of_energy hα hu (Stability.unique_closed hα hu)
    (uniformDuration hα hu) (energyEstimate hα hu 4)

/-- The admissible positive closed times form an open initial interval. -/
theorem through_iff (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f) (hT : 0 < T) :
    ExistsThrough α f T ↔ ENNReal.ofReal T < lifetime α f := by
  obtain ⟨_, _, hm, _⟩ := localTheory hα hu f hf
  exact Lifetime.closed_iff hm hT

/-- To obtain a genuine singularity for a particular smooth datum it
suffices to rule out global smooth evolution of that same datum. -/
theorem finite_iff (hα : 1 < α) (hu : α ≤ 2) (hf : Datum f) :
    (∃ T, BlowupAt α T f) ↔ lifetime α f ≠ ⊤ := by
  constructor
  · rintro ⟨T, _, _, h, _⟩
    rw [h]
    exact ENNReal.ofReal_ne_top
  · intro hn
    obtain ⟨T, _, h⟩ := Lifetime.blowup_at_of_le (localTheory hα hu) hf
      (ENNReal.ofReal_toReal hn).symm.le
    exact ⟨T, h⟩

end GsqgSingular
