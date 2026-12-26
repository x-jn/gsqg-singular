/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfilePhysical
public import GsqgSingular.RecoveryEnergyExterior
public import GsqgSingular.TrialSource

@[expose] public section

/-!
# Cell hypotheses for every first-strip trial

The mass estimate holds before any fixed-point identification, without
the nesting assumption used to recover the true velocity.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter MeasureTheory Scales TrialYoung
open TrialUpdate (Trials)
open scoped Real

variable {α b δ B c C t : ℝ} {Ω : ℕ → Schauder.Window} {n : ℕ}
  {z : Trials Ω α b δ c C}

theorem trial_mass (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)
    (hf : 0 < δ) (z : Trials Ω α b δ c C) (ht : t ∈ Icc 0 (T b)) :
    (∫ q in cell, ‖initialData ha hu B n (1/16) z t q‖) ≤ π * δ/2 * mass n 0 z := by
  have hc := (RecoveryEnergy.younger_regular ha hu B n z 0 ht).1.continuous
  have hi := restrict_integrable π (2 * (1/16) * δ) hc
  refine (setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _)).trans ?_
  have hh := restrict_mass Real.pi_pos.le (by positivity : 0 ≤ 2 * (1/16) * δ)
    hc (A := mass n 0 z) (by
      intro x _
      have hx := younger_range ha hu hf B n z 0 ⟨t,ht⟩ x
      rw [abs_of_nonneg hx.1]
      exact hx.2)
  simp only [Real.norm_eq_abs]
  exact hh.trans_eq (by ring)

theorem OnCell.trial (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)
    (hf : 0 < δ) (z : Trials Ω α b δ c C) :
    OnCell (T b) δ (initialData ha hu B n (1/16) z) := by
  refine ⟨fun t ht => ?_,fun t ht q _ hq => ?_,⟨_,fun t ht => trial_mass ha hu B n hf z ht⟩⟩
  · exact (restrict_integrable π (2 * (1/16) * δ)
      (RecoveryEnergy.younger_regular ha hu B n z 0 ht).1.continuous).integrableOn
  · exact (restrict_support hq).2.trans_eq (by ring)

end GsqgSingular.FirstProfile
