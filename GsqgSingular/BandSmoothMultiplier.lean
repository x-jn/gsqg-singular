/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothFamily
public import GsqgSingular.BandSmoothGain

@[expose] public section

/-! # Uniform scalar multiplier estimates for families -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace GsqgSingular.Band.Smooth

variable {ε q r : ℝ} {φ : ℝ → ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {a : P → ℝ → ℂ}

theorem Family.potential_gain (ha : Family K a) (hc : IsCompact K)
    (hq : q ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ k > 0, ∀ (x : ℝ → ℂ) (B : ℝ),
      Integrable x → Decays x r B →
      Integrable (fun z => a p z * potential q k x z) ∧
        Decays (fun z => a p z * potential q k x z) (r+(1-q)) (C*B) := by
  obtain ⟨M,hM,h⟩ := ha.decays hc (r+(1-q)+2)
  refine ⟨M*loss q,mul_nonneg hM (loss_nonneg _),?_⟩
  intro p hp k hk x B hi hd
  refine ⟨?_,(gain hq hk hr hi hd (ha.slice p) (ha.compact hp) (h p hp)).weaken
      le_rfl (le_of_eq (by ring))⟩
  obtain ⟨A,hA,hA'⟩ := ha.support
  obtain ⟨C,hC⟩ := hA.exists_bound_of_continuousOn (ha.slice p).continuous.continuousOn
  refine (potential_integrable hq hk hi).1.bdd_mul (ha.slice p).continuous.aestronglyMeasurable
    (c := max C 0) (Eventually.of_forall fun z => ?_)
  by_cases hz : a p z = 0
  · simpa only [hz,norm_zero] using le_max_right C 0
  exact (hC z (hA' p hp hz)).trans (le_max_left _ _)

theorem Family.scalar (ha : Family K a) (h : Bump ε φ) : Family K (fun p => scalarWave φ (a p)) := by
  have h₂ : ContDiff ℝ ∞ (fun z => -deriv (b φ) z) := by
    have he : (fun z => -deriv (b φ) z) = fun z => φ z ^ 2 - φ (-z)^2 := by
      funext z
      rw [(h.b_deriv z).deriv,neg_sub]
    rw [he]
    exact (h.smooth.pow 2).sub ((h.smooth.comp contDiff_id.neg).pow 2)
  obtain ⟨A,hA,hc⟩ := ha.support
  refine ⟨(h₂.comp contDiff_snd).smul ha.smooth,A,hA,fun p hp => ?_⟩
  exact fun _ hz => hc p hp (fun he => hz (by simp [scalarWave,he]))

end GsqgSingular.Band.Smooth
