/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothGain
public import GsqgSingular.BandSmoothFamily

@[expose] public section

/-!
# Iterated regularization of localized scalar integral equations

Starting with a bound in L¹ suffices for this version. The loss is one
power in the inversion step rather than the L² Sobolev embedding loss.
The argument uses no initial continuity and allows k to approach zero.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped FourierTransform ContDiff
namespace GsqgSingular.Band.Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {m b : P → ℝ → ℂ} {q C₀ : ℝ}

theorem iterate (hq : q ∈ Ioo (0:ℝ) 1) (hc : IsCompact K) (hm : Family K m)
    (C₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ k > 0, ∀ f : ℝ → ℂ,
      Integrable f → (∫ z, ‖f z‖) ≤ C₀ →
      (f =ᵐ[volume] fun z => m p z * potential q k f z) →
      Decays f (n * (1-q)) C := by
  induction n with
  | zero =>
    refine ⟨|C₀|,abs_nonneg _,fun _ _ _ _ _ _ h _ => ?_⟩
    rw [Nat.cast_zero,zero_mul]
    exact Decays.base (h.trans (le_abs_self C₀))
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨M,hM,hd⟩ := hm.decays hc (n*(1-q)+(1-q)+2)
    refine ⟨M*C*loss q,mul_nonneg (by positivity) (loss_nonneg _),?_⟩
    intro p hp k hk f hi hf he
    have hs := sub_pos.mpr hq.2
    have hg := gain hq hk (by positivity) hi (h p hp k hk f hi hf he)
      (hm.slice p) (hm.compact hp) (hd p hp)
    refine ⟨hg.nonneg,fun x => ?_⟩
    rw [Real.fourier_congr_ae he,Nat.cast_succ,add_mul,one_mul]
    exact hg.bound x

theorem decay_output (hq : q ∈ Ioo (0:ℝ) 1) (hc : IsCompact K)
    (hm : Family K m) (hb : Family K b) (C₀ r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ k > 0, ∀ f : ℝ → ℂ,
      Integrable f → (∫ z, ‖f z‖) ≤ C₀ →
      (f =ᵐ[volume] fun z => m p z * potential q k f z) →
      Decays (fun z => b p z * potential q k f z) r C := by
  have hs := sub_pos.mpr hq.2
  obtain ⟨n,hn⟩ := exists_nat_gt (r/(1-q))
  obtain ⟨C,hC,h⟩ := iterate hq hc hm C₀ n
  obtain ⟨M,hM,hd⟩ := hb.decays hc (n*(1-q)+(1-q)+2)
  refine ⟨M*C*loss q,mul_nonneg (by positivity) (loss_nonneg _),?_⟩
  intro p hp k hk f hi hf he
  exact (gain hq hk (by positivity) hi (h p hp k hk f hi hf he)
    (hb.slice p) (hb.compact hp) (hd p hp)).weaken
      (((div_lt_iff₀ hs).mp hn).le.trans (le_add_of_nonneg_right hs.le)) le_rfl

theorem regularity (hq : q ∈ Ioo (0:ℝ) 1) (hc : IsCompact K)
    (hm : Family K m) (hb : Family K b) (C₀ : ℝ) :
    ∃ D : ℕ → ℝ, ∀ p ∈ K, ∀ k > 0, ∀ f : ℝ → ℂ,
      Integrable f → (∫ z, ‖f z‖) ≤ C₀ →
      (f =ᵐ[volume] fun z => m p z * potential q k f z) →
      ∃ g : ℝ → ℂ, (g =ᵐ[volume] fun z => b p z * potential q k f z) ∧
        ContDiff ℝ ∞ g ∧ ∀ n : ℕ, ∀ z : ℝ, ‖iteratedDeriv n g z‖ ≤ D n := by
  choose M _ hM using fun n : ℕ => decay_output hq hc hm hb C₀ ((n:ℝ)+2)
  refine ⟨fun n => (2*π)^n * (M n * tailMass),?_⟩
  intro p hp k hk f hi hf he
  have hI : Integrable (fun z => b p z * potential q k f z) := by
    obtain ⟨A,hA,hA'⟩ := hb.support
    obtain ⟨C,hC⟩ := hA.exists_bound_of_continuousOn (hb.slice p).continuous.continuousOn
    refine (potential_integrable hq hk hi).1.bdd_mul (hb.slice p).continuous.aestronglyMeasurable
      (c := max C 0) (Eventually.of_forall fun z => ?_)
    by_cases hz : b p z = 0
    · simpa only [hz,norm_zero] using le_max_right C 0
    exact (hC z (hA' p hp hz)).trans (le_max_left _ _)
  obtain ⟨ha,hd,hb'⟩ := reconstruct_spec hI M (fun n => hM n p hp k hk f hi hf he)
  exact ⟨_,ha.symm,hd,hb'⟩

end GsqgSingular.Band.Smooth
