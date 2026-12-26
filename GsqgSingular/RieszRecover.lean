/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothIteration

@[expose] public section

/-!
# Smoothing with an additional compact, smooth forcing

The repeated images of a strip contribute a smooth forcing to the
localized line equation. Every application of the singular line kernel
still gains 1-q derivatives in the Fourier decay scale.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped FourierTransform ContDiff
namespace GsqgSingular.Riesz
open Band.Smooth

variable {f m g : ℝ → ℂ} {q k r C D : ℝ}

theorem compact_decays (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) (r : ℝ) :
    ∃ C, Decays m r C := by
  have h : Family ({0} : Set ℝ) (fun _ => m) :=
    ⟨hm.comp contDiff_snd,tsupport m,hc,fun _ _ => subset_tsupport _⟩
  obtain ⟨C,_,he⟩ := h.decays isCompact_singleton r
  exact ⟨C,he 0 rfl⟩

theorem sum_decays (hf : Decays f r C) (hg : Decays g r D)
    (hi : Integrable f) (hj : Integrable g) :
    Decays (fun z => f z + g z) r (C+D) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,fun ξ => ?_⟩
  have he : 𝓕 (fun z => f z + g z) ξ = 𝓕 f ξ + 𝓕 g ξ := by
    rw [fourier_phase,fourier_phase,fourier_phase,
      ← integral_add (Band.transform_integrable hi _) (Band.transform_integrable hj _)]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_add _ _ _)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (W_pos r ξ).le).trans ?_
  rw [mul_add]
  exact add_le_add (hf.bound ξ) (hg.bound ξ)

theorem forced_iteration (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k)
    (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m)
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (hi : Integrable f) (he : f =ᵐ[volume] fun t => m t * Band.potential q k f t + g t)
    (n : ℕ) : ∃ C, Decays f (n*(1-q)) C := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact ⟨_,Decays.base le_rfl⟩
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih
    have h₀ : 0 < 1-q := sub_pos.mpr hq.2
    have hj : Integrable g := hg.continuous.integrable_of_hasCompactSupport hs
    have ht : Integrable (fun t => m t * Band.potential q k f t) := by
      refine (hi.sub hj).congr ?_
      filter_upwards [he] with t h
      rw [Pi.sub_apply,h,add_sub_cancel_right]
    obtain ⟨D,hD⟩ := compact_decays hm hc (n*(1-q)+(1-q)+2)
    obtain ⟨M,hM⟩ := compact_decays hg hs (n*(1-q)+(1-q))
    have hw := sum_decays (gain hq hk (by positivity) hi hC hm hc hD) hM ht hj
    refine ⟨_,hw.nonneg,fun ξ => ?_⟩
    rw [Real.fourier_congr_ae he,Nat.cast_succ,add_mul,one_mul]
    exact hw.bound ξ

theorem forced_smoothing (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k)
    (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m)
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (hi : Integrable f) (he : f =ᵐ[volume] fun t => m t * Band.potential q k f t + g t) :
    ∃ F : ℝ → ℂ, f =ᵐ[volume] F ∧ ContDiff ℝ ∞ F := by
  have hd (j : ℕ) : ∃ C, Decays f ((j:ℝ)+2) C := by
    have h₀ := sub_pos.mpr hq.2
    obtain ⟨n,hn⟩ := exists_nat_gt (((j:ℝ)+2)/(1-q))
    obtain ⟨C,hC⟩ := forced_iteration hq hk hm hc hg hs hi he n
    exact ⟨C,hC.weaken ((div_lt_iff₀ h₀).mp hn).le le_rfl⟩
  choose M hM using hd
  obtain ⟨he',hs',_⟩ := reconstruct_spec hi M hM
  exact ⟨_,he',hs'⟩

end GsqgSingular.Riesz
