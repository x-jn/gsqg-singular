/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileKernel
public import GsqgSingular.MovingProfileGreen
public import GsqgSingular.MovingProfileExterior
public import GsqgSingular.MovingProfileSource
public import GsqgSingular.FirstProfileModes
public import GsqgSingular.BandCenter
public import GsqgSingular.GraphLevelPrincipal

@[expose] public section

/-!
# Recovering the actual frozen shear

First take the large-square limit of the velocity, at fixed height.
Then identify its derivative by local equality with the frozen symbol.
The compact error for this derivative is estimated separately.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV MovingFrame OldField EarlyKernel Stretch
open PV.Convolution (green component exteriorVelocity exterior_scaled)
open GraphLevel (signedDensity)
open Horizontal.VerticalJet (domain)
open GraphKernel (source blockIntegral)

variable {α d k R e y : ℝ} {φ : ℝ → ℝ}

theorem strip_core (hp : Band.Bump e φ) (he : e ≤ 1/10) : Core (strip φ) := by
  have hj (t : ℝ) (ht : |t| ≤ 3/4) := hp.plateau he (y := t) (by linarith)
  intro z hz
  exact (hj z.2 hz).trans (hj 0 (by norm_num)).symm

theorem strip_thin (hp : Band.Bump e φ) (he : e ≤ 1/10) : Thin (strip φ) :=
  fun z hz => hp.outer_zero he (y := z.2) (by linarith)

theorem vertical_domain (he : e ≤ 1/10) {t : ℝ} (ht : t ∈ domain e) :
    9/10 ≤ |t| ∧ |t| ≤ 11/10 :=
  FirstProfile.band_distance he (ht.elim Or.inr Or.inl)

theorem vertical_margin (he : e ≤ 1/10) (hy : |y| ≤ 1/4) (t : ℝ) (ht : t ∈ domain e) :
    |y-t| ≤ 3 := (abs_sub _ _).trans (by linarith [(vertical_domain he ht).2])

theorem density_margin (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (hy : |y| ≤ 1/4) (t : ℝ) (ht : signedDensity φ t ≠ 0) : |y-t| ≤ 3 :=
  vertical_margin he hy t (by_contra fun h => ht (GraphKernel.signed_support hp h))

theorem base_block (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hp : Band.Bump e φ)
    (he : e ≤ 1/10) (hy : |y| ≤ 1/4) :
    (Kd α d (strip φ) (0,y)).1 =
      block α d 0 y (fun t => (signedDensity φ t:ℂ)) := by
  rw [strip_horizontal ha hu hd hp,block]
  let F := fun z : Point => (outer d * green α) z * signedDensity φ (y-z.2)
  change (∫ z, F z) = _
  have hs (z : Point) (hz : 3 < |z.2|) : F z = 0 := by
    have h : signedDensity φ (y-z.2) = 0 := by
      by_contra hn
      have ht := density_margin hp he hy _ hn
      rw [sub_sub_cancel] at ht
      exact hz.not_ge ht
    simp [F,h]
  rw [slab_integral hs]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [F,Pi.mul_apply,source,Riesz.wave,GraphLevel.Principal.green_eq_potential ha hu,
    Riesz.G,mul_assoc]

theorem base_limit (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (he : e ≤ 1/10) (hy : |y| ≤ 1/4) :
    Tendsto (fun d => (Kd α d (strip φ) (0,y)).1) atTop
      (𝓝 (Band.U (Band.density φ) (α-1) y)) := by
  obtain ⟨M,hc,hb,_⟩ := GraphKernel.signed_profile hp
  have h := block_limit ha hu 0 hc.measurable hb (y := y)
    (fun t ht => density_margin hp he hy t (by simpa using ht))
  rw [GraphKernel.shear_identity ha hu hp (vertical_margin he hy),Complex.ofReal_re] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  exact (base_block ha hu hd hp he hy).symm

theorem value_limit (ha : 1 < α) (hu : α < 2) {A : ℝ} {f : Field}
    (hf : Uniform A f) (hc : Core f) {x : Point} (hx : |x.2| ≤ 13/20) :
    Tendsto (fun d => (Kd α d f x).1) atTop (𝓝 (safe α f x).1) := by
  obtain ⟨C,hC,h⟩ := exterior_scaled ha 0
  have hh : Tendsto (fun d : ℝ => C * A * d^(1-α)) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero] using (tendsto_rpow_neg_atTop
      (sub_pos.mpr ha)).const_mul (C * A)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [core_eq ha hu hd hf hc (show |x.2| ≤ 7/10 by linarith),V,Pi.sub_apply,
    Prod.fst_sub,sub_right_comm,sub_self,zero_sub,norm_neg]
  have ht := h 1 zero_lt_one d hd _ identity_radius f hf.measurable A
    (fun z => by simpa using hf.bound z) false x
  simpa only [norm_iteratedFDeriv_zero,Real.one_rpow,one_mul,Nat.cast_zero,
    sub_zero,component,Bool.false_eq_true,ite_false] using ht

theorem base_eq (ha : 1 < α) (hu : α < 2) (hp : Band.Bump e φ)
    (he : e ≤ 1/10) (hy : |y| ≤ 1/4) :
    shearField α (strip φ) y = Band.U (Band.density φ) (α-1) y :=
  tendsto_nhds_unique (value_limit ha hu (strip_shear hp he).toUniform (strip_core hp he)
    (x := (0,y)) (by dsimp; linarith)) (base_limit ha hu hp he hy)

theorem base_slope (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (hp : Band.Bump e φ) :
    β₀ α (strip φ) = Band.beta (Band.density φ) (α-1) := by
  let : IsProbabilityMeasure (Band.density φ) := hp.probability
  have hline : HasDerivAt (fun t : ℝ => ((0,t) : Point)) ((0,1) : Point) 0 :=
    (hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' _)
  have hs : HasDerivAt (shearField α (strip φ)) (β₀ α (strip φ)) 0 :=
    (((strip_shear hp s.thin).smooth ha).differentiable (by simp) (0,0)).hasFDerivAt.fst.comp_hasDerivAt
      0 hline
  apply hs.unique
  apply (Band.beta_integral s hp.profile).2.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)/4 < 0)
    (by norm_num : (0:ℝ) < 1/4)] with t ht
  exact base_eq ha hu hp s.thin (abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩)

/-- The full compact-square Jacobian differs from the uncut one by
O(d^(-1-α)) for profiles supported in the slab. -/
theorem center_asymptotic (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d A : ℝ} {f : Field}, 0 < d → Uniform A f → Thin f → Core f →
      ‖center α d f - fderiv ℝ (safe α f) 0‖ ≤ C*A*d^(-1-α) := by
  obtain ⟨C,hC,h⟩ := slab_gradient ha
  refine ⟨C,hC,fun {d A f} hd hf ht hc => ?_⟩
  rw [center,jac_eq ha hu hd hf hc (by norm_num),sub_right_comm,sub_self,zero_sub,norm_neg]
  exact h hd hf ht

theorem base_error (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d e R : ℝ} {φ : ℝ → ℝ}, 0 < d →
      Band.Scales (α-1) R e → Band.Bump e φ →
      |(entries (center α d (strip φ))).b - Band.beta (Band.density φ) (α-1)| ≤
        C*d^(-1-α) := by
  obtain ⟨C,hC,h⟩ := center_asymptotic ha hu
  refine ⟨C,hC,fun {d e R φ} hd s hp => ?_⟩
  have hh := h hd (strip_shear hp s.thin).toUniform (strip_thin hp s.thin) (strip_core hp s.thin)
  rw [mul_one] at hh
  rw [← base_slope ha hu s hp]
  exact (EarlyStretch.box_of_norm hh).b

end GsqgSingular.MovingProfile
end
