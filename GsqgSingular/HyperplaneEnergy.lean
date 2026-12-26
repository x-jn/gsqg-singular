/- The AC composition and bracket arguments adapt Jianuo Xu, x-jn/gsqg-blowup,
   Gsqg/Forced.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   The moving-form comparison below uses finite increments in place of an
   almost-everywhere derivative of the family of operators. -/
module

public import GsqgSingular.HyperplaneBasic

@[expose] public section

/-!
# Integral form of `ev:mon` for integrable sources

Freeze the form at the left endpoint of each short interval, retaining its
known linear decrease. The resulting upper comparison is absolutely continuous.
Its derivative has an error bounded by a continuous factor vanishing at the
left endpoint times the integrable speed. Continuous induction accumulates
at most ε times the integral of the speed. This works even when the family
of forms has a singular continuous component.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {a t b s u : ℝ}

/-- Integrate local upper comparisons. Only the comparison functions `w`
need be absolutely continuous. -/
private theorem compare_ac {f g e : ℝ → ℝ} (hat : a ≤ t)
    (hf : ContinuousOn f (Icc a t)) (hg : IntervalIntegrable g volume a t)
    (he : IntervalIntegrable e volume a t) (he₀ : ∀ u, 0 ≤ e u)
    (h : ∀ s ∈ Ico a t, ∃ w R : ℝ → ℝ,
      AbsolutelyContinuousOnInterval w a t ∧
      (∀ u ∈ Icc s t, f u - f s ≤ w u - w s) ∧
      ContinuousOn R (Icc a t) ∧ R s = 0 ∧
      ∀ᵐ r, r ∈ Icc a t → deriv w r ≤ g r + R r * e r) :
    f t - f a ≤ ∫ r in a..t, g r := by
  have hε (ε : ℝ) (hε : 0 < ε) :
      f t - f a ≤ (∫ r in a..t, g r) + ε * ∫ r in a..t, e r := by
    let G r := g r + ε * e r
    have hG : IntervalIntegrable G volume a t := hg.add (he.const_mul ε)
    let B u := f a + ∫ r in a..u, G r
    have hB : ContinuousOn B (Icc a t) := continuousOn_const.add
      ((hG.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn.mono
        Icc_subset_uIcc)
    have closed : IsClosed ({u | f u ≤ B u} ∩ Icc a t) := by
      rw [inter_comm]
      exact isClosed_Icc.isClosed_le hf hB
    have hc : Icc a t ⊆ {u | f u ≤ B u} := by
      apply closed.Icc_subset_of_forall_mem_nhdsWithin
      · simp [B]
      rintro s ⟨(hsB : f s ≤ B s), hs⟩
      obtain ⟨w, R, hw, hcomp, hR, hRs, hd⟩ := h s hs
      have hs' := Ico_subset_Icc_self hs
      have hlim : Tendsto R (𝓝[≥] s) (𝓝 (R s)) :=
        (hR s hs').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
      obtain ⟨v, hv, hv'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
        (hlim (Iio_mem_nhds (show R s < ε by rwa [hRs])))
      filter_upwards [Ioc_mem_nhdsGT hs.2, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv)]
        with u hu huv
      have hu' : u ∈ Icc a t := ⟨hs.1.trans hu.1.le, hu.2⟩
      have hsub := uIcc_subset_uIcc (Icc_subset_uIcc hs') (Icc_subset_uIcc hu')
      have hint : w u - w s ≤ ∫ r in s..u, G r := by
        rw [← (hw.mono hsub).integral_deriv_eq_sub]
        apply intervalIntegral.integral_mono_ae_restrict hu.1.le
          (hw.mono hsub).intervalIntegrable_deriv (hG.mono_set hsub)
        filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Icc] with r hr hr'
        have hrR : R r < ε := hv' ⟨hr'.1, lt_of_le_of_lt hr'.2 huv⟩
        exact (hr (Icc_subset_Icc hs.1 hu.2 hr')).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hrR.le (he₀ r)))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hG.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hs'))) (hG.mono_set hsub)
      change f u ≤ B u
      unfold B at hsB ⊢
      linarith only [hsB, hint, hsplit, hcomp u (Ioc_subset_Icc_self hu)]
    have ht : f t ≤ B t := hc (right_mem_Icc.mpr hat)
    unfold B G at ht
    rw [intervalIntegral.integral_add hg (he.const_mul ε),
      intervalIntegral.integral_const_mul] at ht
    linarith
  have hlim : Tendsto (fun ε : ℝ => (∫ r in a..t, g r) + ε * ∫ r in a..t, e r)
      (𝓝[>] 0) (𝓝 ((∫ r in a..t, g r) + 0 * ∫ r in a..t, e r)) :=
    tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds)
  simpa only [zero_mul, add_zero] using
    (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε' => hε ε hε'))

private theorem pair_ac {E : Type*} [NormedAddCommGroup E] {X Y : ℝ → E}
    (hX : AbsolutelyContinuousOnInterval X a t) (hY : AbsolutelyContinuousOnInterval Y a t) :
    AbsolutelyContinuousOnInterval (fun r => (X r, Y r)) a t := by
  apply squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun u => ?_)
    (by simpa using Tendsto.add hX hY)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => max_le
    (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

private theorem smooth_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {X : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hX : AbsolutelyContinuousOnInterval X a t) :
    AbsolutelyContinuousOnInterval (fun r => f (X r)) a t := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hX.continuousOn)
    hf.locallyLipschitz.locallyLipschitzOn
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hX

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X Y F : ℝ → E}

theorem inner_integrable (hX : ContinuousOn X (uIcc a t))
    (hF : IntervalIntegrable F volume a t) :
    IntervalIntegrable (fun r => ⟪X r, F r⟫) volume a t := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hX
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (intervalIntegrable_iff.mp (hF.norm.const_mul M))
    (Continuous.comp_aestronglyMeasurable₂ (g := inner ℝ) continuous_inner
      ((hX.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      hF.aestronglyMeasurable_restrict_uIoc) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_right (hM r (uIoc_subset_uIcc hr)) (norm_nonneg _))

theorem bracket_integrable (J : Rotation E) (hY : ContinuousOn Y (uIcc a t))
    (hF : IntervalIntegrable F volume a t) :
    IntervalIntegrable (fun r => bracket J (Y r) (F r)) volume a t :=
  inner_integrable (J.op.continuous.comp_continuousOn hY) hF

/-- Differentiate the pairing along one homogeneous and one driven path. -/
theorem bracket_deriv (J : Rotation E) {H : E →L[ℝ] E} {k : ℝ}
    (hH : Symmetric H) (dy : HasDerivAt Y (generator J k H (Y s)) s)
    (dx : HasDerivAt X (generator J k H (X s) + F s) s) :
    HasDerivAt (fun r => bracket J (Y r) (X r)) (bracket J (Y s) (F s)) s := by
  have h : bracket J (Y s) (generator J k H (X s) + F s) +
      bracket J (generator J k H (Y s)) (X s) = bracket J (Y s) (F s) := by
    have hc := bracket_cancel J hH k (Y s) (X s)
    unfold bracket at hc ⊢
    rw [inner_add_right, add_right_comm, hc, zero_add]
  rw [← h]
  exact (J.op.hasFDerivAt.comp_hasDerivAt s dy).inner ℝ dx

namespace Evolution

variable {S : Evolution E a t b}

/-- The integral bracket equation of `ev:mon`, including one-sided time endpoints. -/
theorem bracket_integral (hY : S.Orbit 0 Y) (hX : S.Orbit F X)
    (hs : s ∈ Icc a t) (hu : u ∈ Icc a t) :
    bracket S.J (Y u) (X u) - bracket S.J (Y s) (X s) =
      ∫ r in s..u, bracket S.J (Y r) (F r) := by
  let m r := bracket S.J (Y r) (X r)
  have hm : AbsolutelyContinuousOnInterval m a t := by
    have hc : ContDiff ℝ 1 (fun p : E × E => bracket S.J p.1 p.2) :=
      (S.J.op.contDiff.comp contDiff_fst).inner ℝ contDiff_snd
    exact smooth_ac (f := fun p : E × E => bracket S.J p.1 p.2)
      (X := fun r => (Y r, X r)) hc (pair_ac hY.1 hX.1)
  have hsub := uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc hu)
  change m u - m s = _
  rw [← (hm.mono hsub).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hY.2, hX.2] with r dy dx hr
  have hr' := uIcc_subset_Icc hs hu (uIoc_subset_uIcc hr)
  have dy' : HasDerivAt Y (S.A r (Y r)) r := by simpa only [Pi.zero_apply, add_zero] using dy hr'
  exact (bracket_deriv S.J (k := S.κ r) (F := F) (S.symm r hr') dy' (dx hr')).deriv

theorem bracket_constant (hY : S.Orbit 0 Y) (hX : S.Orbit 0 X)
    (hs : s ∈ Icc a t) (hu : u ∈ Icc a t) :
    bracket S.J (Y u) (X u) = bracket S.J (Y s) (X s) := by
  apply sub_eq_zero.mp
  rw [bracket_integral hY hX hs hu]
  simp [bracket]

end Evolution

/-- The fixed-operator part of the energy derivative. -/
theorem fixed_deriv {H : E →L[ℝ] E} {v : E} (hH : Symmetric H)
    (dx : HasDerivAt X v u) :
    HasDerivAt (fun r => energy H (X r)) (2 * ⟪H (X u), v⟫) u := by
  have hd := dx.inner ℝ (H.hasFDerivAt.comp_hasDerivAt u dx)
  change HasDerivAt _ (⟪X u, H v⟫ + ⟪v, H (X u)⟫) u at hd
  rw [← hH, real_inner_comm (H (X u)), ← two_mul] at hd
  exact hd

private def frozen (p q b : ℝ) (H : E →L[ℝ] E) (X : ℝ → E) (s u : ℝ) :=
  p * ‖X u‖ ^ 2 + q * (energy H (X u) - b * (u - s) * ‖X u‖ ^ 2)

private theorem frozen_ac (p q b : ℝ) (H : E →L[ℝ] E) (s : ℝ)
    (hX : AbsolutelyContinuousOnInterval X a t) :
    AbsolutelyContinuousOnInterval (frozen p q b H X s) a t := by
  have hn : AbsolutelyContinuousOnInterval (fun r => ‖X r‖ ^ 2) a t :=
    smooth_ac (f := fun x : E => ‖x‖ ^ 2) (contDiff_id.norm_sq ℝ) hX
  have he : AbsolutelyContinuousOnInterval (fun r => energy H (X r)) a t :=
    smooth_ac (f := energy H) (contDiff_id.inner ℝ H.contDiff) hX
  have hb : AbsolutelyContinuousOnInterval (fun r => b * (r - s)) a t :=
    (show ContDiff ℝ 1 (fun r : ℝ => b * (r - s)) from
      contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
  exact (hn.const_mul p).add ((he.sub (hb.mul hn)).const_mul q)

private theorem frozen_deriv (p q b s : ℝ) {H : E →L[ℝ] E} {v : E} (hH : Symmetric H)
    (dx : HasDerivAt X v u) :
    HasDerivAt (frozen p q b H X s)
      (p * (2 * ⟪X u, v⟫) +
        q * (2 * ⟪H (X u), v⟫ - (b * ‖X u‖ ^ 2 + b * (u - s) * (2 * ⟪X u, v⟫)))) u := by
  have db := (((hasDerivAt_id' u).sub_const s).const_mul b).mul dx.norm_sq
  rw [mul_one] at db
  exact (dx.norm_sq.const_mul p).add (((fixed_deriv hH dx).sub db).const_mul q)

namespace Evolution

variable {S : Evolution E a t b}

/-- At each point where the equation holds, the upper right slopes obey
the differential inequality of `ev:mon`, even if the energy has no derivative. -/
theorem energy_slope (hs : s ∈ Ico a t) (dx : HasDerivAt X (S.A s (X s) + F s) s)
    {c : ℝ} (hc : -b * ‖X s‖ ^ 2 + 2 * ⟪S.H s (X s), F s⟫ < c) :
    ∀ᶠ u in 𝓝[>] s, slope (fun r => energy (S.H r) (X r)) s u < c := by
  have hs' := Ico_subset_Icc_self hs
  have hd := frozen_deriv 0 1 b s (S.symm s hs') dx
  have hA : ⟪S.H s (X s), S.A s (X s)⟫ = 0 := energy_cancel _ _ _ _
  simp only [zero_mul, zero_add, one_mul, sub_self, mul_zero, add_zero,
    inner_add_right, hA] at hd
  have hlim := hd.tendsto_slope.mono_left
    (nhdsWithin_mono s (show Ioi s ⊆ {s}ᶜ from fun _ h => ne_of_gt h))
  filter_upwards [Ioc_mem_nhdsGT hs.2, hlim.eventually (gt_mem_nhds
    (show 2 * ⟪S.H s (X s), F s⟫ - b * ‖X s‖ ^ 2 < c by linarith only [hc]))]
    with u hu hcu
  apply lt_of_le_of_lt _ hcu
  rw [slope_def_field, slope_def_field]
  apply (div_le_div_iff_of_pos_right (sub_pos.mpr hu.1)).mpr
  simp only [frozen, zero_mul, zero_add, one_mul, sub_self, mul_zero, sub_zero]
  linarith only [S.decreasing s hs' u ⟨hs.1.trans hu.1.le, hu.2⟩ hu.1.le (X u)]

/-- Integrate an upper bound for a linear combination of the norm square and
energy. The coefficient of the moving form is nonnegative. -/
theorem combine_le_integral (hat : a ≤ t) (hX : S.Orbit F X)
    (hF : IntervalIntegrable F volume a t) (p : ℝ) {q : ℝ} (hq : 0 ≤ q)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a t)
    (h : ∀ r ∈ Icc a t, p * (2 * ⟪X r, S.A r (X r) + F r⟫) +
      q * (2 * ⟪S.H r (X r), F r⟫ - b * ‖X r‖ ^ 2) ≤ g r) :
    (p * ‖X t‖ ^ 2 + q * energy (S.H t) (X t)) -
    (p * ‖X a‖ ^ 2 + q * energy (S.H a) (X a)) ≤ ∫ r in a..t, g r := by
  let v r := S.A r (X r) + F r
  have hv : IntervalIntegrable v volume a t :=
    ((S.contA.clm_apply hX.continuous).intervalIntegrable_of_Icc hat).add hF
  let f r := p * ‖X r‖ ^ 2 + q * energy (S.H r) (X r)
  have hf : ContinuousOn f (Icc a t) :=
    (continuousOn_const.mul (hX.continuous.norm.pow 2)).add
      (continuousOn_const.mul (hX.continuous.inner (S.contH.clm_apply hX.continuous)))
  refine compare_ac hat hf hg (hv.norm.const_mul (2 * q))
    (fun _ => mul_nonneg (by positivity) (norm_nonneg _)) ?_
  intro s hs
  have hs' := Ico_subset_Icc_self hs
  let d r := S.H s (X r) - S.H r (X r) - (b * (r - s)) • X r
  have hd : ContinuousOn d (Icc a t) :=
    ((continuousOn_const.clm_apply hX.continuous).sub
      (S.contH.clm_apply hX.continuous)).sub
        ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).smul hX.continuous)
  refine ⟨frozen p q b (S.H s) X s, fun r => ‖d r‖,
    frozen_ac _ _ _ _ _ hX.1, ?_, hd.norm, by simp [d], ?_⟩
  · intro u hu
    unfold f frozen
    simp only [sub_self, mul_zero, zero_mul, sub_zero]
    have hdec := S.decreasing s hs' u ⟨hs.1.trans hu.1, hu.2⟩ hu.1 (X u)
    linarith only [mul_le_mul_of_nonneg_left hdec hq]
  · filter_upwards [hX.2] with r dx hr
    rw [(frozen_deriv p q b s (S.symm s hs') (dx hr)).deriv]
    have hA : ⟪S.H r (X r), S.A r (X r)⟫ = 0 := energy_cancel _ _ _ _
    have hv' : ⟪S.H r (X r), v r⟫ = ⟪S.H r (X r), F r⟫ := by
      unfold v
      rw [inner_add_right, hA, zero_add]
    have herr := mul_le_mul_of_nonneg_left (real_inner_le_norm (d r) (v r)) hq
    have heq : ⟪d r, v r⟫ =
        ⟪S.H s (X r), v r⟫ - ⟪S.H r (X r), F r⟫ - (b * (r - s)) * ⟪X r, v r⟫ := by
      unfold d
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, hv']
    rw [heq] at herr
    unfold v at herr
    change _ ≤ g r + ‖d r‖ * (2 * q * ‖S.A r (X r) + F r‖)
    linarith only [herr, h r hr]

/-- Integral energy inequality on the entire interval with no differentiability
hypothesis on `H` and no continuity hypothesis on the forcing. -/
theorem energy_integral (hat : a ≤ t) (hX : S.Orbit F X)
    (hF : IntervalIntegrable F volume a t) :
    energy (S.H t) (X t) - energy (S.H a) (X a) ≤
      ∫ r in a..t, -b * ‖X r‖ ^ 2 + 2 * ⟪S.H r (X r), F r⟫ := by
  have hH : ContinuousOn (fun r => S.H r (X r)) (uIcc a t) := by
    rw [uIcc_of_le hat]
    exact S.contH.clm_apply hX.continuous
  have hg := (((hX.continuous.norm.pow 2).intervalIntegrable_of_Icc
    (μ := volume) hat).const_mul (-b)).add ((inner_integrable hH hF).const_mul 2)
  have h := combine_le_integral hat hX hF 0 (show (0 : ℝ) ≤ 1 by exact zero_le_one)
    hg (fun _ _ => by dsimp; linarith)
  simpa only [zero_mul, zero_add, one_mul, Pi.pow_apply] using h

/-- Homogeneous energy is nonincreasing, including the frozen case. -/
theorem energy_antitone (hb : 0 ≤ b) (hX : S.Orbit 0 X) :
    AntitoneOn (fun r => energy (S.H r) (X r)) (Icc a t) := by
  intro s hs u hu hsu
  have hi : IntervalIntegrable (0 : ℝ → E) volume s u := intervalIntegrable_const
  have h := energy_integral hsu (hX.restrict hs.1 hu.2 hsu) hi
  apply sub_nonpos.mp
  refine h.trans ?_
  simp only [Pi.zero_apply, inner_zero_right, mul_zero, add_zero, intervalIntegral.integral_const_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb)
    (intervalIntegral.integral_nonneg_of_forall hsu (fun _ => sq_nonneg _))

end Evolution
end GsqgSingular.Hyperplane
