/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandSeries
public import GsqgSingular.MonotoneBandDeriv
public import GsqgSingular.BandOdd
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Pointwise bounds for the frequency derivative kernels

Differentiate the loss at a fixed separation, including zero. The
order-one heat coefficient gives an integrable envelope on every
compact interval of positive frequencies. The finite differences of
the even and odd kernels yield their distinct low-frequency powers.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k h u v η : ℝ} {w : ℝ × ℝ}

def lossRate (q k v u : ℝ) :=
  2 / k * heatCoeff q k 1 u * exp (-(v ^ 2 * u))

theorem lossDensity_hasDerivAt (q v : ℝ) (hk : 0 < k) (hu : 0 < u) :
    HasDerivAt (fun x => lossDensity q x v u) (lossRate q k v u) k := by
  have hd := ((((hasDerivAt_id' k).fun_pow 2).div_const (4*u)).neg.exp.const_sub 1).const_mul
    (heat q v u)
  unfold lossDensity damp
  convert hd using 1
  simp only [lossRate,heatCoeff,ite_eq_right (by decide : (1:ℕ) ≠ 0),Pi.neg_apply,heat,zero_pow
    (by decide : 2 ≠ 0),zero_mul,neg_zero,exp_zero,mul_one,damp,pow_one,
    Nat.factorial_one,Nat.cast_one,div_one,Nat.cast_ofNat,Nat.reduceSub]
  field_simp

private theorem lossRate_bound (q v : ℝ) (hk : 0 < k) (hh : h ∈ Ioo (k/2) (2*k))
    (hu : 0 < u) : ‖lossRate q h v u‖ ≤ 4 / k * lossDensity q (2*k) 0 u := by
  have hp := (half_pos hk).trans hh.1
  have hc := heatCoeff_nonneg q h 1 hu
  have hm : heatCoeff q h 1 u ≤ lossDensity q (2*k) 0 u := by
    refine (heatCoeff_le q h 1 hu).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (damp_anti hp.le hh.2.le hu) _)
      (heat_pos hu).le
  have hd : 2 / h ≤ 4 / k := by rw [div_le_div_iff₀ hp hk]; linarith [hh.1]
  unfold lossRate
  rw [norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
    (mul_le_mul hd hm hc (by positivity))

theorem L_hasDerivAt (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (v : ℝ) :
    HasDerivAt (fun x => L q x v) (pref q * ∫ u in Ioi 0, lossRate q k v u) k := by
  have h₁ : ∀ᶠ h in 𝓝 k, AEStronglyMeasurable (lossDensity q h v)
      (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun h => (lossDensity_integrable hq h v).1
  have hm : Measurable (lossRate q k v) := by
    unfold lossRate
    have := heatCoeff_measurable q k 1
    fun_prop
  have hu : ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0), 0 < u := ae_restrict_mem measurableSet_Ioi
  obtain ⟨_,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun h => lossDensity q h v) (F' := fun h => lossRate q h v)
    (bound := fun u => 4/k * lossDensity q (2*k) 0 u)
    (Ioo_mem_nhds (half_lt_self hk) (by linarith : k < 2*k))
    h₁ (lossDensity_integrable hq k v) hm.aestronglyMeasurable
    (hu.mono fun _ hu _ hh => lossRate_bound q v hk hh hu)
    ((lossDensity_integrable hq (2*k) 0).const_mul _)
    (hu.mono fun _ hu _ hh => lossDensity_hasDerivAt q v ((half_pos hk).trans hh.1) hu)
  exact hd.const_mul (pref q)

/-- The kernel of the operator derivative, including its value on the diagonal. -/
def gainRate (q k η : ℝ) (w : ℝ × ℝ) :=
  deriv (fun x => gain q x η w) k

theorem gain_hasDerivAt (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (η : ℝ) (w : ℝ × ℝ) :
    HasDerivAt (fun x => gain q x η w) (gainRate q k η w) k := by
  have ha := L_hasDerivAt hq hk (a w)
  have hr := L_hasDerivAt hq hk (r w)
  exact ((ha.sub hr).sub ((hr.const_sub (base q (r w))).const_mul η)).differentiableAt.hasDerivAt

theorem gainRate_measurable (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (η : ℝ) :
    Measurable (gainRate q k η) := by
  let g (v : ℝ) := pref q * ∫ u in Ioi 0, lossRate q k v u
  have mg : Measurable g := by
    have hm : Measurable (fun z : ℝ × ℝ => lossRate q k z.1 z.2) := by
      unfold lossRate
      have := heatCoeff_measurable q k 1
      fun_prop
    exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable
  have he : gainRate q k η = fun w => g (a w) - g (r w) - η * -g (r w) := by
    funext z
    have ha := L_hasDerivAt hq hk (a z)
    have hr := L_hasDerivAt hq hk (r z)
    exact ((ha.sub hr).sub ((hr.const_sub (base q (r z))).const_mul η)).deriv
  rw [he]
  unfold a r
  fun_prop

private theorem deriv_bounds_from_increments {f g : ℝ → ℝ} {df dg c C : ℝ}
    (hk : 0 < k) (hf : HasDerivAt f df k) (hg : HasDerivAt g dg k)
    (he : ∀ h ∈ Ico 0 k, c * (g k - g h) ≤ f k - f h ∧ f k - f h ≤ C * (g k - g h)) :
    c * dg ≤ df ∧ df ≤ C * dg := by
  have hl := hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE k)
  have hu := hg.tendsto_slope.mono_left (nhdsLT_le_nhdsNE k)
  have hi : ∀ᶠ h in 𝓝[<] k, c * _root_.slope g k h ≤ _root_.slope f k h ∧
      _root_.slope f k h ≤ C * _root_.slope g k h := by
    filter_upwards [Ico_mem_nhdsLT hk] with h hh
    have hd := (sub_pos.mpr hh.2).le
    rw [slope_comm g,slope_comm f,slope_def_field,slope_def_field,
      mul_div_assoc',mul_div_assoc' C]
    exact ⟨div_le_div_of_nonneg_right (he h hh).1 hd,
      div_le_div_of_nonneg_right (he h hh).2 hd⟩
  exact ⟨le_of_tendsto_of_tendsto (hu.const_mul c) hl (hi.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hl (hu.const_mul C) (hi.mono fun _ h => h.2)⟩

theorem gainRate_bounds (s : Scales q R ε) (hk : 0 < k) (hη : η ∈ Icc (0:ℝ) 2)
    (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    0 ≤ gainRate q k η w ∧ gainRate q k η w ≤ 2 * L q 1 0 * (q * k ^ (q-1)) := by
  obtain ⟨_,ha,hr,_⟩ := s.geom hw
  have hg : HasDerivAt (fun x : ℝ => x ^ q) (q * k ^ (q-1)) k :=
    hasDerivAt_rpow_const (Or.inl hk.ne')
  have hd := deriv_bounds_from_increments (c := 0) (C := 2 * L q 1 0) hk
    (gain_hasDerivAt s.exponent hk η w) hg (by
      intro t ht
      have hu := L_diff_upper s.exponent ht.1 ht.2.le (a_nonneg w)
      have hv := L_diff_upper s.exponent ht.1 ht.2.le (zero_le_one.trans hr)
      have hm := L_diff_anti s.exponent ht.1 ht.2.le (a_nonneg w)
        (by linarith : a w ≤ r w)
      have hn := sub_nonneg.mpr (L_mono s.exponent ht.1 ht.2.le (r w))
      unfold gain
      constructor
      · linarith only [hm,mul_nonneg hη.1 hn]
      · linarith only [hu,hv,mul_le_mul_of_nonneg_right hη.2 hn])
  simpa only [zero_mul] using hd

/-- The even derivative kernel is uniformly comparable to k^(q-1). -/
theorem D_deriv_kernel_bounds (s : Scales q R ε) (hk : 0 < k) (hR : k ≤ R)
    (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    2 * slope q R * (q * k ^ (q-1)) ≤ gainRate q k 2 w ∧
    gainRate q k 2 w ≤ 2 * L q 1 0 * (q * k ^ (q-1)) := by
  obtain ⟨_,ha,hr,hr'⟩ := s.geom hw
  have hg : HasDerivAt (fun x : ℝ => x ^ q) (q * k ^ (q-1)) k :=
    hasDerivAt_rpow_const (Or.inl hk.ne')
  refine deriv_bounds_from_increments hk (gain_hasDerivAt s.exponent hk 2 w) hg ?_
  intro t ht
  unfold gain
  constructor
  · linarith only [L_diff_lower s.exponent ht.1 ht.2.le hR (a_nonneg w) (by linarith),
      L_diff_lower s.exponent ht.1 ht.2.le hR (zero_le_one.trans hr) hr']
  · linarith only [L_diff_upper s.exponent ht.1 ht.2.le (a_nonneg w),
      L_diff_upper s.exponent ht.1 ht.2.le (zero_le_one.trans hr)]

/-- The odd derivative kernel has an extra cancellation and is comparable to k. -/
theorem K_deriv_kernel_bounds (s : Scales q R ε) (hk : 0 < k) (hR : k ≤ R)
    (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    oddLow q R * (2 * k) ≤ gainRate q k 0 w ∧
    gainRate q k 0 w ≤ oddHigh q * (2 * k) := by
  obtain ⟨_,ha,hr,hr'⟩ := s.geom hw
  have hg : HasDerivAt (fun x : ℝ => x ^ 2) (2 * k) k := by
    simpa using! (hasDerivAt_id' k).fun_pow 2
  refine deriv_bounds_from_increments hk (gain_hasDerivAt s.exponent hk 0 w) hg ?_
  intro t ht
  have he : gain q k 0 w - gain q t 0 w = oddDiff q t k (a w) (r w) := by
    unfold gain oddDiff
    ring
  rw [he]
  exact ⟨odd_lower s.exponent s.Rpos ht.1 ht.2.le hR (a_nonneg w) ha hr,
    odd_upper s.exponent ht.1 ht.2.le (a_nonneg w) (by linarith) hr'⟩

end GsqgSingular.Band
