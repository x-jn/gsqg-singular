/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandForm

@[expose] public section

/-!
# The odd heat kernel and the small-frequency scale of K

The additional cancellation between a direct and a reflected point
changes the relevant horizontal power from k^q to k². The estimate is
on finite differences, so it includes the zero-frequency endpoint.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Band

variable {q R ε k h u a₀ r₀ B : ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}

def oddDiff (q k h a₀ r₀ : ℝ) :=
  (L q h a₀ - L q k a₀) - (L q h r₀ - L q k r₀)

def oddDensity (q k h a₀ r₀ u : ℝ) :=
  (heat q a₀ u - heat q r₀ u) * (damp k u - damp h u)

theorem odd_integrable (hq : q ∈ Ioo (0:ℝ) 1) (k h a₀ r₀ : ℝ) :
    IntegrableOn (oddDensity q k h a₀ r₀) (Ioi 0) := by
  refine ((L_diff_integrable hq k h a₀).sub
    (L_diff_integrable hq k h r₀)).congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, oddDensity, sub_mul]

theorem odd_integral (hq : q ∈ Ioo (0:ℝ) 1) (k h a₀ r₀ : ℝ) :
    oddDiff q k h a₀ r₀ = pref q * ∫ u in Ioi 0, oddDensity q k h a₀ r₀ u := by
  rw [oddDiff, L_diff hq, L_diff hq, ← mul_sub, ← integral_sub
    (L_diff_integrable hq k h a₀) (L_diff_integrable hq k h r₀)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [oddDensity, sub_mul]

theorem odd_pos (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k) (hkh : k < h)
    (ha : 0 ≤ a₀) (har : a₀ < r₀) : 0 < oddDiff q k h a₀ r₀ := by
  rw [odd_integral hq]
  apply mul_pos (pref_pos hq)
  have hx (u : ℝ) (hu : 0 < u) : 0 < oddDensity q k h a₀ r₀ u := by
    refine mul_pos (sub_pos.mpr ?_) (sub_pos.mpr ?_)
    · apply mul_lt_mul_of_pos_left _ (rpow_pos_of_pos hu _)
      exact exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ har ha (by decide : 2 ≠ 0)) hu))
    · exact exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right
        (pow_lt_pow_left₀ hkh hk (by decide : 2 ≠ 0)) (by positivity)))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hx u hu).le)
    (odd_integrable hq _ _ _ _),
    inter_eq_right.mpr (show Ioi (0:ℝ) ⊆ Function.support (oddDensity q k h a₀ r₀) from
      fun u hu => (hx u hu).ne'), volume_Ioi]
  exact ENNReal.zero_lt_top

private theorem damp_diff_bounds (k h u : ℝ) :
    damp h u * ((h ^ 2 - k ^ 2) / (4 * u)) ≤ damp k u - damp h u ∧
    damp k u - damp h u ≤ damp k u * ((h ^ 2 - k ^ 2) / (4 * u)) := by
  have he : damp h u * exp ((h ^ 2 - k ^ 2) / (4 * u)) = damp k u := by
    unfold damp
    rw [← exp_add]
    congr 1
    ring
  have he' : damp k u * exp (-((h ^ 2 - k ^ 2) / (4 * u))) = damp h u := by
    unfold damp
    rw [← exp_add]
    congr 1
    ring
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp ((h ^ 2 - k ^ 2) / (4 * u)))
    (damp_pos h u).le
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-((h ^ 2 - k ^ 2) / (4 * u))))
    (damp_pos k u).le
  rw [he] at h₁
  rw [he'] at h₂
  constructor <;> linarith only [h₁,h₂]

private theorem damp_compare (hR : 0 < R) (hk : 0 ≤ k) (hkh : k ≤ h) (hh : h ≤ R)
    (hu : 0 < u) :
    (h ^ 2 - k ^ 2) / (3 * R ^ 2) * (damp R u - damp (2*R) u) ≤ damp k u - damp h u := by
  have hδ := sub_nonneg.mpr (pow_le_pow_left₀ hk hkh 2)
  have hb := (damp_diff_bounds R (2*R) u).2
  refine (mul_le_mul_of_nonneg_left hb
    (div_nonneg hδ (by positivity : 0 ≤ 3 * R ^ 2))).trans ?_
  rw [show (h ^ 2 - k ^ 2) / (3 * R ^ 2) * (damp R u * (((2*R)^2 - R^2) / (4*u))) =
    damp R u * ((h ^ 2 - k ^ 2) / (4*u)) by field_simp; ring]
  exact (mul_le_mul_of_nonneg_right (damp_anti (hk.trans hkh) hh hu)
    (div_nonneg hδ (by positivity))).trans (damp_diff_bounds k h u).1

def oddMajor (q u : ℝ) : ℝ := (heat q 0 u - heat q 3 u) / (4*u)

theorem oddMajor_nonneg (q : ℝ) (hu : 0 < u) : 0 ≤ oddMajor q u :=
  div_nonneg (sub_nonneg.mpr (heat_anti q le_rfl (by norm_num) hu)) (by positivity)

private theorem oddMajor_near (q : ℝ) (hu : 0 < u) :
    oddMajor q u ≤ 3 * u ^ (q / 2 - 1) := by
  unfold oddMajor heat
  rw [div_le_iff₀ (by positivity : 0 < 4 * u), zero_pow (by decide : 2 ≠ 0),
    zero_mul, neg_zero, exp_zero]
  have hp := rpow_pos_of_pos hu (q/2-1)
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-((3:ℝ)^2 * u))) hp.le,
    mul_pos hp hu]

private theorem oddMajor_far (q : ℝ) (hu : 0 < u) :
    oddMajor q u ≤ u ^ (q / 2 - 2) := by
  unfold oddMajor
  rw [show q / 2 - 2 = q / 2 - 1 - 1 by ring, rpow_sub_one hu.ne' (q/2-1)]
  have he : heat q 0 u = u ^ (q / 2 - 1) := by simp [heat]
  rw [he, div_le_div_iff₀ (by positivity) hu]
  linarith only [mul_pos (heat_pos (q := q) (v := 3) hu) hu,
    mul_pos (rpow_pos_of_pos hu (q/2-1)) hu]

theorem oddMajor_integrable (hq : q ∈ Ioo (0:ℝ) 1) : IntegrableOn (oddMajor q) (Ioi 0) := by
  have hm : Measurable (oddMajor q) := by unfold oddMajor heat; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun u : ℝ => u ^ (q/2-1)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff
        zero_lt_one]
      linarith [hq.1]
    refine (hi.const_mul 3).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    rw [norm_of_nonneg (oddMajor_nonneg q hu.1)]
    exact oddMajor_near _ hu.1
  · have hi := integrableOn_Ioi_rpow_of_lt (show q / 2 - 2 < -1 by linarith [hq.2]) zero_lt_one
    refine hi.mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have hu' := zero_lt_one.trans (mem_Ioi.mp hu)
    rw [norm_of_nonneg (oddMajor_nonneg q hu')]
    exact oddMajor_far _ hu'

def oddLow (q R : ℝ) := oddDiff q R (2*R) (1/2) 1 / (3 * R ^ 2)
def oddHigh (q : ℝ) := pref q * ∫ u in Ioi 0, oddMajor q u

theorem oddLow_pos (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) : 0 < oddLow q R :=
  div_pos (odd_pos hq hR.le (by linarith) (by norm_num) (by norm_num)) (by positivity)

theorem oddHigh_nonneg (hq : q ∈ Ioo (0:ℝ) 1) : 0 ≤ oddHigh q :=
  mul_nonneg (pref_pos hq).le (setIntegral_nonneg measurableSet_Ioi fun _ hu =>
    oddMajor_nonneg q hu)

theorem odd_lower (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hk : 0 ≤ k)
    (hkh : k ≤ h) (hh : h ≤ R) (ha : 0 ≤ a₀) (ha' : a₀ ≤ 1/2) (hr : 1 ≤ r₀) :
    oddLow q R * (h ^ 2 - k ^ 2) ≤ oddDiff q k h a₀ r₀ := by
  rw [oddLow, odd_integral hq, odd_integral hq]
  rw [show ∀ z : ℝ, pref q * z / (3 * R ^ 2) * (h ^ 2 - k ^ 2) =
      pref q * ((h ^ 2 - k ^ 2) / (3 * R ^ 2) * z) by intro z; ring]
  apply mul_le_mul_of_nonneg_left _ (pref_pos hq).le
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((odd_integrable hq R (2*R) (1/2) 1).const_mul _)
    (odd_integrable hq k h a₀ r₀) measurableSet_Ioi fun u hu => ?_
  unfold oddDensity
  rw [mul_left_comm]
  exact mul_le_mul (sub_le_sub (heat_anti _ ha ha' hu)
      (heat_anti _ zero_le_one hr hu)) (damp_compare hR hk hkh hh hu)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hk hkh _)) (by positivity))
      (sub_nonneg.mpr (damp_anti hR.le (by linarith) hu)))
    (sub_nonneg.mpr (heat_anti _ ha (by linarith) hu))

theorem odd_upper (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k)
    (hkh : k ≤ h) (ha : 0 ≤ a₀) (har : a₀ ≤ r₀) (hr : r₀ ≤ 3) :
    oddDiff q k h a₀ r₀ ≤ oddHigh q * (h ^ 2 - k ^ 2) := by
  rw [oddHigh, odd_integral hq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pref_pos hq).le
  rw [← integral_mul_const]
  refine setIntegral_mono_on (odd_integrable hq k h a₀ r₀)
    ((oddMajor_integrable hq).mul_const _) measurableSet_Ioi fun u hu => ?_
  have hu' : 0 < u := hu
  have hd := ((damp_diff_bounds k h u).2).trans
    (mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hk hkh _))
      (by positivity)) (damp_le_one _ hu'))
  have he := sub_le_sub (heat_anti q le_rfl ha hu') (heat_anti q (ha.trans har) hr hu')
  refine (mul_le_mul he hd (sub_nonneg.mpr (damp_anti hk hkh hu'))
    (sub_nonneg.mpr (heat_anti q le_rfl (by norm_num) hu'))).trans_eq ?_
  unfold oddMajor
  ring

variable [IsProbabilityMeasure ν]

def Klo (q R k B : ℝ) : ℝ := 3/4 * B + oddLow q R * k ^ 2
def Khi (q k B : ℝ) : ℝ := 5/4 * B + oddHigh q * k ^ 2

theorem Klo_pos (s : Scales q R ε) (hk : 0 < k) (hB : 0 ≤ B) :
    0 < Klo q R k B := by
  have := oddLow_pos s.exponent s.Rpos
  unfold Klo
  positivity

theorem K_gap (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) :
    gap q R * variance ν f + Klo q R k B * mass ν f ≤ K ν q k B f := by
  have h := form_low s p hf hk hB (le_refl (0:ℝ))
  have h₁ := odd_lower s.exponent s.Rpos le_rfl hk.1 hk.2
    (by norm_num : (0:ℝ) ≤ 1/2) le_rfl (le_refl 1)
  simp only [oddDiff, L_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at h₁
  rw [zero_mul, sub_zero] at h
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₁)
    (mass_nonneg _ _))) h

theorem K_coercive (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) :
    Klo q R k B * mass ν f ≤ K ν q k B f :=
  (le_add_of_nonneg_left (mul_nonneg s.gap_pos.le (variance_nonneg hf))).trans
    (K_gap s p hf hk hB)

theorem K_constant_upper (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    K ν q k B (fun _ => 1) ≤ Khi q k B := by
  have hf : MemLp (fun _ => (1:ℝ)) 2 ν := memLp_const _
  have hY := (Y_bounds s p hf).2
  rw [mass_one] at hY
  have h := integral_mono_ae (pair_integrable s p hf k 0)
    (integrable_const (oddHigh q * k ^ 2)) (by
      filter_upwards [p.pairs] with w hw
      obtain ⟨_,ha,hr,hr'⟩ := s.geom hw
      have ht := odd_upper s.exponent le_rfl hk (a_nonneg w) (by linarith : a w ≤ r w) hr'
      simpa [oddDiff, pair, gain, dif, cross] using ht)
  simp only [integral_const, probReal_univ, one_smul] at h
  unfold K form Khi
  linarith only [h, mul_le_mul_of_nonneg_left hY hB]

end GsqgSingular.Band
