/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandOdd
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public section

/-!
# Uniform loss estimates as the exponent tends to two

Remove the vanishing factor d before passing to the endpoint q = 1.
The recurrence for Γ gives the exact limiting normalization. For the
upper bounds a single integrable majorant suffices. For the lower
bounds it suffices to retain the part of the heat integral above one.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Band

variable {q₀ q R u : ℝ}

/-- A positive continuous extension of d(q)/(1-q) at one. -/
def dRatio (q : ℝ) := 2 ^ q * Gamma (q/2) / (4 * √π * Gamma ((1-q)/2+1))

theorem dRatio_pos (hq : q ∈ Ioc (0:ℝ) 1) : 0 < dRatio q := by
  have := hq.1
  have : 0 < (1-q)/2+1 := by linarith [hq.2]
  unfold dRatio
  positivity

theorem dRatio_one : dRatio 1 = 1/2 := by
  rw [dRatio,rpow_one,Gamma_one_half_eq,sub_self,zero_div,zero_add,Gamma_one]
  field_simp
  ring

theorem dRatio_eq (hq : q ∈ Ioo (0:ℝ) 1) : d q = dRatio q * (1-q) := by
  have hp := half_pos (sub_pos.mpr hq.2)
  have hg := Gamma_pos_of_pos hp
  have hq' := sub_pos.mpr hq.2
  rw [d,pref,dRatio,Gamma_add_one hp.ne']
  field_simp
  ring

theorem gammaHalf_continuousOn : ContinuousOn (fun q : ℝ => Gamma (q/2)) (Ioi 0) :=
  differentiableOn_Gamma_Ioi.continuousOn.comp (continuousOn_id.div_const 2)
    (fun _ hq => half_pos hq)

theorem dRatio_continuousOn : ContinuousOn dRatio (Ioc 0 1) := by
  have h₁ : ContinuousOn (fun q : ℝ => (1-q)/2+1) (Ioc 0 1) := by fun_prop
  have h₂ : MapsTo (fun q : ℝ => (1-q)/2+1) (Ioc 0 1) (Ioi 0) :=
    fun q hq => show 0 < (1-q)/2+1 by linarith [hq.2]
  have h₃ := differentiableOn_Gamma_Ioi.continuousOn.comp h₁ h₂
  have h₄ : ContinuousOn (fun q : ℝ => (2:ℝ) ^ q) (Ioc 0 1) := by fun_prop
  exact (h₄.mul (gammaHalf_continuousOn.mono Ioc_subset_Ioi_self)).div
    (continuousOn_const.mul h₃) (fun _ hq => (mul_pos (by positivity)
      (Gamma_pos_of_pos (h₂ hq))).ne')

theorem d_ratio_limit : Tendsto (fun q => d q / (1-q)) (𝓝[<] 1) (𝓝 (1/2)) := by
  have hc := dRatio_continuousOn 1 (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  rw [← dRatio_one]
  refine (hc.tendsto.mono_left (nhdsWithin_le_of_mem
    (Ioc_mem_nhdsLT zero_lt_one))).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  rw [dRatio_eq hq,mul_div_cancel_right₀ _ (sub_pos.mpr hq.2).ne']

theorem d_uniform (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ q ∈ Ico q₀ 1,
      c * (1-q) ≤ d q ∧ d q ≤ C * (1-q) := by
  have hs : Icc q₀ 1 ⊆ Ioc 0 1 := fun _ h => ⟨hq₀.1.trans_le h.1,h.2⟩
  have hc := dRatio_continuousOn.mono hs
  have hn := nonempty_Icc.mpr hq₀.2.le
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn hn hc
  obtain ⟨w,hw,hmax⟩ := isCompact_Icc.exists_isMaxOn hn hc
  refine ⟨_,_,dRatio_pos (hs hv),dRatio_pos (hs hw),?_⟩
  intro q hq
  have hq' := Ico_subset_Icc_self hq
  have hp := (sub_pos.mpr hq.2).le
  rw [dRatio_eq ⟨hq₀.1.trans_le hq.1,hq.2⟩]
  exact ⟨mul_le_mul_of_nonneg_right (hmin hq') hp,mul_le_mul_of_nonneg_right (hmax hq') hp⟩

theorem gammaHalf_uniform (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ q ∈ Ico q₀ 1,
      c ≤ Gamma (q/2) ∧ Gamma (q/2) ≤ C := by
  have hs : Icc q₀ 1 ⊆ Ioi 0 := fun _ h => hq₀.1.trans_le h.1
  have hc := gammaHalf_continuousOn.mono hs
  have hn := nonempty_Icc.mpr hq₀.2.le
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn hn hc
  obtain ⟨w,hw,hmax⟩ := isCompact_Icc.exists_isMaxOn hn hc
  refine ⟨_,_,Gamma_pos_of_pos (half_pos (hs hv)),Gamma_pos_of_pos (half_pos (hs hw)),?_⟩
  exact fun _ h => ⟨hmin (Ico_subset_Icc_self h),hmax (Ico_subset_Icc_self h)⟩

theorem uniform_heat_floor (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) (F : ℝ → ℝ → ℝ)
    (hi : ∀ q ∈ Ioo (0:ℝ) 1, IntegrableOn (F q) (Ioi 0))
    (hp : ∀ q u, 0 < u → 0 < F q u)
    (hm : ∀ q ≥ q₀, ∀ u > 1, F q₀ u ≤ F q u) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Ico q₀ 1, c * d q ≤ pref q * ∫ u in Ioi 0, F q u := by
  obtain ⟨_,C,_,hC,hΓ⟩ := gammaHalf_uniform hq₀
  let A := ∫ u in Ioi 1, F q₀ u
  have hs : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hu := (hi _ hq₀).mono_set hs
  have hA : 0 < A := by
    have hf (u : ℝ) (h : u ∈ Ioi 1) := hp q₀ u (hs h)
    unfold A
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u h => (hf u h).le) hu,
      inter_eq_right.mpr (show Ioi (1:ℝ) ⊆ Function.support (F q₀) from
        fun u h => (hf u h).ne'),volume_Ioi]
    exact ENNReal.zero_lt_top
  refine ⟨A/C,div_pos hA hC,?_⟩
  intro q hq
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hq₀.1.trans_le hq.1,hq.2⟩
  have hv := hi _ hq'
  have hl : A ≤ ∫ u in Ioi 0, F q u :=
    (setIntegral_mono_on hu (hv.mono_set hs) measurableSet_Ioi
      (hm q hq.1)).trans (setIntegral_mono_set hv
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u h => (hp q u h).le)
        hs.eventuallySubset)
  rw [d,mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hl) (pref_pos hq').le
  exact (mul_le_mul_of_nonneg_left (hΓ _ hq).2 (div_pos hA hC).le).trans_eq
    (div_mul_cancel₀ _ hC.ne')

theorem uniform_L_floor (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Ico q₀ 1, c * d q ≤ L q 1 v := by
  refine uniform_heat_floor hq₀ (fun q => lossDensity q 1 v)
    (fun _ hq => lossDensity_integrable hq _ _) ?_ ?_
  · intro q u hu
    exact mul_pos (heat_pos hu) (sub_pos.mpr
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))))
  intro q hq u hu
  unfold lossDensity heat
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hu.le (by linarith))
      (exp_pos _).le) (sub_nonneg.mpr (damp_le_one _ (zero_lt_one.trans hu)))

theorem uniform_slope_floor (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Ico q₀ 1, c * d q ≤ slope q R := by
  have hp (u : ℝ) (hu : 0 < u) : 0 < damp 1 u - damp (√2) u :=
    sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right
      (pow_lt_pow_left₀ one_lt_sqrt_two zero_le_one (by decide : 2 ≠ 0)) (by positivity))))
  obtain ⟨c,hc,h⟩ := uniform_heat_floor hq₀
    (fun q u => heat q (3*R) u * (damp 1 u - damp (√2) u))
    (fun _ hq => L_diff_integrable hq _ _ _) (fun _ _ hu => mul_pos (heat_pos hu) (hp _ hu))
    (fun q hq u hu => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hu.le (by linarith))
        (exp_pos _).le) (hp _ (zero_lt_one.trans hu)).le)
  refine ⟨c,hc,fun q hq => ?_⟩
  rw [slope,L_diff ⟨hq₀.1.trans_le hq.1,hq.2⟩]
  exact h q hq

theorem uniform_odd_floor (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Ico q₀ 1, c * d q ≤ oddLow q R := by
  have hp (u : ℝ) (hu : 0 < u) : 0 < damp R u - damp (2*R) u :=
    sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right
      (pow_lt_pow_left₀ (by linarith : R < 2*R) hR.le (by decide : 2 ≠ 0)) (by positivity))))
  have hv (u : ℝ) (hu : 0 < u) :
      0 < exp (-((1/2:ℝ)^2*u)) - exp (-((1:ℝ)^2*u)) :=
    sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  obtain ⟨c,hc,h⟩ := uniform_heat_floor hq₀ (fun q => oddDensity q R (2*R) (1/2) 1)
    (fun _ hq => odd_integrable hq _ _ _ _) (by
      intro q u hu
      simp only [oddDensity,heat,← mul_sub]
      exact mul_pos (mul_pos (rpow_pos_of_pos hu _) (hv _ hu)) (hp _ hu)) (by
      intro q hq u hu
      have hu' := zero_lt_one.trans hu
      simp only [oddDensity,heat,← mul_sub]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hu.le (by linarith))
          (hv _ hu').le) (hp _ hu').le)
  refine ⟨c/(3 * R ^ 2),by positivity,fun q hq => ?_⟩
  rw [oddLow,odd_integral ⟨hq₀.1.trans_le hq.1,hq.2⟩,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h _ hq) (by positivity)

theorem oddHigh_le_L (hq : q ∈ Ioo (0:ℝ) 1) : oddHigh q ≤ 4 * L q 1 0 := by
  rw [oddHigh,L,mul_left_comm,← integral_const_mul (4:ℝ)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (oddMajor_integrable hq)
    ((lossDensity_integrable hq 1 0).const_mul 4) measurableSet_Ioi ?_) (pref_pos hq).le
  intro u hu
  have hu' : 0 < u := hu
  have hd : 1 ≤ (1+4*u) * (1-damp 1 u) := by
    have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (1/(4*u)))
      (exp_pos (-(1/(4*u)))).le
    rw [← exp_add,add_neg_cancel,exp_zero] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*u)
    rw [← mul_assoc,mul_add,mul_div_cancel₀ _ (by positivity : 4*u ≠ 0)] at h₂
    unfold damp
    rw [one_pow]
    linarith
  have h₃ : 1 - exp (-((3:ℝ)^2*u)) ≤ 4 * (1 - damp 1 u) * (4*u) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + 4*u)
    linarith only [add_one_le_exp (-((3:ℝ)^2*u)),
      mul_nonneg hu'.le (exp_pos (-((3:ℝ)^2*u))).le,
      mul_le_mul_of_nonneg_right hd hu'.le,hu']
  unfold oddMajor lossDensity heat
  rw [div_le_iff₀ (by positivity),zero_pow (by decide : 2 ≠ 0),zero_mul,neg_zero,exp_zero]
  linarith only [mul_le_mul_of_nonneg_left h₃ (rpow_nonneg hu'.le (q/2-1))]

theorem uniform_L_ceiling (hq₀ : q₀ ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Ico q₀ 1, L q 1 0 ≤ C * d q := by
  obtain ⟨c,_,hc,_,hΓ⟩ := gammaHalf_uniform hq₀
  let f (u : ℝ) := u ^ (q₀/2-1)
  let g (u : ℝ) := u ^ ((1:ℝ)/2-2)
  have hf : IntegrableOn f (Ioc 0 1) := by
    unfold f
    rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff
      zero_lt_one]
    linarith [hq₀.1]
  have hg : IntegrableOn g (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  let M := max 1 ((∫ u in Ioc 0 1, f u) + ∫ u in Ioi 1, g u)
  have hm : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨M/c,div_pos hm hc,?_⟩
  intro q hq
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hq₀.1.trans_le hq.1,hq.2⟩
  have hi := lossDensity_integrable hq' 1 0
  have hu := hi.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hv := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have h₁ := setIntegral_mono_on hu hf measurableSet_Ioc (by
    intro u h
    exact (lossDensity_le q 1 0 h.1).trans
      (rpow_le_rpow_of_exponent_ge h.1 h.2 (by linarith [hq.1])))
  have h₂ := setIntegral_mono_on hv hg measurableSet_Ioi (by
    intro u h
    have h' := zero_lt_one.trans (mem_Ioi.mp h)
    refine (lossDensity_decay q 1 0 h').trans ?_
    exact (mul_le_of_le_one_right (rpow_nonneg h'.le _) (by norm_num)).trans
      (rpow_le_rpow_of_exponent_le (mem_Ioi.mp h).le (by linarith [hq.2])))
  have he : (∫ u in Ioi 0, lossDensity q 1 0 u) ≤ M := by
    have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
      disjoint_left.mpr fun _ ha hb => ha.2.not_gt hb
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union hd measurableSet_Ioi hu hv]
    exact (add_le_add h₁ h₂).trans (le_max_right _ _)
  rw [L,d,mul_left_comm (M/c)]
  refine mul_le_mul_of_nonneg_left (he.trans ?_) (pref_pos hq').le
  exact (div_mul_cancel₀ M hc.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (hΓ _ hq).1 (div_pos hm hc).le)

end GsqgSingular.Band
