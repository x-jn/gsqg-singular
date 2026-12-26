/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandNorm

@[expose] public section

/-!
# Convergent heat expansion of the strip forms

At frequency k, write the nearby frequency as sqrt(1-h) k. The
coefficient densities of the difference are nonnegative, and at h=1
their sum is the integrable loss density. This directly gives a
majorant independent of the order of the expansion.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k h u η : ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}

def heatCoeff (q k : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if n = 0 then 0 else
    heat q 0 u * damp k u * (k ^ 2 / (4 * u)) ^ n / (n.factorial : ℝ)

theorem heatCoeff_nonneg (q k : ℝ) (n : ℕ) (hu : 0 < u) : 0 ≤ heatCoeff q k n u := by
  unfold heatCoeff
  split
  · exact le_rfl
  · have ht := heat_pos (q := q) (v := 0) hu
    unfold damp
    positivity

theorem heatCoeff_hasSum (q k u : ℝ) (hh : h ≤ 1) :
    HasSum (fun n : ℕ => h ^ n * heatCoeff q k n u)
      (heat q 0 u * (damp (√(1-h) * k) u - damp k u)) := by
  let x := k ^ 2 / (4*u)
  have hs : HasSum (fun n : ℕ => (h*x) ^ n / (n.factorial : ℝ)) (exp (h*x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he : damp (√(1-h) * k) u = damp k u * exp (h*x) := by
    unfold damp x
    rw [mul_pow, sq_sqrt (sub_nonneg.mpr hh), ← exp_add]
    congr 1
    ring
  rw [he, ← mul_sub_one, ← mul_assoc]
  refine ((hs.sub (hasSum_ite_eq (0:ℕ) (1:ℝ))).mul_left
    (heat q 0 u * damp k u)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, heatCoeff]
  · simp only [heatCoeff, ite_eq_right hn, sub_zero, mul_pow, x]
    ring

theorem heatCoeff_total (q k u : ℝ) :
    HasSum (fun n : ℕ => heatCoeff q k n u) (lossDensity q k 0 u) := by
  simpa only [one_pow,one_mul,sub_self,sqrt_zero,zero_mul,damp_zero,lossDensity] using
    heatCoeff_hasSum q k u (le_refl 1)

theorem heatCoeff_le (q k : ℝ) (n : ℕ) (hu : 0 < u) :
    heatCoeff q k n u ≤ lossDensity q k 0 u := by
  have hs := heatCoeff_total q k u
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum n (fun j _ => heatCoeff_nonneg q k j hu)

theorem heatCoeff_measurable (q k : ℝ) (n : ℕ) : Measurable (heatCoeff q k n) := by
  unfold heatCoeff
  by_cases hn : n = 0
  · simp [hn]
  · simp only [ite_eq_right hn]
    unfold heat damp
    fun_prop

variable [IsProbabilityMeasure ν]

theorem gaussForm_aestronglyMeasurable (hf : MemLp f 2 ν) (η : ℝ) :
    AEStronglyMeasurable (fun u => gaussForm ν u η f) (volume.restrict (Ioi 0)) := by
  have hm : Measurable (fun z : ℝ × (ℝ × ℝ) => reflectedGauss z.1 η z.2) := by
    unfold reflectedGauss a r
    fun_prop
  have h : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) =>
      reflectedGauss z.1 η z.2 * cross f z.2) ((volume.restrict (Ioi 0)).prod (ν.prod ν)) :=
    hm.aestronglyMeasurable.mul (cross_integrable hf).1.comp_snd
  exact h.integral_prod_right'

def formCoeff (ν : Measure ℝ) (q k η : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  pref q * ∫ u in Ioi 0, heatCoeff q k n u * gaussForm ν u η f

theorem formCoeff_envelope (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (k : ℝ) (n : ℕ) (hu : 0 < u) :
    ‖heatCoeff q k n u * gaussForm ν u η f‖ ≤
      lossDensity q k 0 u * (2 * mass ν f) := by
  rw [norm_of_nonneg (mul_nonneg (heatCoeff_nonneg q k n hu)
    (gaussForm_nonneg s p hf hu hη))]
  exact mul_le_mul (heatCoeff_le q k n hu) (gaussForm_le hf hu hη)
    (gaussForm_nonneg s p hf hu hη) (lossDensity_nonneg q k 0 hu)

theorem formCoeff_integrable (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (k : ℝ) (n : ℕ) :
    IntegrableOn (fun u => heatCoeff q k n u * gaussForm ν u η f) (Ioi 0) := by
  refine ((lossDensity_integrable s.exponent k 0).mul_const (2 * mass ν f)).mono'
    ((heatCoeff_measurable q k n).aestronglyMeasurable.mul
      (gaussForm_aestronglyMeasurable hf η)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact formCoeff_envelope s p hf hη k n hu

theorem formCoeff_bound (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (k : ℝ) (n : ℕ) :
    |formCoeff ν q k η n f| ≤ 2 * L q k 0 * mass ν f := by
  rw [formCoeff,abs_mul,abs_of_pos (pref_pos s.exponent),← Real.norm_eq_abs]
  have hi := norm_integral_le_of_norm_le
    ((lossDensity_integrable s.exponent k 0).mul_const (2 * mass ν f))
    (f := fun u => heatCoeff q k n u * gaussForm ν u η f)
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => formCoeff_envelope s p hf hη k n hu)
  rw [integral_mul_const] at hi
  refine (mul_le_mul_of_nonneg_left hi (pref_pos s.exponent).le).trans_eq ?_
  unfold L
  ring

theorem formCoeff_hasSum (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hη : η ∈ Icc (0:ℝ) 2) (k B : ℝ) (hh : |h| ≤ 1) :
    HasSum (fun n : ℕ => h ^ n * formCoeff ν q k η n f)
      (form ν q k B η f - form ν q (√(1-h) * k) B η f) := by
  let term (n : ℕ) (u : ℝ) := h ^ n * (heatCoeff q k n u * gaussForm ν u η f)
  let bound (n : ℕ) (u : ℝ) := heatCoeff q k n u * (2 * mass ν f)
  have hb (u : ℝ) : HasSum (fun n => bound n u) (lossDensity q k 0 u * (2 * mass ν f)) :=
    (heatCoeff_total q k u).mul_right _
  have hbi : IntegrableOn (fun u => ∑' n, bound n u) (Ioi 0) := by
    refine ((lossDensity_integrable s.exponent k 0).mul_const (2 * mass ν f)).congr ?_
    exact Eventually.of_forall fun u => (hb u).tsum_eq.symm
  have hi (n : ℕ) : IntegrableOn (term n) (Ioi 0) :=
    (formCoeff_integrable s p hf hη k n).const_mul _
  have hle (n : ℕ) : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ‖term n u‖ ≤ bound n u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hn := heatCoeff_nonneg q k n hu
    have hg := gaussForm_nonneg s p hf hu hη
    unfold term bound
    rw [norm_mul,Real.norm_eq_abs,abs_pow,norm_of_nonneg (mul_nonneg hn hg)]
    exact (mul_le_of_le_one_left (mul_nonneg hn hg)
      (pow_le_one₀ (abs_nonneg _) hh)).trans (mul_le_mul_of_nonneg_left
        (gaussForm_le hf hu hη) hn)
  have ht (u : ℝ) : HasSum (fun n => term n u) (heat q 0 u *
      (damp (√(1-h) * k) u - damp k u) * gaussForm ν u η f) := by
    apply ((heatCoeff_hasSum q k u (le_trans (le_abs_self h) hh)).mul_right
      (gaussForm ν u η f)).congr_fun
    intro n
    exact (mul_assoc _ _ _).symm
  rw [form_step_integral s p hf hη]
  refine ((hasSum_integral_of_dominated_convergence bound (fun n => (hi n).1) hle
    (Eventually.of_forall fun u => (hb u).summable) hbi
    (Eventually.of_forall ht)).mul_left (pref q)).congr_fun ?_
  intro n
  unfold term formCoeff
  rw [integral_const_mul]
  ring

end GsqgSingular.Band
