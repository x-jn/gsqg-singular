/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Band
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# Frozen real quadratic forms

The probability measure on the positive strip has a bounded density.
All the integrals below converge on real L², including at zero
horizontal frequency. Neither minimizers nor spectral data enter.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ENNReal
namespace GsqgSingular.Band

def I (ε : ℝ) : Set ℝ := Icc (1 - ε) (1 + ε)

/-- A bounded density supported on the positive strip. We impose
probability separately to use the standard measure instances. -/
structure Profile (ε : ℝ) (ν : Measure ℝ) : Prop where
  strip : ∀ᵐ y ∂ν, y ∈ I ε
  dominated : ∃ c : ℝ, ν ≤ ENNReal.ofReal c • volume

variable {q R ε k h B b η : ℝ} {ν : Measure ℝ} {f g : ℝ → ℝ}

theorem Profile.pairs [IsProbabilityMeasure ν] (p : Profile ε ν) :
    ∀ᵐ w ∂ν.prod ν, w.1 ∈ I ε ∧ w.2 ∈ I ε := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun w : ℝ × ℝ => w.1 ∈ I ε ∧ w.2 ∈ I ε)
    (measurableSet_Icc.prod measurableSet_Icc)).mpr
  filter_upwards [p.strip] with y hy
  filter_upwards [p.strip] with z hz
  exact ⟨hy, hz⟩

theorem Scales.point (s : Scales q R ε) {y : ℝ} (hy : y ∈ I ε) :
    3 / 4 ≤ y ∧ y ≤ 5 / 4 := by
  rcases hy with ⟨hy, hy'⟩
  constructor <;> linarith [s.thin]

def a (w : ℝ × ℝ) : ℝ := |w.1 - w.2|
def r (w : ℝ × ℝ) : ℝ := w.1 + w.2

theorem a_nonneg (w : ℝ × ℝ) : 0 ≤ a w := abs_nonneg _

theorem Scales.geom (s : Scales q R ε) {w : ℝ × ℝ} (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    a w ≤ 2 * ε ∧ a w ≤ 1 / 2 ∧ 1 ≤ r w ∧ r w ≤ 3 := by
  have ha : a w ≤ 2 * ε := by
    unfold a
    rw [abs_le]
    constructor <;> linarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
  unfold r
  exact ⟨ha, by linarith [s.thin], by linarith [(s.point hw.1).1, (s.point hw.2).1],
    by linarith [(s.point hw.1).2, (s.point hw.2).2]⟩

theorem base_nonneg (hq : q ∈ Ioo (0 : ℝ) 1) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ base q v := by
  obtain rfl | hv := hv.eq_or_lt
  · simp [base]
  rw [base_eq hv]
  exact div_nonneg (d_pos hq).le (rpow_nonneg hv.le _)

theorem base_measurable (q : ℝ) : Measurable (base q) := by
  unfold base
  exact Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const (by fun_prop)

private def majorant (q : ℝ) : ℝ → ℝ :=
  (Icc (-1:ℝ) 1).indicator fun y => base q |y|

private theorem majorant_nonneg (hq : q ∈ Ioo (0 : ℝ) 1) (y : ℝ) : 0 ≤ majorant q y :=
  indicator_nonneg (fun z _ => base_nonneg hq (abs_nonneg z)) _

private theorem majorant_integrable (hq : q ∈ Ioo (0 : ℝ) 1) : Integrable (majorant q) := by
  have hi : LocallyIntegrable (fun y : ℝ => base q |y|) := by
    refine locallyIntegrable_of_norm_le_rpow (α := q) (C := d q)
      (by simp) (by simpa using hq.2) ?_
      (((base_measurable q).comp (show Measurable (fun y : ℝ => |y|) by fun_prop)).aestronglyMeasurable)
    refine Eventually.of_forall fun y => ?_
    rw [norm_of_nonneg (base_nonneg hq (abs_nonneg y)), Real.norm_eq_abs,
      rpow_neg (abs_nonneg y), ← div_eq_mul_inv]
    by_cases h : |y| = 0
    · simp [base, h, zero_rpow hq.1.ne']
    · exact le_of_eq (ite_eq_right h)
  exact (hi.integrableOn_isCompact isCompact_Icc).integrable_indicator measurableSet_Icc

/-- The same Schur bound works at every point of the strip. -/
theorem row_bound (s : Scales q R ε) (p : Profile ε ν) :
    ∃ M : ℝ, ∀ y ∈ I ε, Integrable (fun z => base q |y-z|) ν ∧
      (∫ z, base q |y-z| ∂ν) ≤ M := by
  obtain ⟨c, hc⟩ := p.dominated
  refine ⟨(ENNReal.ofReal c).toReal * ∫ z, majorant q z, ?_⟩
  intro y hy
  have hi := ((majorant_integrable s.exponent).comp_sub_left y).smul_measure
    (ENNReal.ofReal_ne_top (r := c))
  have he : (fun z => base q |y-z|) =ᵐ[ν] (fun z => majorant q (y-z)) := by
    filter_upwards [p.strip] with z hz
    have ha : |y-z| ≤ 1 / 2 := (s.geom (w := (y,z)) ⟨hy, hz⟩).2.1
    have hz' : y-z ∈ Icc (-1:ℝ) 1 := abs_le.mp (by linarith : |y-z| ≤ 1)
    exact (indicator_of_mem hz' (fun x => base q |x|)).symm
  refine ⟨(hi.mono_measure hc).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  refine (integral_mono_measure hc (Eventually.of_forall fun z =>
    majorant_nonneg s.exponent (y-z)) hi).trans_eq ?_
  rw [integral_smul_measure, smul_eq_mul, integral_sub_left_eq_self]

variable [IsProbabilityMeasure ν]

theorem weighted_fst (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν) :
    Integrable (fun w => base q (a w) * f w.1 ^ 2) (ν.prod ν) := by
  obtain ⟨M, hM⟩ := row_bound s p
  have hm : AEStronglyMeasurable (fun w => base q (a w) * f w.1 ^ 2) (ν.prod ν) :=
    ((base_measurable q).comp (show Measurable a by unfold a; fun_prop)).aestronglyMeasurable.mul
      (hf.integrable_sq.comp_fst ν).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [p.strip] with y hy
    exact (hM y hy).1.mul_const (f y ^ 2)
  · refine (hf.integrable_sq.const_mul M).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [p.strip] with y hy
    change ‖∫ z, ‖base q |y-z| * f y ^ 2‖ ∂ν‖ ≤ M * f y ^ 2
    rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [norm_of_nonneg (mul_nonneg (base_nonneg s.exponent (abs_nonneg _))
      (sq_nonneg (f y)))]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hM y hy).2 (sq_nonneg _)

def mass (ν : Measure ℝ) (f : ℝ → ℝ) : ℝ := ∫ y, f y ^ 2 ∂ν
def mean (ν : Measure ℝ) (f : ℝ → ℝ) : ℝ := ∫ y, f y ∂ν
def variance (ν : Measure ℝ) (f : ℝ → ℝ) : ℝ := mass ν f - mean ν f ^ 2
def Y (ν : Measure ℝ) (f : ℝ → ℝ) : ℝ := ∫ y, y * f y ^ 2 ∂ν

def av (f : ℝ → ℝ) (w : ℝ × ℝ) : ℝ := (f w.1 ^ 2 + f w.2 ^ 2) / 2
def dif (f : ℝ → ℝ) (w : ℝ × ℝ) : ℝ := (f w.1 - f w.2) ^ 2 / 2
def cross (f : ℝ → ℝ) (w : ℝ × ℝ) : ℝ := f w.1 * f w.2

theorem av_nonneg (f : ℝ → ℝ) (w : ℝ × ℝ) : 0 ≤ av f w := by unfold av; positivity
theorem dif_nonneg (f : ℝ → ℝ) (w : ℝ × ℝ) : 0 ≤ dif f w := by unfold dif; positivity
theorem dif_eq (f : ℝ → ℝ) (w : ℝ × ℝ) : dif f w = av f w - cross f w := by
  unfold dif av cross
  ring

theorem av_integrable (hf : MemLp f 2 ν) : Integrable (av f) (ν.prod ν) :=
  ((hf.integrable_sq.comp_fst ν).add (hf.integrable_sq.comp_snd ν)).div_const 2

theorem cross_integrable (hf : MemLp f 2 ν) : Integrable (cross f) (ν.prod ν) :=
  (hf.integrable (by norm_num)).mul_prod (hf.integrable (by norm_num))

theorem dif_integrable (hf : MemLp f 2 ν) : Integrable (dif f) (ν.prod ν) := by
  rw [show dif f = av f - cross f from funext (dif_eq f)]
  exact (av_integrable hf).sub (cross_integrable hf)

theorem integral_av (hf : MemLp f 2 ν) : ∫ w, av f w ∂ν.prod ν = mass ν f := by
  unfold av mass
  rw [integral_div, integral_add (hf.integrable_sq.comp_fst ν) (hf.integrable_sq.comp_snd ν),
    integral_fun_fst (fun y => f y ^ 2), integral_fun_snd (fun y => f y ^ 2)]
  simp only [probReal_univ, one_smul]
  ring

private theorem integral_cross (ν : Measure ℝ) [IsProbabilityMeasure ν] (f : ℝ → ℝ) :
    ∫ w, cross f w ∂ν.prod ν = mean ν f ^ 2 := by
  rw [mean, sq]
  exact integral_prod_mul f f

theorem integral_dif (hf : MemLp f 2 ν) : ∫ w, dif f w ∂ν.prod ν = variance ν f := by
  simp_rw [dif_eq]
  rw [integral_sub (av_integrable hf) (cross_integrable hf), integral_av hf,
    integral_cross, variance]

theorem variance_nonneg (hf : MemLp f 2 ν) : 0 ≤ variance ν f := by
  rw [← integral_dif hf]
  exact integral_nonneg (dif_nonneg f)

theorem weighted_dif (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν) :
    Integrable (fun w => base q (a w) * dif f w) (ν.prod ν) := by
  have h1 := weighted_fst s p hf
  have h2 : Integrable (fun w => base q (a w) * f w.2 ^ 2) (ν.prod ν) := by
    simpa only [Function.comp_def, Prod.fst_swap, a, Prod.snd_swap, abs_sub_comm] using h1.swap
  have hm : Measurable fun w => base q (a w) :=
    (base_measurable q).comp (by unfold a; fun_prop)
  refine (h1.add h2).mono' (hm.aestronglyMeasurable.mul (dif_integrable hf).1)
    (Eventually.of_forall fun w => ?_)
  have hb := base_nonneg s.exponent (a_nonneg w)
  rw [norm_of_nonneg (mul_nonneg hb (dif_nonneg _ _)), Pi.add_apply, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hb
  unfold dif
  nlinarith [sq_nonneg (f w.1 + f w.2)]

omit [IsProbabilityMeasure ν] in
theorem Y_integrable (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν) :
    Integrable (fun y => y * f y ^ 2) ν := by
  refine hf.integrable_sq.bdd_mul (c := 5/4) measurable_id.aestronglyMeasurable ?_
  filter_upwards [p.strip] with y hy
  simp only [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(s.point hy).1], (s.point hy).2⟩

omit [IsProbabilityMeasure ν] in
theorem Y_bounds (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν) :
    (3/4) * mass ν f ≤ Y ν f ∧ Y ν f ≤ (5/4) * mass ν f := by
  unfold Y mass
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono_ae (hf.integrable_sq.const_mul _) (Y_integrable s p hf) ?_
    filter_upwards [p.strip] with y hy
    exact mul_le_mul_of_nonneg_right (s.point hy).1 (sq_nonneg _)
  · refine integral_mono_ae (Y_integrable s p hf) (hf.integrable_sq.const_mul _) ?_
    filter_upwards [p.strip] with y hy
    exact mul_le_mul_of_nonneg_right (s.point hy).2 (sq_nonneg _)

/-- The uniform probability profile shows the class is nonempty. -/
theorem profile_exists (hε : 0 < ε) : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Profile ε μ := by
  have h : volume (I ε) = ENNReal.ofReal (2 * ε) := by
    rw [I, volume_Icc]
    ring_nf
  have h₀ : volume (I ε) ≠ 0 := by rw [h]; positivity
  have hfin : volume (I ε) ≠ ∞ := by rw [h]; exact ENNReal.ofReal_ne_top
  refine ⟨(volume (I ε))⁻¹ • volume.restrict (I ε), ⟨?_⟩, ?_, ?_⟩
  · rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h₀ hfin]
  · exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  · refine ⟨((volume (I ε))⁻¹).toReal, ?_⟩
    rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h₀)]
    intro t
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self t) _

/-- The off-diagonal interaction after extracting the singular difference.
η = 0 gives K, η = 2 gives D. -/
def gain (q k η : ℝ) (w : ℝ × ℝ) : ℝ :=
  L q k (a w) - L q k (r w) - η * (base q (r w) - L q k (r w))

def pair (q k η : ℝ) (f : ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  base q (a w) * dif f w - base q (r w) * dif f w + gain q k η w * cross f w

def form (ν : Measure ℝ) (q k B η : ℝ) (f : ℝ → ℝ) : ℝ :=
  B * Y ν f + ∫ w, pair q k η f w ∂ν.prod ν

def K (ν : Measure ℝ) (q k B : ℝ) (f : ℝ → ℝ) := form ν q k B 0 f
def D (ν : Measure ℝ) (q k B : ℝ) (f : ℝ → ℝ) := form ν q k B 2 f

theorem gain_measurable (hq : q ∈ Ioo (0 : ℝ) 1) (k η : ℝ) : Measurable (gain q k η) := by
  have h := (L_continuous hq k).measurable
  have hb := base_measurable q
  unfold gain a r
  fun_prop

theorem gain_bound (s : Scales q R ε) (k η : ℝ) {w : ℝ × ℝ}
    (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    ‖gain q k η w‖ ≤ L q k 0 + |η| * d q := by
  obtain ⟨_, ha, hr, _⟩ := s.geom hw
  have hq := s.exponent
  have h₁ := L_anti hq k (a_nonneg w) (show a w ≤ r w by linarith)
  have h₂ := L_le_base hq k (zero_lt_one.trans_le hr)
  have h₃ := base_upper hq hr
  have h₄ := L_anti hq k le_rfl (a_nonneg w)
  rw [gain, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂)]
  have h₅ := L_nonneg hq k (r w)
  exact add_le_add ((sub_le_self _ h₅).trans h₄)
    (mul_le_mul_of_nonneg_left ((sub_le_self _ h₅).trans h₃) (abs_nonneg _))

theorem pair_integrable (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (k η : ℝ) : Integrable (pair q k η f) (ν.prod ν) := by
  have hb : Integrable (fun w => base q (r w) * dif f w) (ν.prod ν) := by
    refine (dif_integrable hf).bdd_mul (c := d q)
      (((base_measurable q).comp (show Measurable r by unfold r; fun_prop)).aestronglyMeasurable)
      ?_
    filter_upwards [p.pairs] with w hw
    have hr := (s.geom hw).2.2.1
    rw [norm_of_nonneg (base_nonneg s.exponent (zero_le_one.trans hr))]
    exact base_upper s.exponent hr
  have hg := (cross_integrable hf).bdd_mul
    (gain_measurable s.exponent k η).aestronglyMeasurable
    (p.pairs.mono fun _ => gain_bound s k η)
  exact ((weighted_dif s p hf).sub hb).add hg

/-- Compensated graph form. Even on the diagonal the first term is
well-defined, since the difference of the two values vanishes. -/
theorem pair_eq (s : Scales q R ε) (k η : ℝ) (f : ℝ → ℝ) {w : ℝ × ℝ}
    (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    pair q k η f w = (G q k (a w) - G q k (r w)) * dif f w +
      (L q k (a w) - L q k (r w)) * av f w - η * G q k (r w) * cross f w := by
  have hr := zero_lt_one.trans_le (s.geom hw).2.2.1
  have he : G q k (a w) * dif f w = (base q (a w) - L q k (a w)) * dif f w := by
    by_cases h : a w = 0
    · have h' : w.1 = w.2 := sub_eq_zero.mp (abs_eq_zero.mp h)
      simp [dif, h']
    rw [G, ite_eq_right h]
  rw [sub_mul, he, pair, gain, G, ite_eq_right hr.ne', dif_eq]
  ring

private theorem point_bound (s : Scales q R ε) (k : ℝ) (hη : 0 ≤ η)
    (f : ℝ → ℝ) {w : ℝ × ℝ} (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) {N H : ℝ}
    (hN : 0 < a w → N ≤ G q k (a w) - G q k (r w))
    (hH : H ≤ L q k (a w) - L q k (r w)) :
    N * dif f w + (H - η * d q) * av f w ≤ pair q k η f w := by
  have hr := (s.geom hw).2.2.1
  have hr' := zero_lt_one.trans_le hr
  have hd : N * dif f w ≤ (G q k (a w) - G q k (r w)) * dif f w := by
    obtain he | ha := (a_nonneg w).eq_or_lt
    · have h' : w.1 = w.2 := sub_eq_zero.mp (abs_eq_zero.mp he.symm)
      simp [dif, h']
    exact mul_le_mul_of_nonneg_right (hN ha) (dif_nonneg _ _)
  have hg := (G_le_base s.exponent k hr').trans (base_upper s.exponent hr)
  have hc : cross f w ≤ av f w := sub_nonneg.mp ((dif_eq _ _) ▸ dif_nonneg f w)
  have hc' := (mul_le_mul_of_nonneg_left hc
      (mul_nonneg hη (G_nonneg s.exponent k hr'))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hη) (av_nonneg f w))
  rw [pair_eq s k η f hw]
  linarith only [hd, hc', mul_le_mul_of_nonneg_right hH (av_nonneg f w)]

private theorem form_lower (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (k : ℝ) (hB : 0 ≤ B) {N H : ℝ}
    (hp : ∀ w : ℝ × ℝ, w.1 ∈ I ε ∧ w.2 ∈ I ε →
      N * dif f w + (H - η * d q) * av f w ≤ pair q k η f w) :
    N * variance ν f + (3 / 4 * B + H - η * d q) * mass ν f ≤ form ν q k B η f := by
  have hd := (dif_integrable hf).const_mul N
  have ha := (av_integrable hf).const_mul (H - η * d q)
  have h := integral_mono_ae (hd.add ha) (pair_integrable s p hf k η)
    (p.pairs.mono hp)
  simp only [Pi.add_apply] at h
  rw [integral_add hd ha, integral_const_mul, integral_const_mul, integral_av hf,
    integral_dif hf] at h
  unfold form
  linarith only [h, mul_le_mul_of_nonneg_left (Y_bounds s p hf).1 hB]

theorem form_low (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) (hη : 0 ≤ η) :
    gap q R * variance ν f + (3 / 4 * B + (L q k (1/2) - L q k 1) - η * d q) *
      mass ν f ≤ form ν q k B η f := by
  refine form_lower s p hf k hB fun w hw => ?_
  obtain ⟨haε, ha, hr, _⟩ := s.geom hw
  exact point_bound s k hη f hw (fun ha' => s.close hk ha' haε hr)
    (sub_le_sub (L_anti s.exponent k (a_nonneg w) ha)
      (L_anti s.exponent k zero_le_one hr))

theorem form_high (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : R ≤ k) (hB : 0 ≤ B) (hη : 0 ≤ η) :
    (3 / 4 * B + 4 * d q - η * d q) * mass ν f ≤ form ν q k B η f := by
  rw [← zero_add ((3 / 4 * B + 4 * d q - η * d q) * mass ν f),
    ← zero_mul (variance ν f)]
  refine form_lower s p hf k hB fun w hw => ?_
  obtain ⟨haε, ha, hr, _⟩ := s.geom hw
  exact point_bound s k hη f hw (fun ha' => sub_nonneg.mpr
    (G_anti s.exponent k ha' (by linarith))) (s.far_loss hk (a_nonneg w) haε hr)

theorem mass_nonneg (ν : Measure ℝ) (f : ℝ → ℝ) : 0 ≤ mass ν f :=
  integral_nonneg fun _ => sq_nonneg _

@[simp] theorem mass_one (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    mass ν (fun _ => 1) = 1 := by simp [mass]

/-- Rank-one loss of coercivity below the high-frequency cutoff. -/
theorem D_gap (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) :
    gap q R * variance ν f + (3 / 4 * B - 2 * d q) * mass ν f ≤ D ν q k B f := by
  refine le_trans ?_ (form_low s p hf hk hB (by norm_num : (0:ℝ) ≤ 2))
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg ν f)
  linarith [L_anti s.exponent k (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1)]

theorem D_high (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : R ≤ k) (hB : 0 ≤ B) : (3 / 4 * B + 2 * d q) * mass ν f ≤ D ν q k B f := by
  refine le_trans ?_ (form_high s p hf hk hB (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by ring)

theorem D_lower (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : 0 ≤ k) (hB : 0 ≤ B) :
    (3 / 4 * B - 2 * d q) * mass ν f ≤ D ν q k B f := by
  rcases le_total k R with hkR | hRk
  · exact (le_add_of_nonneg_left (mul_nonneg s.gap_pos.le (variance_nonneg hf))).trans
      (D_gap s p hf ⟨hk, hkR⟩ hB)
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith [d_pos s.exponent])
      (mass_nonneg ν f)) (D_high s p hf hRk hB)

theorem D_mean_zero (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hz : mean ν f = 0) :
    (3 / 4 * B + d q) * mass ν f ≤ D ν q k B f := by
  rcases le_total k R with hkR | hRk
  · have hd := D_gap s p hf ⟨hk, hkR⟩ hB
    rw [variance, hz, zero_pow (by decide : 2 ≠ 0), sub_zero, ← add_mul] at hd
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [s.gap_large]) (mass_nonneg ν f)) hd
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith [d_pos s.exponent])
      (mass_nonneg ν f)) (D_high s p hf hRk hB)

theorem K_lower (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : 0 ≤ k) (hB : 0 ≤ B) :
    (3 / 4 * B + (L q k (1/2) - L q k 1)) * mass ν f ≤ K ν q k B f ∨
    (3 / 4 * B + 4 * d q) * mass ν f ≤ K ν q k B f := by
  rcases le_total k R with hkR | hRk
  · left
    have hl := form_low s p hf ⟨hk, hkR⟩ hB (le_refl (0:ℝ))
    rw [zero_mul, sub_zero] at hl
    exact (le_add_of_nonneg_left (mul_nonneg s.gap_pos.le (variance_nonneg hf))).trans hl
  · right
    simpa only [K, zero_mul, sub_zero] using form_high s p hf hRk hB (le_refl (0:ℝ))

theorem K_nonneg (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : 0 ≤ k) (hB : 0 ≤ B) : 0 ≤ K ν q k B f := by
  have hd := d_pos s.exponent
  have hm := mass_nonneg ν f
  have hL := sub_nonneg.mpr (L_anti s.exponent k
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1))
  rcases K_lower s p hf hk hB with h | h <;> exact le_trans (by positivity) h

theorem K_pos (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hm : 0 < mass ν f) : 0 < K ν q k B f := by
  have hd := d_pos s.exponent
  have hL := sub_pos.mpr (L_strict_anti s.exponent hk
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1))
  rcases K_lower s p hf hk.le hB with h | h <;> exact lt_of_lt_of_le (by positivity) h

def block (ν : Measure ℝ) (q k B : ℝ) (f g : ℝ → ℝ) : ℝ := D ν q k B f + K ν q k B g

theorem block_mean_zero (s : Scales q R ε) (p : Profile ε ν)
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hk : 0 ≤ k) (hB : 0 ≤ B)
    (hz : mean ν f = 0) : 0 ≤ block ν q k B f g := by
  have hd := d_pos s.exponent
  exact add_nonneg (le_trans (mul_nonneg (by positivity) (mass_nonneg ν f))
    (D_mean_zero s p hf hk hB hz)) (K_nonneg s p hg hk hB)

/-- Every pair of vectors has a nontrivial coefficient combination
with nonnegative form. Thus there is no negative definite plane. -/
theorem one_direction (s : Scales q R ε) (p : Profile ε ν)
    {f' g' : ℝ → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hf' : MemLp f' 2 ν) (hg' : MemLp g' 2 ν) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ 0 ≤ block ν q k B
      (fun t => x * f t - y * f' t) (fun t => x * g t - y * g' t) := by
  by_cases hz : mean ν f = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simpa only [one_mul, zero_mul, sub_zero] using block_mean_zero s p hf hg hk hB hz
  refine ⟨mean ν f', mean ν f, Or.inr hz, block_mean_zero s p
    ((hf.const_mul _).sub (hf'.const_mul _)) ((hg.const_mul _).sub (hg'.const_mul _)) hk hB ?_⟩
  unfold mean
  rw [integral_sub ((hf.integrable (by norm_num)).const_mul _)
    ((hf'.integrable (by norm_num)).const_mul _), integral_const_mul, integral_const_mul]
  ring

theorem block_right_zero (ν : Measure ℝ) (q k B : ℝ) (f : ℝ → ℝ) :
    block ν q k B f (fun _ => 0) = D ν q k B f := by
  simp [block, K, form, pair, Y, dif, cross]

theorem D_shear (ν : Measure ℝ) (q k b B : ℝ) (f : ℝ → ℝ) :
    D ν q k B f - D ν q k b f = (B - b) * Y ν f := by
  unfold D form
  ring

theorem D_trial (s : Scales q R ε) (p : Profile ε ν) (hk : k ∈ Icc 0 R)
    (hB : B ∈ Icc 0 (4 * d q)) :
    D ν q k B (fun _ => 1) ≤ 5 * d q + 2 * L q R 0 := by
  have hf : MemLp (fun _ => (1:ℝ)) 2 ν := memLp_const _
  have hY := (Y_bounds s p hf).2
  rw [mass_one] at hY
  have hB' := mul_le_mul_of_nonneg_left hY hB.1
  have hi : (∫ w, pair q k 2 (fun _ => 1) w ∂ν.prod ν) ≤ 2 * L q R 0 := by
    have h := integral_mono_ae (pair_integrable s p hf k 2)
      (integrable_const (2 * L q R 0)) (by
        filter_upwards [p.pairs] with w hw
        have hr := zero_lt_one.trans_le (s.geom hw).2.2.1
        have h₁ := (L_anti s.exponent k le_rfl (a_nonneg w)).trans
          (L_mono s.exponent hk.1 hk.2 0)
        have h₂ := (L_anti s.exponent k le_rfl hr.le).trans
          (L_mono s.exponent hk.1 hk.2 0)
        have h₃ := base_nonneg s.exponent hr.le
        simp only [pair, dif, cross, gain]
        linarith)
    simpa using h
  unfold D form
  linarith only [hi, hB', hB.2]

theorem D_trial_zero (s : Scales q R ε) (p : Profile ε ν) :
    D ν q 0 0 (fun _ => 1) ≤ -(2 / 3) * d q := by
  have hf : MemLp (fun _ => (1:ℝ)) 2 ν := memLp_const _
  have h := integral_mono_ae (pair_integrable s p hf 0 2)
    (integrable_const (-(2 / 3) * d q)) (by
      filter_upwards [p.pairs] with w hw
      have hr := zero_lt_one.trans_le (s.geom hw).2.2.1
      have hl := base_lower s.exponent hr (s.geom hw).2.2.2
      simp only [pair, dif, cross, gain, L_zero]
      linarith)
  simpa [D, form] using h

private theorem pair_diff (q k h : ℝ) (f : ℝ → ℝ) (w : ℝ × ℝ) :
    pair q h 2 f w - pair q k 2 f w =
      ((L q h (a w) - L q k (a w)) + (L q h (r w) - L q k (r w))) *
        (av f w - dif f w) := by
  unfold pair gain
  rw [dif_eq]
  ring

private theorem point_diff (s : Scales q R ε) (hk : 0 ≤ k) (hkh : k ≤ h) (hR : h ≤ R)
    (f : ℝ → ℝ) {w : ℝ × ℝ} (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    2 * (h ^ q - k ^ q) * slope q R * av f w - 2 * (h ^ q - k ^ q) * L q 1 0 * dif f w
      ≤ pair q h 2 f w - pair q k 2 f w ∧
    pair q h 2 f w - pair q k 2 f w ≤ 2 * (h ^ q - k ^ q) * L q 1 0 * av f w := by
  obtain ⟨_, ha, hr, hr'⟩ := s.geom hw
  have hr₀ := zero_le_one.trans hr
  have hq := s.exponent
  let W := (L q h (a w) - L q k (a w)) + (L q h (r w) - L q k (r w))
  have hl : 2 * (h ^ q - k ^ q) * slope q R ≤ W := by
    unfold W
    linarith only [L_diff_lower hq hk hkh hR (a_nonneg w) (by linarith),
      L_diff_lower hq hk hkh hR hr₀ hr']
  have hu : W ≤ 2 * (h ^ q - k ^ q) * L q 1 0 := by
    unfold W
    linarith only [L_diff_upper hq hk hkh (a_nonneg w), L_diff_upper hq hk hkh hr₀]
  have hW : 0 ≤ W := add_nonneg (sub_nonneg.mpr (L_mono hq hk hkh _))
    (sub_nonneg.mpr (L_mono hq hk hkh _))
  rw [pair_diff, mul_sub _ (av f w) (dif f w)]
  exact ⟨sub_le_sub (mul_le_mul_of_nonneg_right hl (av_nonneg f w))
      (mul_le_mul_of_nonneg_right hu (dif_nonneg f w)),
    (sub_le_self _ (mul_nonneg hW (dif_nonneg f w))).trans
      (mul_le_mul_of_nonneg_right hu (av_nonneg f w))⟩

/-- The variance term is the entire cost of allowing signed tests. -/
theorem D_diff (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (B : ℝ) (hk : 0 ≤ k) (hkh : k ≤ h) (hR : h ≤ R) :
    2 * (h ^ q - k ^ q) * slope q R * mass ν f -
      2 * (h ^ q - k ^ q) * L q 1 0 * variance ν f ≤ D ν q h B f - D ν q k B f ∧
    D ν q h B f - D ν q k B f ≤ 2 * (h ^ q - k ^ q) * L q 1 0 * mass ν f := by
  have hi := pair_integrable s p hf h 2
  have hj := pair_integrable s p hf k 2
  have ha := (av_integrable hf).const_mul (2 * (h ^ q - k ^ q) * slope q R)
  have hd := (dif_integrable hf).const_mul (2 * (h ^ q - k ^ q) * L q 1 0)
  have hu := (av_integrable hf).const_mul (2 * (h ^ q - k ^ q) * L q 1 0)
  have hl := integral_mono_ae (ha.sub hd) (hi.sub hj)
    (p.pairs.mono fun _ hw => (point_diff s hk hkh hR f hw).1)
  have hu' := integral_mono_ae (hi.sub hj) hu
    (p.pairs.mono fun _ hw => (point_diff s hk hkh hR f hw).2)
  simp only [Pi.sub_apply] at hl hu'
  rw [integral_sub ha hd, integral_sub hi hj, integral_const_mul, integral_const_mul,
    integral_av hf, integral_dif hf] at hl
  rw [integral_sub hi hj, integral_const_mul, integral_av hf] at hu'
  unfold D form
  rw [add_sub_add_left_eq_sub]
  exact ⟨hl, hu'⟩

end GsqgSingular.Band
