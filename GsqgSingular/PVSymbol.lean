module

public import GsqgSingular.Velocity
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Singular plane kernel, positivity and exact Fourier symbol

The complex plane is used as the Euclidean plane with Lebesgue area.
First compute the rotationally invariant integral of 1 − cos(ξ · z).
Differentiation with respect to ξ determines the odd kernel, including
its sign and normalization, without a gamma function convention.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology ComplexConjugate
namespace GsqgSingular.PV

variable {α : ℝ}

def coord (z : ℂ) : Point := (z.re, z.im)
def pair (w : Point) (z : ℂ) : ℝ := w.1 * z.re + w.2 * z.im
def size (w : Point) : ℝ := |w.1| + |w.2|
def sqLen (w : Point) : ℝ := w.1 ^ 2 + w.2 ^ 2
def radial (α : ℝ) (z : ℂ) : ℝ := ‖z‖ ^ (-2 - α)
def major (α : ℝ) (z : ℂ) : ℝ := radial α z * ‖z‖ * min ‖z‖ 1
def phaseDefect (α : ℝ) (w : Point) (z : ℂ) : ℝ :=
  radial α z * (1 - Real.cos (pair w z))

/-- The scalar normalizing integral, before differentiating in frequency. -/
def normal (α : ℝ) : ℝ := ∫ z : ℂ, phaseDefect α (1,0) z

theorem size_nonneg (w : Point) : 0 ≤ size w := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem radial_nonneg (α : ℝ) (z : ℂ) : 0 ≤ radial α z :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem pair_bound (w : Point) (z : ℂ) : |pair w z| ≤ size w * ‖z‖ := by
  unfold pair size
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _))

theorem radial_measurable (α : ℝ) : Measurable (radial α) :=
  measurable_norm.pow_const _

theorem pair_continuous (w : Point) : Continuous (pair w) := by
  unfold pair
  fun_prop

theorem major_nonneg (α : ℝ) (z : ℂ) : 0 ≤ major α z :=
  mul_nonneg (mul_nonneg (radial_nonneg _ _) (norm_nonneg _))
    (le_min (norm_nonneg _) zero_le_one)

/-- The radial density is r^(1−α) below one and r^(−α) above one.
Both inequalities on α are used. -/
theorem major_integrable (ha : 1 < α) (hb : α < 2) : Integrable (major α) := by
  let g : ℝ → ℝ := fun r => r ^ (-2 - α) * r * min r 1
  change Integrable (fun z : ℂ => g ‖z‖)
  rw [integrable_fun_norm_addHaar (f := g) volume, Complex.finrank_real_complex,
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  constructor
  · have h : IntegrableOn (fun r : ℝ => r ^ (1 - α)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine h.congr_fun ?_ measurableSet_Ioo
    intro r hr
    have h0 : 0 < r := hr.1
    simp only [g, smul_eq_mul, Nat.reduceSub, pow_one, min_eq_left hr.2.le]
    rw [show 1 - α = -2 - α + 1 + 1 + 1 by ring, Real.rpow_add_one h0.ne',
      Real.rpow_add_one h0.ne', Real.rpow_add_one h0.ne']
    ring
  · have h : IntegrableOn (fun r : ℝ => r ^ (-α)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine h.congr_fun ?_ measurableSet_Ioi
    intro r hr
    have h1 : 1 < r := hr
    have h0 := zero_lt_one.trans h1
    simp only [g, smul_eq_mul, Nat.reduceSub, pow_one, min_eq_right h1.le, mul_one]
    rw [show -α = -2 - α + 1 + 1 by ring, Real.rpow_add_one h0.ne', Real.rpow_add_one h0.ne']
    ring

theorem phaseDefect_nonneg (α : ℝ) (w : Point) (z : ℂ) :
    0 ≤ phaseDefect α w z :=
  mul_nonneg (radial_nonneg _ _) (sub_nonneg.mpr (Real.cos_le_one _))

private theorem cos_estimate (w : Point) (z : ℂ) :
    1 - Real.cos (pair w z) ≤ (size w ^ 2 + 2) * ‖z‖ * min ‖z‖ 1 := by
  rcases le_total ‖z‖ 1 with h | h
  · rw [min_eq_left h]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (pair_bound w z) 2
    rw [sq_abs, mul_pow] at hsq
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := pair w z), sq_nonneg ‖z‖]
  · rw [min_eq_right h, mul_one]
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ size w ^ 2 + 2)
    linarith [Real.neg_one_le_cos (pair w z), sq_nonneg (size w)]

theorem phaseDefect_integrable (ha : 1 < α) (hb : α < 2) (w : Point) :
    Integrable (phaseDefect α w) := by
  have hm : Measurable (phaseDefect α w) :=
    (radial_measurable _).mul (measurable_const.sub (Real.continuous_cos.comp (pair_continuous w)).measurable)
  refine ((major_integrable ha hb).const_mul (size w ^ 2 + 2)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (phaseDefect_nonneg _ _ _)]
  exact (mul_le_mul_of_nonneg_left (cos_estimate w z) (radial_nonneg α z)).trans_eq
    (by unfold major; ring)

theorem normal_pos (ha : 1 < α) (hb : α < 2) : 0 < normal α := by
  refine (integral_pos_iff_support_of_nonneg (phaseDefect_nonneg _ _)
    (phaseDefect_integrable ha hb (1,0))).mpr ?_
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hcont : ContinuousAt (phaseDefect α (1,0)) (π : ℂ) :=
    (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hπ))).mul
      (continuousAt_const.sub (Real.continuous_cos.comp (pair_continuous (1,0))).continuousAt)
  have hval : 0 < phaseDefect α (1,0) (π : ℂ) := by
    simp only [phaseDefect, pair, Complex.ofReal_re, one_mul, zero_mul, add_zero,
      Real.cos_pi]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hπ) _) (by norm_num)
  apply volume.measure_pos_of_mem_nhds (x := (π : ℂ))
  exact hcont.eventually_ne hval.ne'

private theorem integral_mul_complex {c : ℂ} (hc : c ≠ 0) (g : ℂ → ℝ) :
    (∫ z : ℂ, g (c * z)) = (‖c‖ ^ 2)⁻¹ * ∫ z : ℂ, g z := by
  have hr := norm_pos_iff.mpr hc
  have hrc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let u : ℂ := c / (‖c‖ : ℂ)
  have h₁ : ‖u‖ = 1 := by
    rw [show u = c / (‖c‖ : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr.le, div_self hr.ne']
  have hu : u ≠ 0 := norm_pos_iff.mp (by rw [h₁]; exact zero_lt_one)
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toEquiv := Equiv.mulLeft₀ u hu
      map_add' := fun x y => mul_add u x y
      map_smul' := fun r x => mul_smul_comm r u x
      norm_map' := fun x => (norm_mul u x).trans (by rw [h₁, one_mul]) }
  have he : (fun z : ℂ => g (c * z)) = fun z : ℂ => g (‖c‖ • e z) := by
    funext z
    change g (c * z) = g (‖c‖ • (c / (‖c‖ : ℂ) * z))
    rw [Complex.real_smul, ← mul_assoc, mul_div_cancel₀ _ hrc]
  rw [he, e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y => g (‖c‖ • y)), Measure.integral_comp_smul_of_nonneg volume g ‖c‖ (hR := hr.le),
    Complex.finrank_real_complex, smul_eq_mul]

/-- Exact radial law for the absolutely convergent cosine integral. -/
theorem phaseDefect_integral (ha : 1 < α) (w : Point) :
    (∫ z : ℂ, phaseDefect α w z) = normal α * sqLen w ^ (α / 2) := by
  let c : ℂ := ⟨w.1,-w.2⟩
  have hc : ‖c‖ ^ 2 = sqLen w := by
    simp only [c, Complex.sq_norm, Complex.normSq_apply, sqLen]
    ring
  by_cases hz : c = 0
  · have h₁ : w.1 = 0 := congrArg Complex.re hz
    have h₂ : w.2 = 0 := neg_eq_zero.mp (congrArg Complex.im hz)
    simp [phaseDefect, pair, h₁, h₂, sqLen, Real.zero_rpow (by linarith : α / 2 ≠ 0)]
  have hr := norm_pos_iff.mpr hz
  have h := integral_mul_complex hz (phaseDefect α (1,0))
  have he : (fun z => phaseDefect α (1,0) (c * z)) =
      fun z => ‖c‖ ^ (-2 - α) * phaseDefect α w z := by
    funext z
    have hpair : pair (1,0) (c * z) = pair w z := by
      simp [pair, c, Complex.mul_re]
    rw [phaseDefect, phaseDefect, hpair, radial, radial, norm_mul,
      Real.mul_rpow hr.le (norm_nonneg z)]
    ring
  rw [he, integral_const_mul] at h
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hr (-2 - α)).ne'
  rw [h, ← hc, ← Real.rpow_natCast_mul hr.le, show (↑(2 : ℕ) : ℝ) * (α / 2) = α by
    push_cast; ring]
  rw [mul_comm (normal α), ← mul_assoc, ← Real.rpow_add hr,
    show -2 - α + α = -↑(2 : ℕ) by push_cast; ring,
    Real.rpow_neg hr.le, Real.rpow_natCast]
  rfl

def move (w v : Point) (t : ℝ) : Point := (w.1 + t * v.1, w.2 + t * v.2)
def sineMoment (α : ℝ) (w v : Point) (z : ℂ) : ℝ :=
  radial α z * pair v z * Real.sin (pair w z)

@[simp] theorem move_zero (w v : Point) : move w v 0 = w := by simp [move]

theorem pair_move (w v : Point) (t : ℝ) (z : ℂ) :
    pair (move w v t) z = pair w z + t * pair v z := by
  unfold pair move
  ring

private theorem sine_bound (w v : Point) {t : ℝ} (ht : t ∈ Ioo (-1) 1) (z : ℂ) :
    |Real.sin (pair (move w v t) z)| ≤ (size w + size v + 1) * min ‖z‖ 1 := by
  rcases le_total ‖z‖ 1 with h | h
  · rw [min_eq_left h, pair_move]
    refine Real.abs_sin_le_abs.trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, add_mul, add_mul, one_mul]
    have h₁ : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    exact (add_le_add (pair_bound w z)
      ((mul_le_of_le_one_left (abs_nonneg _) h₁).trans (pair_bound v z))).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  · rw [min_eq_right h, mul_one]
    exact (Real.abs_sin_le_one _).trans
      (le_add_of_nonneg_left (add_nonneg (size_nonneg _) (size_nonneg _)))

theorem sineMoment_bound (α : ℝ) (w v : Point) {t : ℝ} (ht : t ∈ Ioo (-1) 1) (z : ℂ) :
    ‖sineMoment α (move w v t) v z‖ ≤
      (size v * (size w + size v + 1)) * major α z := by
  rw [sineMoment, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (radial_nonneg _ _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pair_bound v z) (radial_nonneg _ _))
    (sine_bound w v ht z) (abs_nonneg _) (mul_nonneg (radial_nonneg _ _)
      (mul_nonneg (size_nonneg _) (norm_nonneg _)))).trans_eq ?_
  unfold major
  ring

private theorem phaseDefect_deriv (α : ℝ) (w v : Point) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => phaseDefect α (move w v s) z) (sineMoment α (move w v t) v z) t := by
  have hp : HasDerivAt (fun s => pair (move w v s) z) (pair v z) t := by
    simp_rw [pair_move]
    simpa only [one_mul] using
      (((hasDerivAt_id' t).mul_const (pair v z)).const_add (pair w z))
  unfold phaseDefect sineMoment
  convert (hp.cos.const_sub 1).const_mul (radial α z) using 1
  ring

/-- The identity is differentiated under an L¹ majorant that is uniform
on a neighborhood of the chosen frequency. -/
theorem integral_deriv (ha : 1 < α) (hb : α < 2) (w v : Point) :
    Integrable (sineMoment α w v) ∧
    HasDerivAt (fun t => normal α * sqLen (move w v t) ^ (α / 2))
      (∫ z : ℂ, sineMoment α w v z) 0 := by
  have hm (p : Point) : Measurable (sineMoment α p v) :=
    ((radial_measurable _).mul (pair_continuous v).measurable).mul
      (Real.continuous_sin.comp (pair_continuous p)).measurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => phaseDefect α (move w v t)) (F' := fun t => sineMoment α (move w v t) v)
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun _ => (phaseDefect_integrable ha hb _).aestronglyMeasurable)
    (phaseDefect_integrable ha hb _) (hm _).aestronglyMeasurable
    (Eventually.of_forall fun z _ ht => sineMoment_bound α w v ht z)
    ((major_integrable ha hb).const_mul (size v * (size w + size v + 1)))
    (Eventually.of_forall fun z t _ => phaseDefect_deriv α w v t z)
  simpa only [move_zero, phaseDefect_integral ha] using h

def vec (k : Mode) : Point := (k.1, k.2)
def projected (v : Point) (k : Mode) : ℝ := v.1 * (k.1 : ℝ) + v.2 * (k.2 : ℝ)

private theorem sqLen_deriv (k : Mode) (v : Point) :
    HasDerivAt (fun t => sqLen (move (vec k) v t)) (2 * projected v k) 0 := by
  have h (w r : ℝ) : HasDerivAt (fun t => (w + t * r)^2) (2 * w * r) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const r).const_add w).fun_pow 2)
  unfold sqLen move vec projected
  convert (h (k.1 : ℝ) v.1).add (h (k.2 : ℝ) v.2) using 1
  ring

theorem sineMoment_integral (ha : 1 < α) (hb : α < 2) (v : Point) (k : Mode) :
    (∫ z : ℂ, sineMoment α (vec k) v z) =
      α * normal α * projected v k * symbol α k := by
  by_cases hk : k = 0
  · simp [hk, sineMoment, pair, vec, symbol]
  have hw : sqLen (move (vec k) v 0) ≠ 0 := by
    rw [move_zero]
    exact (zero_lt_one.trans_le (Decay.wavelength_lower hk)).ne'
  have h := ((sqLen_deriv k v).rpow_const (p := α/2) (Or.inl hw)).const_mul (normal α)
  rw [((integral_deriv ha hb (vec k) v).2.unique h), move_zero, symbol, ite_eq_right hk,
    show α / 2 - 1 = -1 + α / 2 by ring]
  unfold sqLen vec
  ring

/-- Multiplier of a translated difference before normalization. -/
def factor (α : ℝ) (v : Point) (k : Mode) (z : ℂ) : ℂ :=
  ((radial α z * pair v z : ℝ) : ℂ) * (Shift.phase k (coord z) - 1)

theorem coord_continuous : Continuous coord :=
  Complex.continuous_re.prodMk Complex.continuous_im

private theorem phase_exp (k : Mode) (z : ℂ) :
    Shift.phase k (coord z) = Complex.exp (↑(-pair (vec k) z) * Complex.I) := by
  simp only [Shift.phase, vec, pair, coord, Complex.ofReal_neg]
  congr 1
  ring

theorem phase_bound (k : Mode) (z : ℂ) :
    ‖Shift.phase k (coord z) - 1‖ ≤ (2 * Decay.weight k) * min ‖z‖ 1 := by
  rcases le_total ‖z‖ 1 with h | h
  · rw [min_eq_left h, phase_exp, mul_comm _ Complex.I]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_neg]
    refine (pair_bound (vec k) z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold size vec Decay.weight
    dsimp
    linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
  · rw [min_eq_right h, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [phase_exp, Complex.norm_exp_ofReal_mul_I, norm_one]
    unfold Decay.weight
    linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]

theorem factor_bound (α : ℝ) (v : Point) (k : Mode) (z : ℂ) :
    ‖factor α v k z‖ ≤ (size v * (2 * Decay.weight k)) * major α z := by
  rw [factor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (radial_nonneg _ _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pair_bound v z) (radial_nonneg _ _))
    (phase_bound k z) (norm_nonneg _) (mul_nonneg (radial_nonneg _ _)
      (mul_nonneg (size_nonneg _) (norm_nonneg _)))).trans_eq ?_
  unfold major
  ring

theorem factor_integrable (ha : 1 < α) (hb : α < 2) (v : Point) (k : Mode) :
    Integrable (factor α v k) := by
  have hm : Measurable (factor α v k) :=
    (Complex.continuous_ofReal.measurable.comp
      ((radial_measurable α).mul (pair_continuous v).measurable)).mul
      (((Shift.continuous_phase k).comp coord_continuous).measurable.sub measurable_const)
  exact ((major_integrable ha hb).const_mul (size v * (2 * Decay.weight k))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall (factor_bound α v k))

private theorem factor_re_neg (α : ℝ) (v : Point) (k : Mode) (z : ℂ) :
    (factor α v k (-z)).re = -(factor α v k z).re := by
  have hp (p : Point) : pair p (-z) = -pair p z := by simp [pair]; ring
  simp only [factor, phase_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    hp, radial, norm_neg]
  ring

private theorem factor_im (α : ℝ) (v : Point) (k : Mode) (z : ℂ) :
    (factor α v k z).im = -sineMoment α (vec k) v z := by
  simp only [factor, phase_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
    Complex.one_im, sub_zero, sineMoment, mul_neg]

/-- Exact symbol of the absolutely integrable difference kernel.
The minus sign comes from translating by −z. -/
theorem factor_integral (ha : 1 < α) (hb : α < 2) (v : Point) (k : Mode) :
    (∫ z : ℂ, factor α v k z) =
      -↑(α * normal α * projected v k * symbol α k) * Complex.I := by
  have hf := factor_integrable ha hb v k
  apply Complex.ext
  · have h := integral_neg_eq_self (fun z => (factor α v k z).re) volume
    simp only [factor_re_neg, integral_neg] at h
    have hre : (∫ z : ℂ, (factor α v k z).re) = (∫ z : ℂ, factor α v k z).re :=
      integral_re hf
    rw [← hre]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, neg_zero, zero_mul, sub_self]
    linarith
  · have him : (∫ z : ℂ, (factor α v k z).im) = (∫ z : ℂ, factor α v k z).im :=
      integral_im hf
    rw [← him]
    simp only [factor_im, integral_neg, sineMoment_integral ha hb, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, mul_zero, add_zero]

end GsqgSingular.PV
