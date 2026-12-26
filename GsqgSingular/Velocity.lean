/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Velocity.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Constant
public import GsqgSingular.FourierUnique
public import GsqgSingular.FourierDeriv
public import GsqgSingular.Decay
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Velocity on smooth torus data

Construct the real spatial velocity from the Fourier formula in in:eq, with
the zero mode deleted. The inversion argument uses absolute summability of
the coefficients and, for each derivative, a polynomially weighted moment.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ComplexConjugate Real
namespace GsqgSingular.Synthesis

/-- An ℓ¹ moment weight dominating the operator norm of the angular form. -/
abbrev weight := Decay.weight

theorem weight_pos (k : Mode) : 0 < weight k := Decay.weight_pos k

theorem angle_le (k : Mode) : ‖Constant.angle k‖ ≤ weight k := by
  unfold Constant.angle
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (abs_nonneg (k.1 : ℝ))
  have h₂ := mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (abs_nonneg (k.2 : ℝ))
  unfold weight Decay.weight
  linarith

def character (r : ℝ) : ℂ := Complex.exp ((r : ℂ) * Complex.I)

theorem character_smooth : ContDiff ℝ ∞ character :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem character_deriv (r : ℝ) :
    HasDerivAt character (character r * Complex.I) r := by
  have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := r))
  simpa only [one_mul] using! (h.mul_const Complex.I).cexp

theorem character_iterated (n : ℕ) :
    iteratedDeriv n character = fun r => Complex.I ^ n * character r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext r
    rw [((character_deriv r).const_mul _).deriv, pow_succ]
    ring

def basis (k : Mode) : Point → ℂ := character ∘ Constant.angle k

theorem basis_eq (k : Mode) (x : Point) : basis k x = Shift.phase (-k) x :=
  (Constant.phase_pos k x).symm

theorem basis_norm (k : Mode) (x : Point) : ‖basis k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem basis_periodic (k : Mode) : Periodic (basis k) := by
  intro x p
  simp only [basis, Function.comp_apply, character, Constant.angle_lattice,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat,
    add_mul, Complex.exp_add]
  rw [mul_assoc (↑(k.1 * p.1 + k.2 * p.2) : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem basis_smooth (k : Mode) : ContDiff ℝ ∞ (basis k) :=
  character_smooth.comp_continuousLinearMap

theorem basis_bound (k : Mode) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (basis k) x‖ ≤ weight k ^ n := by
  rw [basis, (Constant.angle k).iteratedFDeriv_comp_right character_smooth x
    (by simp : (n : WithTop ℕ∞) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, character_iterated]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, character,
    Complex.norm_exp_ofReal_mul_I, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) (angle_le k) n

/-- Complex synthesis and its real part. For conjugate-symmetric data the
real part has the very same coefficients, at every integer pair. -/
def series (a : Mode → ℂ) (x : Point) := ∑' k, a k * basis k x
def realSeries (a : Mode → ℂ) (x : Point) := (series a x).re

def Moments (a : Mode → ℂ) : Prop :=
  ∀ n : ℕ, Summable (fun k => weight k ^ n * ‖a k‖)

def Symmetric (a : Mode → ℂ) : Prop := ∀ k, conj (a k) = a (-k)

variable {a : Mode → ℂ}

theorem Moments.summable (ha : Moments a) : Summable fun k => ‖a k‖ := by
  simpa only [pow_zero, one_mul] using ha 0

theorem series_smooth (ha : Moments a) : ContDiff ℝ ∞ (series a) := by
  unfold series
  refine contDiff_tsum (N := ⊤) (𝕜 := ℝ) (f := fun k x => a k * basis k x)
    (v := fun n k => weight k ^ n * ‖a k‖)
    (fun k => contDiff_const.mul (basis_smooth k)) (fun n _ => ha n) ?_
  intro n k x _
  change ‖iteratedFDeriv ℝ n (fun y => a k • basis k y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((basis_smooth k).of_le (by simp)).contDiffAt,
    norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (basis_bound k n x) (norm_nonneg _)

theorem realSeries_smooth (ha : Moments a) : ContDiff ℝ ∞ (realSeries a) :=
  Complex.reCLM.contDiff.comp (series_smooth ha)

theorem realSeries_periodic (a : Mode → ℂ) : Periodic (realSeries a) := by
  intro x l
  simp only [realSeries, series, basis_periodic _ x l]

theorem conj_basis (k : Mode) (x : Point) : conj (basis k x) = basis (-k) x := by
  rw [basis_eq, basis_eq, neg_neg, Constant.phase_pos, Constant.phase_neg,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

theorem realSeries_eq (hs : Symmetric a) (x : Point) :
    (realSeries a x : ℂ) = series a x := by
  apply Complex.conj_eq_iff_re.mp
  unfold series
  rw [Complex.conj_tsum]
  simp only [map_mul, hs _, conj_basis]
  exact (Equiv.neg Mode).tsum_eq (fun k => a k * basis k x)

theorem basis_orthogonal (p k : Mode) :
    ((2 * π) ^ 2)⁻¹ • (∫ x in cell, basis p x * Shift.phase k x) =
      if p = k then (1 : ℂ) else 0 := by
  simp_rw [basis_eq, Constant.phase_add, Constant.phase_integral]
  have he : -p + k = 0 ↔ p = k := by rw [add_comm, ← sub_eq_add_neg, sub_eq_zero, eq_comm]
  simp only [he]

theorem coefficient (hs : Symmetric a) (ha : Summable fun k => ‖a k‖) (k : Mode) :
    fourier (realSeries a) k = a k := by
  let F := fun (p : Mode) (x : Point) => a p * basis p x * Shift.phase k x
  have hi (p : Mode) : IntegrableOn (F p) cell :=
    ((continuous_const.mul (basis_smooth p).continuous).mul
      (Shift.continuous_phase k)).continuousOn.integrableOn_compact isCompact_Icc
  have hnorm (p : Mode) (x : Point) : ‖F p x‖ = ‖a p‖ := by
    have h' : Shift.phase k x = basis (-k) x := by rw [basis_eq, neg_neg]
    simp only [F, h', norm_mul, basis_norm, mul_one]
  have hsum : Summable fun p => ∫ x in cell, ‖F p x‖ := by
    simp_rw [hnorm, setIntegral_const, smul_eq_mul]
    exact ha.mul_left _
  change ((2 * π) ^ 2)⁻¹ • (∫ x in cell, (realSeries a x : ℂ) * Shift.phase k x) = _
  simp_rw [realSeries_eq hs, series, ← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hi hsum, tsum_eq_single k]
  · simp only [F, mul_assoc, integral_const_mul, ← mul_smul_comm, basis_orthogonal,
      ite_true, mul_one]
  · intro p hp
    have hne : -p + k ≠ 0 := by rwa [add_comm, ← sub_eq_add_neg, Ne, sub_eq_zero, eq_comm]
    simp only [F, basis_eq, mul_assoc, Constant.phase_add, integral_const_mul,
      Shift.integral_phase hne, mul_zero]

theorem fourier_symmetric (f : Field) : Symmetric (fourier f) := by
  intro k
  have hc (x : Point) : conj (Shift.phase k x) = Shift.phase (-k) x := by
    simpa only [basis_eq, neg_neg] using conj_basis (-k) x
  change conj (((2 * π) ^ 2)⁻¹ • (∫ x in cell, (f x : ℂ) * Shift.phase k x)) =
    ((2 * π) ^ 2)⁻¹ • (∫ x in cell, (f x : ℂ) * Shift.phase (-k) x)
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj, hc]

theorem reconstruct {f : Field} (hf : SmoothPeriodic f) (hm : Moments (fourier f)) :
    realSeries (fourier f) = f :=
  FourierUnique.fourier_injective (realSeries_smooth hm).continuous hf.1.continuous
    (realSeries_periodic _) hf.2 (coefficient (fourier_symmetric f) hm.summable)

theorem symbol_bound (α : ℝ) (hα : α ≤ 2) (k : Mode) :
    |symbol α k| ≤ 1 := by
  unfold symbol
  split
  · simp
  next hk =>
    have h := Decay.wavelength_lower hk
    rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)

/-- One component of i Jk m(k) θ̂(k), with d equal to −k₂ or k₁. -/
def coeff (α : ℝ) (f : Field) (d : Mode → ℝ) (k : Mode) : ℂ :=
  d k * Complex.I * symbol α k * fourier f k

theorem coeff_symmetric (α : ℝ) (f : Field) {d : Mode → ℝ}
    (hd : ∀ k, d (-k) = -d k) : Symmetric (coeff α f d) := by
  intro k
  simp only [coeff, map_mul, Complex.conj_ofReal, Complex.conj_I, fourier_symmetric f k,
    Constant.symbol_neg, hd, Complex.ofReal_neg, mul_neg, neg_mul]

theorem coeff_moments {α : ℝ} (hα : α ≤ 2) {f : Field} (hf : Moments (fourier f))
    {d : Mode → ℝ} (hd : ∀ k, |d k| ≤ weight k) : Moments (coeff α f d) := by
  intro n
  refine (hf (n+1)).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (weight_pos k).le _) (norm_nonneg _)) ?_
  intro k
  simp only [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [pow_succ, mul_assoc (weight k ^ n)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (weight_pos k).le _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_of_le_one_right (abs_nonneg (d k)) (symbol_bound _ hα k)).trans (hd k)

variable {f : Field} {α : ℝ}

def west (k : Mode) : ℝ := -(k.2 : ℝ)
def north (k : Mode) : ℝ := k.1

theorem west_bound (k : Mode) : |west k| ≤ weight k := by
  rw [west, abs_neg, weight, Decay.weight]
  exact le_add_of_nonneg_left (by positivity)

theorem north_bound (k : Mode) : |north k| ≤ weight k := by
  unfold north weight Decay.weight
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _))

/-- The actual series defining the real velocity, including k = 0. -/
def velocity (α : ℝ) (f : Field) (x : Point) : Point :=
  (realSeries (coeff α f west) x, realSeries (coeff α f north) x)

theorem velocity_smooth_of_moments (hα : α ≤ 2) (hf : Moments (fourier f)) :
    ContDiff ℝ ∞ (velocity α f) :=
  (realSeries_smooth (coeff_moments hα hf west_bound)).prodMk
    (realSeries_smooth (coeff_moments hα hf north_bound))

theorem velocity_periodic (α : ℝ) (f : Field) : Periodic (velocity α f) := by
  intro x k
  exact Prod.ext (realSeries_periodic (coeff α f west) x k)
    (realSeries_periodic (coeff α f north) x k)

theorem velocity_law_of_moments (hα : α ≤ 2) (hf : Moments (fourier f)) :
    VelocityLaw α f (velocity α f) := by
  intro k
  have h₁ := coeff_symmetric α f (d := west) (by intro k; simp [west])
  have h₂ := coeff_symmetric α f (d := north) (by intro k; simp [north])
  constructor
  · simpa only [coeff, west, Complex.ofReal_neg, Complex.ofReal_intCast] using!
      coefficient h₁ (coeff_moments hα hf west_bound).summable k
  · simpa only [coeff, north, Complex.ofReal_intCast] using!
      coefficient h₂ (coeff_moments hα hf north_bound).summable k

/-- Zeroth mode of the scalar potential is prescribed to be zero. -/
def potential (α : ℝ) (f : Field) : Field :=
  realSeries (fun k => (symbol α k : ℂ) * fourier f k)

theorem potential_moments (hα : α ≤ 2) (hf : Moments (fourier f)) :
    Moments (fun k => (symbol α k : ℂ) * fourier f k) := by
  intro n
  refine (hf n).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (weight_pos k).le _) (norm_nonneg _)) ?_
  intro k
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (symbol_bound _ hα k))
    (pow_nonneg (weight_pos k).le _)

theorem potential_law_of_moments (hα : α ≤ 2) (hf : Moments (fourier f)) (k : Mode) :
    fourier (potential α f) k = (symbol α k : ℂ) * fourier f k := by
  refine coefficient ?_ (potential_moments hα hf).summable k
  intro p
  simp only [map_mul, Complex.conj_ofReal, fourier_symmetric f p, Constant.symbol_neg]

/-- Smoothness of the spatial field supplies every summability hypothesis. -/
theorem moments (hf : SmoothPeriodic f) : Moments (fourier f) :=
  Decay.summable_fourier hf

theorem inversion (hf : SmoothPeriodic f) : realSeries (fourier f) = f :=
  reconstruct hf (moments hf)

theorem velocity_smooth (hα : α ≤ 2) (hf : SmoothPeriodic f) :
    ContDiff ℝ ∞ (velocity α f) :=
  velocity_smooth_of_moments hα (moments hf)

theorem velocity_law (hα : α ≤ 2) (hf : SmoothPeriodic f) :
    VelocityLaw α f (velocity α f) :=
  velocity_law_of_moments hα (moments hf)

/-- The spatial constitutive law is single-valued and total on smooth data.
No time existence assertion is used here. -/
theorem exists_unique_velocity (hα : α ≤ 2) (hf : SmoothPeriodic f) :
    ∃! u : Point → Point, ContDiff ℝ ∞ u ∧ Periodic u ∧ VelocityLaw α f u := by
  refine ⟨velocity α f, ⟨velocity_smooth hα hf, velocity_periodic _ _, velocity_law hα hf⟩, ?_⟩
  rintro v ⟨hv, hp, hl⟩
  exact FourierUnique.velocity_unique hv.continuous (velocity_smooth hα hf).continuous hp
    (velocity_periodic _ _) hl (velocity_law hα hf)

theorem potential_regular (hα : α ≤ 2) (hf : SmoothPeriodic f) :
    SmoothPeriodic (potential α f) :=
  ⟨realSeries_smooth (potential_moments hα (moments hf)), realSeries_periodic _⟩

theorem potential_law (hα : α ≤ 2) (hf : SmoothPeriodic f) (k : Mode) :
    fourier (potential α f) k = (symbol α k : ℂ) * fourier f k :=
  potential_law_of_moments hα (moments hf) k

theorem potential_mean (hα : α ≤ 2) (hf : SmoothPeriodic f) :
    mean (potential α f) = 0 := by
  apply Complex.ofReal_injective
  rw [← FourierUnique.fourier_zero, potential_law hα hf]
  simp [symbol]

/-- The rotated gradient of a scalar potential with J(a,b) = (−b,a). -/
def rotatedGradient (g : Field) (x : Point) : Point :=
  (-fderiv ℝ g x (0, 1), fderiv ℝ g x (1, 0))

theorem rotatedGradient_law (hα : α ≤ 2) (hf : SmoothPeriodic f) :
    VelocityLaw α f (rotatedGradient (potential α f)) := by
  obtain ⟨hs, hp⟩ := potential_regular hα hf
  have hs' := hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  intro k
  constructor
  · change fourier (fun x => -fderiv ℝ (potential α f) x (0,1)) k = _
    simp_rw [← neg_one_mul (fderiv ℝ (potential α f) _ (0,1))]
    rw [Constant.fourier_scale, FourierDeriv.fourier_snd hs' hp, potential_law hα hf]
    push_cast
    ring
  · change fourier (fun x => fderiv ℝ (potential α f) x (1,0)) k = _
    rw [FourierDeriv.fourier_fst hs' hp, potential_law hα hf]
    ring

theorem velocity_eq_rotatedGradient (hα : α ≤ 2) (hf : SmoothPeriodic f)
    {v : Point → Point} (hc : Continuous v) (hp : Periodic v) (hl : VelocityLaw α f v) :
    v = rotatedGradient (potential α f) := by
  have h := potential_regular hα hf
  have h₁ := Decay.smooth_periodic_deriv h (1,0)
  have h₂ := Decay.smooth_periodic_deriv h (0,1)
  exact FourierUnique.velocity_unique hc
    (h₂.1.continuous.neg.prodMk h₁.1.continuous) hp
    (fun x k => Prod.ext (congrArg Neg.neg (h₂.2 x k)) (h₁.2 x k))
    hl (rotatedGradient_law hα hf)

theorem velocity_as_potential (hα : α ≤ 2) (hf : SmoothPeriodic f) :
    velocity α f = rotatedGradient (potential α f) :=
  velocity_eq_rotatedGradient hα hf (velocity_smooth hα hf).continuous
    (velocity_periodic _ _) (velocity_law hα hf)

end GsqgSingular.Synthesis
