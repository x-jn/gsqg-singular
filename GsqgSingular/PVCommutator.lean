/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PVKernel
public import GsqgSingular.Hamiltonian
public import GsqgSingular.GlobalEnergyDefs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Commutators of the actual velocity on the periodic lift

The convention is [a,D]e = a De − D(ae). Subtracting the two
absolutely convergent kernel representations puts the only finite
difference on the coefficient a, with no differentiation of e.

The local estimates below use the Euclidean radius on the lift.
All cell integrals use ordinary, unnormalized Lebesgue area.

The second part treats general odd convolutions and recovers the
operator estimates for the scaled and rotated square potential cutoff.
The final estimates control all spatial derivatives of the exterior
velocity on bounded measurable input, with Gevrey order two growth. The identification
with the periodic Fourier velocity uses 1 < α < 2. Derivative estimates
for the smooth correction use only the lower bound because they apply
for any finite choice of the potential prefactor.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff ComplexConjugate
namespace GsqgSingular.PV
open Synthesis

variable {α R : ℝ} {a e f g W : Field}

def commutator (α : ℝ) (a e : Field) (x : Point) : Point :=
  a x • velocity α e x - velocity α (fun y => a y * e y) x

def commutatorKernel (α : ℝ) (a e : Field) (x z : Point) : Point :=
  ((a x - a (x-z)) * e (x-z)) • kernel α z

private theorem smooth_mul (ha : SmoothPeriodic a) (he : SmoothPeriodic e) :
    SmoothPeriodic (fun x => a x * e x) :=
  ⟨ha.1.mul he.1, fun x k => congrArg₂ (· * ·) (ha.2 x k) (he.2 x k)⟩

private theorem kernel_difference (α : ℝ) (a e : Field) (x : Point) :
    commutatorKernel α a e x =
      fun z => a x • compensated α e x z - compensated α (fun y => a y * e y) x z := by
  funext z
  rw [commutatorKernel, compensated, compensated, smul_smul, ← sub_smul]
  congr 1
  ring

theorem commutatorKernel_integrable (ha : 1 < α) (hb : α < 2)
    (h : SmoothPeriodic a) (he : SmoothPeriodic e) (x : Point) :
    Integrable (commutatorKernel α a e x) := by
  rw [kernel_difference]
  exact ((compensated_integrable ha hb he x).smul (a x)).sub
    (compensated_integrable ha hb (smooth_mul h he) x)

theorem commutator_integral (ha : 1 < α) (hb : α < 2)
    (h : SmoothPeriodic a) (he : SmoothPeriodic e) (x : Point) :
    commutator α a e x = coefficient α • ∫ z, commutatorKernel α a e x z := by
  have hv {g : Field} (hg : SmoothPeriodic g) :
      velocity α g x = coefficient α • ∫ z, compensated α g x z :=
    velocity_eq_integral ha hb hg (velocity_smooth hb.le hg).continuous (velocity_periodic _ _)
      (velocity_law hb.le hg) x
  have hi : Integrable (fun z => a x • compensated α e x z) :=
    (compensated_integrable ha hb he x).smul (a x)
  rw [commutator, hv he, hv (smooth_mul h he), kernel_difference,
    integral_sub hi (compensated_integrable ha hb (smooth_mul h he) x),
    integral_smul, smul_sub, smul_comm (a x)]

/-! ## Arbitrary splitting radius -/

def nearMass (α R : ℝ) := 2 * π * (R ^ (2 - α) / (2 - α))
def farMass (α R : ℝ) := 2 * π * (R ^ (1 - α) / (α - 1))

theorem nearMass_pos (hb : α < 2) (hR : 0 < R) : 0 < nearMass α R :=
  mul_pos Real.two_pi_pos (div_pos (Real.rpow_pos_of_pos hR _) (sub_pos.mpr hb))

theorem farMass_pos (ha : 1 < α) (hR : 0 < R) : 0 < farMass α R :=
  mul_pos Real.two_pi_pos (div_pos (Real.rpow_pos_of_pos hR _) (sub_pos.mpr ha))

theorem near_integral (hb : α < 2) (hR : 0 < R) :
    (∫ z in core R, radius z ^ (-α)) = nearMass α R := by
  have h := radial_area (fun r : ℝ => r ^ (-α)) (measurableSet_Iic (a := R))
  rw [Ioi_inter_Iic] at h
  have he : EqOn (fun r : ℝ => r * r ^ (-α)) (fun r => r ^ (1 - α)) (Ioc 0 R) := by
    intro r hr
    change r * r ^ (-α) = r ^ (1 - α)
    rw [mul_comm, ← Real.rpow_add_one hr.1.ne', neg_add_eq_sub]
  rw [core, h, setIntegral_congr_fun measurableSet_Ioc he,
    ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith)),
    show 1 - α + 1 = 2 - α by ring, Real.zero_rpow (by linarith : 2 - α ≠ 0),
    sub_zero, nearMass]

theorem far_integral (ha : 1 < α) (hR : 0 < R) :
    (∫ z in exterior R, radius z ^ (-1 - α)) = farMass α R := by
  have h := radial_area (fun r : ℝ => r ^ (-1 - α)) (measurableSet_Ioi (a := R))
  rw [Ioi_inter_Ioi, sup_eq_right.mpr hR.le] at h
  have he : EqOn (fun r : ℝ => r * r ^ (-1 - α)) (fun r => r ^ (-α)) (Ioi R) := by
    intro r hr
    have hr₀ := hR.trans (show R < r from hr)
    change r * r ^ (-1 - α) = r ^ (-α)
    rw [mul_comm, ← Real.rpow_add_one hr₀.ne', show -1 - α + 1 = -α by ring]
  rw [exterior, h, setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_rpow_of_lt (by linarith : -α < -1) hR,
    show -α + 1 = 1 - α by ring, farMass, show 1 - α = -(α - 1) by ring, neg_div_neg_eq]

theorem near_integrable (hb : α < 2) (hR : 0 < R) :
    IntegrableOn (fun z => radius z ^ (-α)) (core R) :=
  Integrable.of_integral_ne_zero ((near_integral hb hR).trans_ne (nearMass_pos hb hR).ne')

theorem far_integrable (ha : 1 < α) (hR : 0 < R) :
    IntegrableOn (fun z => radius z ^ (-1 - α)) (exterior R) :=
  Integrable.of_integral_ne_zero ((far_integral ha hR).trans_ne (farMass_pos ha hR).ne')

theorem radius_nonneg (z : Point) : 0 ≤ radius z := Real.sqrt_nonneg _

theorem norm_kernel (α : ℝ) (z : Point) : ‖kernel α z‖ ≤ radius z ^ (-1 - α) := by
  obtain ⟨w, rfl⟩ := Complex.measurableEquivRealProd.surjective z
  change ‖kernel α (coord w)‖ ≤ radius (coord w) ^ (-1 - α)
  rw [radius_coord]
  refine (kernel_bound α w).trans ?_
  by_cases hw : w = 0
  · rw [hw, norm_zero, mul_zero]
    exact Real.rpow_nonneg le_rfl _
  rw [radial, ← Real.rpow_add_one (norm_ne_zero_iff.mpr hw), show -2 - α + 1 = -1 - α by ring]

theorem norm_kernel_times_radius (α : ℝ) (z : Point) :
    radius z * ‖kernel α z‖ ≤ radius z ^ (-α) := by
  refine (mul_le_mul_of_nonneg_left (norm_kernel α z) (radius_nonneg _)).trans ?_
  rcases (radius_nonneg z).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact Real.rpow_nonneg le_rfl _
  rw [mul_comm, ← Real.rpow_add_one h.ne', show -1 - α + 1 = -α by ring]

theorem commutator_near_bound (hb : α < 2) (hR : 0 < R) (x : Point)
    {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ z ∈ core R, |a x - a (x-z)| * |e (x-z)| ≤ L * radius z) :
    ‖∫ z in core R, commutatorKernel α a e x z‖ ≤ L * nearMass α R := by
  rw [← near_integral hb hR, ← integral_const_mul]
  have hi : Integrable (fun z => radius z ^ (-α)) (volume.restrict (core R)) :=
    near_integrable hb hR
  refine norm_integral_le_of_norm_le (hi.const_mul L) ?_
  filter_upwards [ae_restrict_mem (core_measurable R)] with z hz
  rw [commutatorKernel, norm_smul, Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_right (hl z hz) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_kernel_times_radius α z) hL

theorem commutator_far_bound (ha : 1 < α) (hR : 0 < R) (x : Point)
    {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ z ∈ exterior R, |a x - a (x-z)| * |e (x-z)| ≤ M) :
    ‖∫ z in exterior R, commutatorKernel α a e x z‖ ≤ M * farMass α R := by
  rw [← far_integral ha hR, ← integral_const_mul]
  have hi : Integrable (fun z => radius z ^ (-1 - α)) (volume.restrict (exterior R)) :=
    far_integrable ha hR
  refine norm_integral_le_of_norm_le (hi.const_mul M) ?_
  filter_upwards [ae_restrict_mem (exterior_measurable R)] with z hz
  rw [commutatorKernel, norm_smul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hm z hz) (norm_kernel α z) (norm_nonneg _) hM

/-- The scale R can be chosen separately at every base point. -/
theorem commutator_bound (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (h : SmoothPeriodic a) (he : SmoothPeriodic e) (x : Point)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hl : ∀ z ∈ core R, |a x - a (x-z)| * |e (x-z)| ≤ L * radius z)
    (hm : ∀ z ∈ exterior R, |a x - a (x-z)| * |e (x-z)| ≤ M) :
    ‖commutator α a e x‖ ≤
      |coefficient α| * (L * nearMass α R + M * farMass α R) := by
  have hs := integral_add_compl (core_measurable R) (commutatorKernel_integrable ha hb h he x)
  rw [compl_core] at hs
  rw [commutator_integral ha hb h he, norm_smul, Real.norm_eq_abs, ← hs]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (commutator_near_bound hb hR x hL hl)
      (commutator_far_bound ha hR x hM hm))) (abs_nonneg _)

/-- A separated piece of the scalar contributes only its amplitude
times the explicit far mass. -/
theorem separated_velocity (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hf : SmoothPeriodic f) (x : Point) {B : ℝ} (hB : 0 ≤ B)
    (h₀ : ∀ z ∈ core R, f (x-z) = 0)
    (h₁ : ∀ z ∈ exterior R, |f (x-z)| ≤ B) :
    ‖velocity α f x‖ ≤ |coefficient α| * (B * farMass α R) := by
  have hx : f x = 0 := by simpa using h₀ 0 (by simpa [core, radius, sqLen] using hR.le)
  have hs := integral_add_compl (core_measurable R) (compensated_integrable ha hb hf x)
  have hc : (∫ z in core R, compensated α f x z) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero ?_
    intro z hz
    simp [compensated, h₀ z hz, hx]
  rw [compl_core, hc, zero_add] at hs
  rw [velocity_eq_integral ha hb hf (velocity_smooth hb.le hf).continuous
    (velocity_periodic _ _) (velocity_law hb.le hf), norm_smul, Real.norm_eq_abs, ← hs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← far_integral ha hR, ← integral_const_mul]
  have hi : Integrable (fun z => radius z ^ (-1 - α)) (volume.restrict (exterior R)) :=
    far_integrable ha hR
  refine norm_integral_le_of_norm_le (hi.const_mul B) ?_
  filter_upwards [ae_restrict_mem (exterior_measurable R)] with z hz
  rw [compensated, hx, sub_zero, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (h₁ z hz) (norm_kernel α z) (norm_nonneg _) hB

/-! ## Uniform estimates up to the inactive endpoint -/

private theorem third_sq_le {r : ℝ} (hr : |r| ≤ 1) : r ^ 2 / 3 ≤ 1 - Real.cos r := by
  have h := (abs_le.mp (Real.cos_bound hr)).2
  have hp := pow_le_pow_of_le_one (abs_nonneg r) hr (by decide : 2 ≤ 4)
  rw [sq_abs] at hp
  linarith [sq_nonneg r]

private theorem normal_lower (ha : 1 < α) (hb : α < 2) :
    π ≤ 3 * (2 - α) * normal α := by
  let D := (core 1).indicator (density α)
  have hi : Integrable (fun z : ℂ => D (coord z)) :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mpr
      ((density_integrable ha hb).indicator (core_measurable 1))
  have he : (∫ z : ℂ, D (coord z)) = 2 * π * (1 / (2 - α)) := by
    change (∫ z : ℂ, D (Complex.measurableEquivRealProd z)) = _
    rw [Complex.volume_preserving_equiv_real_prod.integral_comp', show D = (core 1).indicator (density α) from rfl,
      integral_indicator (core_measurable 1), core_mass hb zero_lt_one le_rfl, Real.one_rpow]
  have h (z : ℂ) : 1 / 3 * D (coord z) ≤
      phaseDefect α (1,0) z + phaseDefect α (0,1) z := by
    by_cases hz : coord z ∈ core 1
    · have hr : ‖z‖ ≤ 1 := by simpa [core, radius_coord] using hz
      have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      unfold D
      rw [indicator_of_mem hz, density_coord, major, min_eq_left hr]
      simp only [phaseDefect, pair, one_mul, zero_mul, add_zero, zero_add]
      rw [← mul_add, mul_assoc, ← sq, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (radial_nonneg _ _)
      linarith [third_sq_le ((Complex.abs_re_le_norm z).trans hr),
        third_sq_le ((Complex.abs_im_le_norm z).trans hr)]
    · unfold D
      rw [indicator_of_notMem hz, mul_zero]
      exact add_nonneg (phaseDefect_nonneg _ _ _) (phaseDefect_nonneg _ _ _)
  have h₁ := phaseDefect_integrable ha hb (1,0)
  have h₂ := phaseDefect_integrable ha hb (0,1)
  have hs : Integrable (fun z => phaseDefect α (1,0) z + phaseDefect α (0,1) z) := h₁.add h₂
  have ht := integral_mono (hi.const_mul (1/3)) hs h
  have hv : (∫ z : ℂ, phaseDefect α (0,1) z) = normal α := by
    rw [phaseDefect_integral ha]
    simp [sqLen]
  rw [integral_const_mul, he, integral_add h₁ h₂, hv] at ht
  change 1 / 3 * (2 * π * (1 / (2 - α))) ≤ normal α + normal α at ht
  have hpos := sub_pos.mpr hb
  field_simp at ht
  linarith

theorem coefficient_bound (ha : 1 < α) (hb : α < 2) :
    |coefficient α| ≤ 3 * (2 - α) / (α * π) := by
  have h₀ := zero_lt_one.trans ha
  have hn := mul_pos h₀ (normal_pos ha hb)
  rw [coefficient, abs_neg, abs_of_pos (inv_pos.mpr hn), ← one_div,
    div_le_div_iff₀ hn (mul_pos h₀ Real.pi_pos), one_mul]
  exact (mul_le_mul_of_nonneg_left (normal_lower ha hb) h₀.le).trans_eq (by ring)

/-- A cutoff varying at scale R costs order R^(1−α). The bound
stays finite as α tends to two. -/
theorem normalized_mass (ha : 1 < α) (hb : α < 2) (hR : 0 < R) :
    |coefficient α| * (nearMass α R / R + farMass α R) ≤
      6 / (α * (α - 1)) * R ^ (1 - α) := by
  refine (mul_le_mul_of_nonneg_right (coefficient_bound ha hb)
    (add_nonneg (div_nonneg (nearMass_pos hb hR).le hR.le) (farMass_pos ha hR).le)).trans_eq ?_
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  have h₀ := zero_lt_one.trans ha
  rw [nearMass, farMass, show 2 - α = 1 - α + 1 by ring, Real.rpow_add_one hR.ne',
    show 1 - α + 1 = 2 - α by ring]
  field_simp
  ring

theorem commutator_scale (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (h : SmoothPeriodic a) (he : SmoothPeriodic e) (x : Point)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : ∀ z ∈ core R, |a x - a (x-z)| ≤ A / R * radius z)
    (hm : ∀ z ∈ exterior R, |a x - a (x-z)| ≤ A)
    (he' : ∀ y, |e y| ≤ B) :
    ‖commutator α a e x‖ ≤ A * B * (6 / (α * (α - 1)) * R ^ (1 - α)) := by
  have hAB := mul_nonneg hA hB
  refine (commutator_bound ha hb hR h he x (div_nonneg hAB hR.le) hAB ?_ ?_).trans ?_
  · intro z hz
    exact (mul_le_mul (hl z hz) (he' _) (abs_nonneg _)
      ((abs_nonneg _).trans (hl z hz))).trans_eq (by ring)
  · exact fun z hz => mul_le_mul (hm z hz) (he' _) (abs_nonneg _) hA
  · exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (normalized_mass ha hb hR) hAB)

/-! ## Exact skew symmetry and the quadratic cancellation -/

private theorem skew_component {U V : Field} {d : Mode → ℝ}
    (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) (hU : Continuous U) (hV : Continuous V)
    (h₁ : ∀ k, fourier U k = ↑(d k) * Complex.I * fourier g k)
    (h₂ : ∀ k, fourier V k = ↑(d k) * Complex.I * fourier f k) :
    (∫ x in cell, f x * U x) = -(∫ x in cell, V x * g x) := by
  apply mul_left_cancel₀ (show ((2 * π)^2)⁻¹ ≠ (0 : ℝ) by positivity)
  rw [mul_neg]
  apply (Parseval.bilinear hf.1.continuous hU).unique
  apply (Parseval.bilinear hV hg.1.continuous).neg.congr_fun
  intro k
  rw [h₁, h₂, ← Complex.neg_re]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

theorem velocity_skew (hb : α ≤ 2) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    (∫ x in cell, f x • velocity α g x) = -(∫ x in cell, g x • velocity α f x) := by
  have hu := (velocity_smooth hb hg).continuous
  have hv := (velocity_smooth hb hf).continuous
  have h₁ : IntegrableOn (fun x => f x • velocity α g x) cell :=
    (hf.1.continuous.smul hu).continuousOn.integrableOn_compact Gradient.cell_compact
  have h₂ : IntegrableOn (fun x => g x • velocity α f x) cell :=
    (hg.1.continuous.smul hv).continuousOn.integrableOn_compact Gradient.cell_compact
  apply Prod.ext
  · rw [Prod.fst_neg, fst_integral h₁, fst_integral h₂]
    change (∫ x in cell, f x * (velocity α g x).1) = -(∫ x in cell, g x * (velocity α f x).1)
    simp_rw [mul_comm (g _) (velocity α f _).1]
    refine skew_component (d := fun k => west k * symbol α k) hf hg hu.fst hv.fst ?_ ?_
    · intro k
      rw [(velocity_law hb hg k).1, west]
      push_cast
      ring
    · intro k
      rw [(velocity_law hb hf k).1, west]
      push_cast
      ring
  · rw [Prod.snd_neg, snd_integral h₁, snd_integral h₂]
    change (∫ x in cell, f x * (velocity α g x).2) = -(∫ x in cell, g x * (velocity α f x).2)
    simp_rw [mul_comm (g _) (velocity α f _).2]
    refine skew_component (d := fun k => north k * symbol α k) hf hg hu.snd hv.snd ?_ ?_
    · intro k
      rw [(velocity_law hb hg k).2, north]
      push_cast
      ring
    · intro k
      rw [(velocity_law hb hf k).2, north]
      push_cast
      ring

theorem pairing_commutator (hb : α ≤ 2) (h : SmoothPeriodic a) (he : SmoothPeriodic e) :
    (∫ x in cell, e x • commutator α a e x) =
      (2 : ℝ) • ∫ x in cell, (a x * e x) • velocity α e x := by
  have hae := smooth_mul h he
  have h₁ : IntegrableOn (fun x => (a x * e x) • velocity α e x) cell :=
    (hae.1.continuous.smul (velocity_smooth hb he).continuous).continuousOn.integrableOn_compact
      Gradient.cell_compact
  have h₂ : IntegrableOn (fun x => e x • velocity α (fun y => a y * e y) x) cell :=
    (he.1.continuous.smul (velocity_smooth hb hae).continuous).continuousOn.integrableOn_compact
      Gradient.cell_compact
  simp_rw [commutator, smul_sub, smul_smul, mul_comm (e _) (a _)]
  rw [integral_sub h₁ h₂, velocity_skew hb he hae, sub_neg_eq_add, two_smul]

/-- The sign here matches [a,D] = aD − D(a·). The multiplier need
only be continuous and periodic in addition to its Fourier law. -/
theorem weighted_cancellation (hb : α ≤ 2) (h : SmoothPeriodic a)
    (he : SmoothPeriodic e) (hW : SmoothPeriodic W)
    {u : Point → Point} (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α e u) :
    (∫ x in cell, 2 * a x * e x * fderiv ℝ W x (u x)) =
      (∫ x in cell, e x • commutator α (fun y => a y * fderiv ℝ W y (1,0)) e x).1 +
      (∫ x in cell, e x • commutator α (fun y => a y * fderiv ℝ W y (0,1)) e x).2 := by
  have hu := FourierUnique.velocity_unique hc (velocity_smooth hb he).continuous hp
    (velocity_periodic _ _) hl (velocity_law hb he)
  have hd (p : Point) := smooth_mul h (Decay.smooth_periodic_deriv hW p)
  let F (p : Point) (x : Point) := (a x * fderiv ℝ W x p * e x) • u x
  have hi (p : Point) : IntegrableOn (F p) cell :=
    (((hd p).1.continuous.mul he.1.continuous).smul hc).continuousOn.integrableOn_compact
      Gradient.cell_compact
  rw [pairing_commutator hb (hd _) he, pairing_commutator hb (hd _) he, ← hu]
  change _ = 2 * (∫ x in cell, F (1,0) x).1 + 2 * (∫ x in cell, F (0,1) x).2
  rw [fst_integral (hi _), snd_integral (hi _), ← mul_add,
    ← integral_add (hi (1,0)).fst (hi (0,1)).snd, ← integral_const_mul]
  congr 1
  funext x
  rw [EnergyUnique.gradient_components _ (u x)]
  change _ = 2 * ((a x * fderiv ℝ W x (1,0) * e x) * (u x).1 +
    (a x * fderiv ℝ W x (0,1) * e x) * (u x).2)
  ring

/-! ## Cell translation and the two-factor integral estimate -/

theorem integral_translate (hf : SmoothPeriodic f) (z : Point) :
    (∫ x in cell, f (x-z)) = ∫ x in cell, f x := by
  let F (w : Point) (k : Mode) (x : Point) := fourier f k * basis k (x-w)
  have hi (w : Point) (k : Mode) : IntegrableOn (F w k) cell :=
    (continuous_const.mul ((basis_smooth k).continuous.comp
      (continuous_id.sub continuous_const))).continuousOn.integrableOn_compact Gradient.cell_compact
  have hs (w : Point) : Summable fun k => ∫ x in cell, ‖F w k x‖ := by
    simp only [F, norm_mul, basis_norm, mul_one, setIntegral_const, smul_eq_mul]
    exact (moments hf).summable.mul_left _
  have he (w : Point) :
      (↑(∫ x in cell, f (x-w)) : ℂ) = ∑' k, ∫ x in cell, F w k x := by
    rw [← integral_complex_ofReal, integral_tsum_of_summable_integral_norm (hi w) (hs w)]
    congr 1
    funext x
    exact (inversion_hasSum hf (x-w)).tsum_eq.symm
  have h₀ := he 0
  simp only [F, sub_zero] at h₀
  apply Complex.ofReal_injective
  rw [he, h₀]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · simp [F, hk, basis_sub, Shift.phase]
  have hz : (∫ x in cell, basis k x) = 0 := by
    simp_rw [basis_eq]
    exact Shift.integral_phase (neg_ne_zero.mpr hk)
  simp only [F, basis_sub, integral_const_mul, integral_mul_const, hz, zero_mul, mul_zero]

def cellL2 (f : Field) := √(∫ x in cell, f x ^ 2)

theorem cellL2_nonneg (f : Field) : 0 ≤ cellL2 f := Real.sqrt_nonneg _

theorem cellL2_mul_self (f : Field) : cellL2 f * cellL2 f = ∫ x in cell, f x ^ 2 :=
  Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem translated_cauchy (hf : Continuous f) (hg : SmoothPeriodic g) (z : Point) :
    (∫ x in cell, |f x| * |g (x-z)|) ≤ cellL2 f * cellL2 g := by
  have hm {v : Field} (hv : Continuous v) :
      MemLp (fun x => |v x|) (ENNReal.ofReal 2) (volume.restrict cell) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq_norm hv.abs.aestronglyMeasurable).mpr
      ((hv.abs.norm.pow 2).continuousOn.integrableOn_compact Gradient.cell_compact)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _)
    (hm hf) (hm (hg.1.continuous.comp (continuous_id.sub (continuous_const (y := z)))))
  have hs : SmoothPeriodic (fun x => g x ^ 2) := by
    simpa only [sq] using smooth_mul hg hg
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, Function.comp_apply, Pi.sub_apply, id_eq,
    integral_translate hs] at h
  exact h

private def paired (α : ℝ) (a f e : Field) (z x : Point) : Point :=
  f x • commutatorKernel α a e x z

private theorem paired_norm (α : ℝ) (a f e : Field) (z x : Point) :
    ‖paired α a f e z x‖ =
      (|a x - a (x-z)| * ‖kernel α z‖) * (|f x| * |e (x-z)|) := by
  rw [paired, commutatorKernel, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul]
  ring

private theorem paired_measurable (α : ℝ) (h : SmoothPeriodic a)
    (hf : SmoothPeriodic f) (he : SmoothPeriodic e) :
    Measurable (Function.uncurry (paired α a f e)) := by
  have tr : Continuous (fun p : Point × Point => p.2 - p.1) :=
    continuous_snd.sub continuous_fst
  exact (hf.1.continuous.comp continuous_snd).measurable.smul
    ((((h.1.continuous.comp continuous_snd).sub (h.1.continuous.comp tr)).mul
      (he.1.continuous.comp tr)).measurable.smul ((kernel_measurable α).comp measurable_fst))

private theorem paired_integrable (α : ℝ) (h : SmoothPeriodic a)
    (hf : SmoothPeriodic f) (he : SmoothPeriodic e) (z : Point) :
    IntegrableOn (paired α a f e z) cell := by
  have tr : Continuous (fun x : Point => x-z) := continuous_id.sub continuous_const
  exact (hf.1.continuous.smul (((h.1.continuous.sub (h.1.continuous.comp tr)).mul
    (he.1.continuous.comp tr)).smul continuous_const)).continuousOn.integrableOn_compact
    Gradient.cell_compact

/-- All exchanges of cell and displacement integrals include joint
absolute integrability. -/
private theorem pairing_estimate {s : Set Point} (hs : MeasurableSet s)
    (h : SmoothPeriodic a) (hf : SmoothPeriodic f) (he : SmoothPeriodic e)
    {B : Field} {C : ℝ} (hB : IntegrableOn B s)
    (hbound : ∀ z ∈ s, (∫ x in cell, ‖paired α a f e z x‖) ≤ B z * C) :
    IntegrableOn (fun x => ∫ z in s, paired α a f e z x) cell ∧
    ‖∫ x in cell, ∫ z in s, paired α a f e z x‖ ≤ (∫ z in s, B z) * C := by
  let μ := volume.restrict s
  let ν := volume.restrict cell
  let F := paired α a f e
  have hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) :=
    (paired_measurable α h hf he).aestronglyMeasurable
  have hi (z : Point) : Integrable (F z) ν := paired_integrable α h hf he z
  have hM : Integrable (fun z => B z * C) μ := Integrable.mul_const hB _
  have hj : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall hi,
      hM.mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards [ae_restrict_mem hs] with z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbound z hz
  refine ⟨hj.integral_prod_right, ?_⟩
  change ‖∫ x, ∫ z, F z x ∂μ ∂ν‖ ≤ (∫ z, B z ∂μ) * _
  rw [← integral_integral_swap hj, ← integral_mul_const]
  refine norm_integral_le_of_norm_le hM ?_
  filter_upwards [ae_restrict_mem hs] with z hz
  exact (norm_integral_le_integral_norm _).trans (hbound z hz)

private def dyad (p q : Field) (z x : Point) := |p x| * |q (x-z)|

private theorem dyad_integrable {p q : Field} (hp : SmoothPeriodic p)
    (hq : SmoothPeriodic q) (z : Point) : IntegrableOn (dyad p q z) cell :=
  (hp.1.continuous.abs.mul (hq.1.continuous.comp
    (continuous_id.sub continuous_const)).abs).continuousOn.integrableOn_compact
    Gradient.cell_compact

/-- Both factors of the near pairing can be localized independently.
Only the finite difference of the coefficient must obey the weight. -/
private theorem near_pairing (hb : α < 2) (hR : 0 < R)
    (h : SmoothPeriodic a) (hf : SmoothPeriodic f) (he : SmoothPeriodic e)
    {p q : Field} (hp : SmoothPeriodic p) (hq : SmoothPeriodic q)
    {L : ℝ} (hL : 0 ≤ L)
    (hlocal : ∀ x z, radius z ≤ R →
      |a x - a (x-z)| ≤ L * radius z * (|p x| * |q (x-z)|)) :
    IntegrableOn (fun x => ∫ z in core R, paired α a f e z x) cell ∧
    ‖∫ x in cell, ∫ z in core R, paired α a f e z x‖ ≤
      nearMass α R * (L * (cellL2 (p*f) * cellL2 (q*e))) := by
  rw [← near_integral hb hR]
  refine pairing_estimate (core_measurable R) h hf he (near_integrable hb hR) ?_
  intro z hz
  have hpf : SmoothPeriodic (p*f) := smooth_mul hp hf
  have hqe : SmoothPeriodic (q*e) := smooth_mul hq he
  have h₀ := Real.rpow_nonneg (radius_nonneg z) (-α)
  have hd : Integrable (fun x => radius z ^ (-α) *
      (L * dyad (p*f) (q*e) z x)) (volume.restrict cell) :=
    Integrable.const_mul (Integrable.const_mul (dyad_integrable hpf hqe z) _) _
  refine (integral_mono (paired_integrable α h hf he z).norm hd ?_).trans ?_
  · intro x
    simp only [paired_norm]
    have hs : |a x - a (x-z)| * ‖kernel α z‖ ≤
        (L * (|p x| * |q (x-z)|)) * radius z ^ (-α) := by
      refine (mul_le_mul_of_nonneg_right (hlocal x z hz) (norm_nonneg _)).trans ?_
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
        (norm_kernel_times_radius α z) (mul_nonneg hL (by positivity)))
    refine (mul_le_mul_of_nonneg_right hs (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
    simp only [dyad, Pi.mul_apply, abs_mul]
    ring
  · rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (translated_cauchy hpf.1.continuous hqe z) hL) h₀

/-- The tail needs no derivative of a. In each term one of the L² slots
still carries the coefficient, even for arbitrarily small R. -/
private theorem far_pairing (ha : 1 < α) (hR : 0 < R)
    (h : SmoothPeriodic a) (hf : SmoothPeriodic f) (he : SmoothPeriodic e) :
    IntegrableOn (fun x => ∫ z in exterior R, paired α a f e z x) cell ∧
    ‖∫ x in cell, ∫ z in exterior R, paired α a f e z x‖ ≤
      farMass α R * (cellL2 (a*f) * cellL2 e + cellL2 f * cellL2 (a*e)) := by
  rw [← far_integral ha hR]
  refine pairing_estimate (exterior_measurable R) h hf he (far_integrable ha hR) ?_
  intro z _
  have haf : SmoothPeriodic (a*f) := smooth_mul h hf
  have hae : SmoothPeriodic (a*e) := smooth_mul h he
  have h₁ := dyad_integrable haf he z
  have h₂ := dyad_integrable hf hae z
  have hd : Integrable (fun x => radius z ^ (-1 - α) *
      (dyad (a*f) e z x + dyad f (a*e) z x)) (volume.restrict cell) :=
    Integrable.const_mul (h₁.add h₂) _
  refine (integral_mono (paired_integrable α h hf he z).norm hd ?_).trans ?_
  · intro x
    simp only [paired_norm]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (abs_sub _ _) (norm_kernel α z) (norm_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))) (mul_nonneg (abs_nonneg _)
        (abs_nonneg _))).trans_eq ?_
    simp only [dyad, Pi.mul_apply, abs_mul]
    ring
  · rw [integral_const_mul, integral_add h₁ h₂]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (translated_cauchy haf.1.continuous he z)
        (translated_cauchy hf.1.continuous hae z))
      (Real.rpow_nonneg (radius_nonneg _) _)

/-- A physical-space L² bound with two independent near weights and
two unsymmetrized far terms. No norm of derivatives of f or e appears. -/
theorem commutator_dual (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (h : SmoothPeriodic a) (hf : SmoothPeriodic f) (he : SmoothPeriodic e)
    {p q : Field} (hp : SmoothPeriodic p) (hq : SmoothPeriodic q)
    {L : ℝ} (hL : 0 ≤ L)
    (hlocal : ∀ x z, radius z ≤ R →
      |a x - a (x-z)| ≤ L * radius z * (|p x| * |q (x-z)|)) :
    ‖∫ x in cell, f x • commutator α a e x‖ ≤ |coefficient α| *
      (nearMass α R * (L * (cellL2 (p*f) * cellL2 (q*e))) +
       farMass α R * (cellL2 (a*f) * cellL2 e + cellL2 f * cellL2 (a*e))) := by
  obtain ⟨hi₁,h₁⟩ := near_pairing hb hR h hf he hp hq hL hlocal
  obtain ⟨hi₂,h₂⟩ := far_pairing ha hR h hf he
  have heq (x : Point) : f x • commutator α a e x = coefficient α •
      ((∫ z in core R, paired α a f e z x) + ∫ z in exterior R, paired α a f e z x) := by
    have hs := integral_add_compl (core_measurable R) (commutatorKernel_integrable ha hb h he x)
    rw [compl_core] at hs
    simp only [paired, integral_smul, ← smul_add, hs, commutator_integral ha hb h he]
    rw [smul_comm]
  simp_rw [heq]
  rw [integral_smul, integral_add hi₁ hi₂, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _)

/-! ## The scaled L∞ and quadratic estimates for one derivative -/

theorem norm_le_radius (z : Point) : ‖z‖ ≤ radius z := by
  obtain ⟨w, rfl⟩ := Complex.measurableEquivRealProd.surjective z
  change ‖coord w‖ ≤ radius (coord w)
  rw [radius_coord, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem lipschitz_of_fderiv {L : ℝ} (h : SmoothPeriodic a) (hL : 0 ≤ L)
    (hd : ∀ x, ‖fderiv ℝ a x‖ ≤ L) (x z : Point) :
    |a x - a (x-z)| ≤ L * radius z := by
  have ht := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => h.1.differentiable (by simp) y) (fun y _ => hd y) (mem_univ (x-z)) (mem_univ x)
  rw [Real.norm_eq_abs, sub_sub_cancel] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (norm_le_radius z) hL)

variable {A : ℝ}

theorem fderiv_scale (hR : 0 < R) (hA : 0 ≤ A)
    (h₁ : ∀ x, R * |fderiv ℝ f x (1,0)| ≤ A) (h₂ : ∀ x, R * |fderiv ℝ f x (0,1)| ≤ A)
    (x : Point) : ‖fderiv ℝ f x‖ ≤ 2 * A / R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [EnergyUnique.gradient_components]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs (fderiv ℝ f x (1,0)),
    Real.norm_eq_abs (fderiv ℝ f x (0,1))]
  exact (add_le_add
    (mul_le_mul (norm_fst_le z) ((le_div_iff₀' hR).mpr (h₁ x)) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le z) ((le_div_iff₀' hR).mpr (h₂ x)) (abs_nonneg _)
      (norm_nonneg _))).trans_eq (by ring)

private theorem one_smooth : SmoothPeriodic (1 : Field) :=
  ⟨contDiff_const, fun _ _ => rfl⟩

theorem velocity_linf_scale (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hf : SmoothPeriodic f) (h₀ : ∀ x, |f x| ≤ A)
    (h₁ : ∀ x, R * |fderiv ℝ f x (1,0)| ≤ A) (h₂ : ∀ x, R * |fderiv ℝ f x (0,1)| ≤ A)
    (x : Point) :
    ‖velocity α f x‖ ≤ 12 / (α * (α - 1)) * A * R ^ (1 - α) := by
  have hA := (abs_nonneg _).trans (h₀ 0)
  have heq : commutator α f 1 x = -velocity α f x := by
    have hker (z : Point) : commutatorKernel α f 1 x z = -compensated α f x z := by
      simp only [commutatorKernel, Pi.one_apply, mul_one, compensated, ← neg_smul, neg_sub]
    rw [commutator_integral ha hb hf one_smooth,
      velocity_eq_integral ha hb hf (velocity_smooth hb.le hf).continuous (velocity_periodic _ _)
        (velocity_law hb.le hf)]
    simp_rw [hker, integral_neg, smul_neg]
  have ht := commutator_scale ha hb hR hf one_smooth x (A := 2*A) (B := 1)
    (by positivity) zero_le_one (fun z _ =>
      lipschitz_of_fderiv hf (by positivity) (fderiv_scale hR hA h₁ h₂) x z)
    (fun z _ => (abs_sub _ _).trans ((add_le_add (h₀ x) (h₀ (x-z))).trans_eq (two_mul A).symm))
    (fun _ => le_of_eq (abs_of_pos zero_lt_one))
  rw [heq, norm_neg] at ht
  exact ht.trans_eq (by ring)

theorem cellL2_mul_le (h : SmoothPeriodic a) (hf : SmoothPeriodic f)
    (h₀ : ∀ x, |a x| ≤ A) :
    cellL2 (a*f) ≤ A * cellL2 f := by
  have hA := (abs_nonneg _).trans (h₀ 0)
  have hn : 0 ≤ ∫ x in cell, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold cellL2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hn, ← integral_const_mul]
  refine integral_mono
    (((h.1.continuous.mul hf.1.continuous).pow 2).continuousOn.integrableOn_compact
      Gradient.cell_compact)
    ((continuous_const.mul (hf.1.continuous.pow 2)).continuousOn.integrableOn_compact
      Gradient.cell_compact) ?_
  intro x
  change (a x * f x)^2 ≤ A^2 * f x ^ 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h₀ x).trans (le_abs_self _))) (sq_nonneg _)

/-- Skew symmetry prevents a derivative of f from entering this estimate. -/
theorem velocity_skew_scale (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (h : SmoothPeriodic a) (hf : SmoothPeriodic f) (h₀ : ∀ x, |a x| ≤ A)
    (h₁ : ∀ x, R * |fderiv ℝ a x (1,0)| ≤ A) (h₂ : ∀ x, R * |fderiv ℝ a x (0,1)| ≤ A) :
    ‖∫ x in cell, (a x * f x) • velocity α f x‖ ≤
      6 / (α * (α - 1)) * A * R ^ (1 - α) * (∫ x in cell, f x ^ 2) := by
  have hA := (abs_nonneg _).trans (h₀ 0)
  have hc := commutator_dual ha hb hR h hf hf one_smooth one_smooth
    (L := 2*A/R) (by positivity) (by
      intro x z _
      simp only [Pi.one_apply, abs_one, mul_one]
      exact lipschitz_of_fderiv h (by positivity) (fderiv_scale hR hA h₁ h₂) x z)
  rw [pairing_commutator hb.le h hf, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    one_mul] at hc
  have ht := cellL2_mul_le h hf h₀
  have hf₀ := cellL2_nonneg f
  have hm := mul_le_mul_of_nonneg_left (normalized_mass ha hb hR)
    (show 0 ≤ 2 * A * (cellL2 f * cellL2 f) by positivity)
  refine le_of_mul_le_mul_left (hc.trans ?_) (by norm_num : (0 : ℝ) < 2)
  have hfar := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right ht hf₀) (mul_le_mul_of_nonneg_left ht hf₀))
    (farMass_pos ha hR).le
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfar) (abs_nonneg _)).trans ?_
  rw [← cellL2_mul_self]
  exact le_trans (le_of_eq (by ring)) (hm.trans_eq (by ring))

/-! ## A local energy estimate with a separated far term -/

/-- The larger mask is one throughout the closed R-neighborhood
of the nonzero set of the smaller mask, measured on the lift. -/
def Nested (R : ℝ) (χ η : Field) : Prop :=
  ∀ x z, χ x ≠ 0 → radius z ≤ R → η (x-z) = 1

def slopeWeight (χ W : Field) (v : Point) : Field :=
  fun x => χ x ^ 2 * fderiv ℝ W x v

variable {χ η : Field}

private theorem slopeWeight_smooth (hχ : SmoothPeriodic χ) (hW : SmoothPeriodic W)
    (v : Point) : SmoothPeriodic (slopeWeight χ W v) :=
  smooth_mul ⟨hχ.1.pow 2, fun x k => congrArg (fun r : ℝ => r^2) (hχ.2 x k)⟩ (Decay.smooth_periodic_deriv hW v)

private theorem nested_difference (hR : 0 < R) (hn : Nested R χ η) (h : SmoothPeriodic a)
    (hs : ∀ x, χ x = 0 → a x = 0) {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ x, ‖fderiv ℝ a x‖ ≤ L) (x z : Point) (hz : radius z ≤ R) :
    |a x - a (x-z)| ≤ L * radius z * (|η x| * |η (x-z)|) := by
  have hone (y : Point) (hy : χ y ≠ 0) : η y = 1 := by
    simpa using hn y 0 hy (by simpa [radius, sqLen] using hR.le)
  by_cases hx : χ x = 0
  · by_cases hy : χ (x-z) = 0
    · rw [hs x hx, hs (x-z) hy, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg hL (radius_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have he : η x = 1 := by
      simpa using hn (x-z) (-z) hy (by rw [radius_neg]; exact hz)
    rw [he, hone _ hy, abs_one, one_mul, mul_one]
    exact lipschitz_of_fderiv h hL hd x z
  rw [hone x hx, hn x z hx hz, abs_one, one_mul, mul_one]
  exact lipschitz_of_fderiv h hL hd x z

/-- The outer part requires one global L² factor. The inner part contains
only the L² mass under the larger cutoff and first derivatives of a. -/
theorem nested_pairing (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hn : Nested R χ η) (hη : SmoothPeriodic η) (h : SmoothPeriodic a) (he : SmoothPeriodic e)
    (hs : ∀ x, χ x = 0 → a x = 0) {L : ℝ} (hd : ∀ x, ‖fderiv ℝ a x‖ ≤ L) :
    ‖∫ x in cell, e x • commutator α a e x‖ ≤ |coefficient α| *
      (nearMass α R * L * (∫ x in cell, (η x * e x) ^ 2) +
        2 * farMass α R * cellL2 (a*e) * cellL2 e) := by
  have hL := (norm_nonneg _).trans (hd 0)
  have hpair := commutator_dual ha hb hR h he he hη hη hL (nested_difference hR hn h hs hL hd)
  rw [cellL2_mul_self] at hpair
  simp only [Pi.mul_apply] at hpair
  exact hpair.trans_eq (by ring)

/-- The real-space weighted quadratic form for the specified velocity.
The local constants control derivatives of χ²∂ᵢW. No third derivative
of W or differentiated error enters either bound. -/
theorem nested_drift (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hn : Nested R χ η) (hχ : SmoothPeriodic χ) (hη : SmoothPeriodic η)
    (he : SmoothPeriodic e) (hW : SmoothPeriodic W)
    {u : Point → Point} (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α e u)
    {L₁ L₂ : ℝ}
    (h₁ : ∀ x, ‖fderiv ℝ (slopeWeight χ W (1,0)) x‖ ≤ L₁)
    (h₂ : ∀ x, ‖fderiv ℝ (slopeWeight χ W (0,1)) x‖ ≤ L₂) :
    |∫ x in cell, 2 * χ x ^ 2 * e x * fderiv ℝ W x (u x)| ≤ |coefficient α| *
      (nearMass α R * (L₁ + L₂) * (∫ x in cell, (η x * e x) ^ 2) +
       2 * farMass α R *
         (cellL2 (slopeWeight χ W (1,0) * e) + cellL2 (slopeWeight χ W (0,1) * e)) * cellL2 e) := by
  have hs (v x : Point) (hx : χ x = 0) : slopeWeight χ W v x = 0 := by
    simp [slopeWeight, hx]
  have hχ₂ : SmoothPeriodic (fun x => χ x ^ 2) :=
    ⟨hχ.1.pow 2, fun x k => congrArg (fun r : ℝ => r^2) (hχ.2 x k)⟩
  have hx := nested_pairing ha hb hR hn hη (slopeWeight_smooth hχ hW (1,0)) he (hs _) h₁
  have hy := nested_pairing ha hb hR hn hη (slopeWeight_smooth hχ hW (0,1)) he (hs _) h₂
  rw [weighted_cancellation hb.le hχ₂ he hW hc hp hl]
  refine (abs_add_le _ _).trans ?_
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact (add_le_add ((norm_fst_le _).trans hx) ((norm_snd_le _).trans hy)).trans_eq (by ring)

end GsqgSingular.PV

/-!
## Odd convolutions at a moving scale

A single first moment, truncated at the physical scale R, gives the
three estimates and commutation with all spatial derivatives used in
the strip energy estimate. The kernel may have a nonspherical cutoff
and need not be integrable at zero.
-/

namespace GsqgSingular.PV.Convolution
open Synthesis GlobalEnergy

variable {R C A α : ℝ} {K f a : Field}

def modulus (R : ℝ) (z : Point) : ℝ := min (radius z / R) 1
def envelope (R : ℝ) (K : Field) (z : Point) := |K z| * modulus R z

/-- A kernel assumption independent of the transported scalar. -/
structure Bound (K : Field) (R C : ℝ) : Prop where
  measurable : Measurable K
  odd : ∀ z, K (-z) = -K z
  integrable : Integrable (envelope R K)
  mass : (∫ z, envelope R K z) ≤ C

def action (K f : Field) (x : Point) :=
  ∫ z : Point, K z * (f (x-z) - f x)

def atom (K : Field) (k : Mode) (z : Point) : ℂ :=
  (K z : ℂ) * (Shift.phase k z - 1)

def multiplier (K : Field) (k : Mode) : ℂ := ∫ z : Point, atom K k z

theorem envelope_nonneg (hR : 0 < R) (K : Field) (z : Point) :
    0 ≤ envelope R K z :=
  mul_nonneg (abs_nonneg _) (le_min (div_nonneg (radius_nonneg _) hR.le) zero_le_one)

theorem Bound.nonneg (hK : Bound K R C) (hR : 0 < R) : 0 ≤ C :=
  (integral_nonneg (envelope_nonneg hR K)).trans hK.mass

private theorem phase_le (hR : 0 < R) (k : Mode) (z : Point) :
    ‖Shift.phase k z - 1‖ ≤ (2 + R * PV.size (vec k)) * modulus R z := by
  have hs := size_nonneg (vec k)
  have hr := radius_nonneg z
  rcases le_total (radius z / R) 1 with h | h
  · rw [modulus, min_eq_left h, add_mul]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_comm R, mul_assoc, mul_div_cancel₀ _ hR.ne']
    obtain ⟨w,rfl⟩ := Complex.measurableEquivRealProd.surjective z
    change ‖Shift.phase k (coord w) - 1‖ ≤ PV.size (vec k) * radius (coord w)
    rw [radius_coord]
    have he : Shift.phase k (coord w) =
        Complex.exp (Complex.I * ↑(-PV.pair (vec k) w)) := by
      simp [Shift.phase, PV.pair, coord, vec]
      congr 1
      ring
    rw [he]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_neg]
    exact pair_bound (vec k) w
  · rw [modulus, min_eq_right h, mul_one]
    refine (norm_sub_le _ _).trans ?_
    have hv : Shift.phase k z = basis (-k) z := by rw [basis_eq, neg_neg]
    rw [hv, basis_norm, norm_one]
    linarith [mul_nonneg hR.le hs]

private theorem atom_bound (hR : 0 < R) (K : Field) (k : Mode) (z : Point) :
    ‖atom K k z‖ ≤ (2 + R * PV.size (vec k)) * envelope R K z := by
  rw [atom, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (phase_le hR k z) (abs_nonneg _)).trans_eq
    (by unfold envelope; ring)

theorem atom_integrable (hR : 0 < R) (hK : Bound K R C) (k : Mode) :
    Integrable (atom K k) := by
  have hm : Measurable (atom K k) :=
    (Complex.continuous_ofReal.measurable.comp hK.measurable).mul
      ((Shift.continuous_phase k).measurable.sub measurable_const)
  exact (hK.integrable.const_mul _).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (atom_bound hR K k))

theorem multiplier_bound (hR : 0 < R) (hK : Bound K R C) (k : Mode) :
    ‖multiplier K k‖ ≤ (2 + R * PV.size (vec k)) * C := by
  have h := norm_integral_le_of_norm_le (hK.integrable.const_mul _)
    (Eventually.of_forall (atom_bound hR K k))
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hK.mass
    (add_nonneg zero_le_two (mul_nonneg hR.le (size_nonneg _))))

private theorem freq_bound (hR : 0 < R) (k : Mode) :
    2 + R * PV.size (vec k) ≤ (2 + R) * Decay.weight k := by
  have he : Decay.weight k = 1 + PV.size (vec k) := by
    simp [PV.size, vec, Decay.weight, add_assoc]
  rw [he]
  linarith [size_nonneg (vec k)]

theorem multiplier_conj (K : Field) (k : Mode) :
    conj (multiplier K k) = multiplier K (-k) := by
  rw [multiplier, multiplier, ← integral_conj]
  congr 1
  funext z
  have he : conj (Shift.phase k z) = Shift.phase (-k) z := by
    simpa only [basis_eq, neg_neg] using conj_basis (-k) z
  simp only [atom, map_mul, Complex.conj_ofReal, map_sub, he, map_one]

theorem multiplier_skew (hK : Bound K R C) (k : Mode) :
    conj (multiplier K k) = -multiplier K k := by
  have he (z : Point) : atom K (-k) (-z) = -atom K k z := by
    have hp : Shift.phase (-k) (-z) = Shift.phase k z := by simp [Shift.phase]
    rw [atom, atom, hp, hK.odd, Complex.ofReal_neg, neg_mul]
  rw [multiplier_conj, multiplier, multiplier,
    ← Complex.volume_preserving_equiv_real_prod.integral_comp',
    ← Complex.volume_preserving_equiv_real_prod.integral_comp' (atom K k)]
  change (∫ z : ℂ, atom K (-k) (coord z)) = -(∫ z : ℂ, atom K k (coord z))
  have hn (z : ℂ) : coord (-z) = -coord z := rfl
  rw [← integral_neg_eq_self (fun z : ℂ => atom K (-k) (coord z)) volume]
  simp_rw [hn, he, integral_neg]

def spectrum (K f : Field) (k : Mode) : ℂ := multiplier K k * fourier f k

theorem symmetric (K f : Field) : Symmetric (spectrum K f) := by
  intro k
  rw [spectrum, spectrum, map_mul, multiplier_conj, fourier_symmetric f k]

theorem moments_spectrum (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) :
    Moments (spectrum K f) := by
  intro n
  have hs := (moments hf (n+1)).mul_left ((2+R)*C)
  refine hs.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (weight_pos k).le _)
    (norm_nonneg _)) ?_
  intro k
  simp only [spectrum, norm_mul]
  have hm := (multiplier_bound hR hK k).trans
    (mul_le_mul_of_nonneg_right (freq_bound hR k) (hK.nonneg hR))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    (pow_nonneg (weight_pos k).le n)).trans_eq ?_
  rw [pow_succ]
  unfold weight
  ring

private def term (K f : Field) (x : Point) (k : Mode) (z : Point) :=
  fourier f k * basis k x * atom K k z

private theorem term_bound (hR : 0 < R) (K f : Field) (x : Point) (k : Mode) (z : Point) :
    ‖term K f x k z‖ ≤ (2+R) * (Decay.weight k * ‖fourier f k‖) * envelope R K z := by
  rw [term, norm_mul, norm_mul, basis_norm, mul_one]
  have ht := (atom_bound hR K k z).trans
    (mul_le_mul_of_nonneg_right (freq_bound hR k) (envelope_nonneg hR K z))
  exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (by ring)

private theorem term_hasSum (hf : SmoothPeriodic f) (K : Field) (x z : Point) :
    HasSum (fun k => term K f x k z) (↑(K z * (f (x-z) - f x)) : ℂ) := by
  rw [Complex.ofReal_mul]
  refine ((difference_hasSum hf x z).mul_left (K z : ℂ)).congr_fun ?_
  intro k
  unfold term atom
  ring

theorem action_integrable (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) (x : Point) :
    Integrable (fun z => K z * (f (x-z) - f x)) := by
  have hm : Measurable (fun z => K z * (f (x-z) - f x)) :=
    hK.measurable.mul ((hf.1.continuous.comp
      (continuous_const.sub continuous_id)).measurable.sub measurable_const)
  refine (hK.integrable.const_mul ((2+R) * firstMoment f)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [← Complex.norm_real]
  exact (term_hasSum hf K x z).norm_le_of_bounded
    (((firstMoment_hasSum hf).mul_left (2+R)).mul_right (envelope R K z))
      (fun k => term_bound hR K f x k z)

theorem action_eq_series (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) :
    action K f = realSeries (spectrum K f) := by
  funext x
  have hi (k : Mode) : Integrable (term K f x k) :=
    (atom_integrable hR hK k).const_mul _
  have hs : Summable fun k => ∫ z, ‖term K f x k z‖ := by
    refine (((firstMoment_hasSum hf).summable.mul_left (2+R)).mul_right
      (∫ z, envelope R K z)).of_nonneg_of_le
      (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    rw [← integral_const_mul]
    exact integral_mono (hi k).norm (hK.integrable.const_mul _) (term_bound hR K f x k)
  have he (z : Point) := (term_hasSum hf K x z).tsum_eq
  apply Complex.ofReal_injective
  rw [realSeries_eq (symmetric K f), action, ← integral_complex_ofReal]
  simp_rw [← he, ← integral_tsum_of_summable_integral_norm hi hs]
  unfold series
  refine tsum_congr fun k => ?_
  unfold term spectrum multiplier
  rw [integral_const_mul]
  ring

theorem regular (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) :
    SmoothPeriodic (action K f) := by
  rw [action_eq_series hR hK hf]
  exact ⟨realSeries_smooth (moments_spectrum hR hK hf), realSeries_periodic _⟩

theorem action_fourier (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) (k : Mode) :
    fourier (action K f) k = multiplier K k * fourier f k := by
  rw [action_eq_series hR hK hf, Synthesis.coefficient (symmetric K f)
    (moments_spectrum hR hK hf).summable]
  rfl

theorem step_fourier (hf : SmoothPeriodic f) (R : ℝ) (i : Bool) (k : Mode) :
    fourier (step R i f) k = Complex.I * (R : ℂ) *
      (if i then (k.2 : ℂ) else (k.1 : ℂ)) * fourier f k := by
  unfold step
  rw [Parseval.directional (hf.1.of_le (by simp)) hf.2]
  cases i <;> simp [axis] <;> ring_nf <;> simp

theorem commute (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) (i : Bool) :
    step R i (action K f) = action K (step R i f) := by
  have h₁ := step_reg (regular hR hK hf) R i
  have h₂ := regular hR hK (step_reg hf R i)
  refine FourierUnique.fourier_injective h₁.1.continuous h₂.1.continuous h₁.2 h₂.2 ?_
  intro k
  rw [step_fourier (regular hR hK hf), action_fourier hR hK hf,
    action_fourier hR hK (step_reg hf R i), step_fourier hf]
  ring

/-! ### The scale-sensitive bounds -/

private theorem scaled_difference (hR : 0 < R) (hf : SmoothPeriodic f) (hA : 0 ≤ A)
    (h₀ : ∀ x, |f x| ≤ A) (h₁ : ∀ i x, |step R i f x| ≤ A) (x z : Point) :
    |f (x-z) - f x| ≤ (2*A) * modulus R z := by
  rcases le_total (radius z / R) 1 with hz | hz
  · rw [modulus, min_eq_left hz, abs_sub_comm]
    have hx (y : Point) : R * |fderiv ℝ f y (1,0)| ≤ A := by
      simpa only [step_apply, axis, abs_mul, abs_of_pos hR] using h₁ false y
    have hy (y : Point) : R * |fderiv ℝ f y (0,1)| ≤ A := by
      simpa only [step_apply, axis, abs_mul, abs_of_pos hR] using h₁ true y
    exact (lipschitz_of_fderiv hf (by positivity)
      (fderiv_scale hR hA hx hy) x z).trans_eq (by ring)
  · rw [modulus, min_eq_right hz, mul_one, two_mul]
    exact (abs_sub _ _).trans (add_le_add (h₀ _) (h₀ _))

theorem linf (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) (hA : 0 ≤ A)
    (h₀ : ∀ x, |f x| ≤ A) (h₁ : ∀ i x, |step R i f x| ≤ A) (x : Point) :
    |action K f x| ≤ 2 * C * A := by
  rw [action, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hK.integrable.const_mul (2*A))
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (scaled_difference hR hf hA h₀ h₁ x z)
      (abs_nonneg _)).trans_eq (by unfold envelope; ring)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hK.mass (by positivity : 0 ≤ 2*A)).trans_eq (by ring)

private theorem square_real (u v w : ℝ) :
    (2*u + (v+w)) ^ 2 ≤ 4 * (2*u^2 + v^2 + w^2) := by
  linarith [sq_nonneg (u-v), sq_nonneg (u-w), sq_nonneg (v-w)]

private theorem mode_sq_le (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) (k : Mode) :
    ‖fourier (action K f) k‖ ^ 2 ≤ 4 * C^2 *
      (2 * ‖fourier f k‖^2 + ‖fourier (step R false f) k‖^2 +
        ‖fourier (step R true f) k‖^2) := by
  have hm : ‖fourier (action K f) k‖ ≤ C *
      (2 * ‖fourier f k‖ + (‖fourier (step R false f) k‖ + ‖fourier (step R true f) k‖)) := by
    rw [action_fourier hR hK hf, norm_mul]
    refine (mul_le_mul_of_nonneg_right (multiplier_bound hR hK k) (norm_nonneg _)).trans_eq ?_
    simp [step_fourier hf, PV.size, vec, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
    ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans ?_
  rw [mul_pow, mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (square_real _ _ _) (sq_nonneg _)

theorem l2_le (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) (hA : 0 ≤ A)
    (h₀ : l2 f ≤ A) (h₁ : ∀ i, l2 (step R i f) ≤ A) :
    l2 (action K f) ≤ 4 * C * A := by
  have hC := hK.nonneg hR
  have h := hasSum_le (mode_sq_le hR hK hf)
    (Parseval.parseval (regular hR hK hf).1.continuous)
    (((((Parseval.parseval hf.1.continuous).mul_left 2).add
      (Parseval.parseval (step_reg hf R false).1.continuous)).add
      (Parseval.parseval (step_reg hf R true).1.continuous)).mul_left (4 * C^2))
  have hs : l2 (action K f) ^ 2 ≤ 4 * C^2 *
      (2 * l2 f ^ 2 + l2 (step R false f) ^ 2 + l2 (step R true f) ^ 2) := by
    apply le_of_mul_le_mul_left _ (show 0 < ((2 * π)^2)⁻¹ by positivity)
    simp only [l2_sq, LocalComparison.mass]
    exact h.trans_eq (by ring)
  refine (sq_le_sq₀ (l2_nonneg _) (by positivity : 0 ≤ 4 * C * A)).mp (hs.trans ?_)
  have hp {g : Field} (hg : l2 g ≤ A) := pow_le_pow_left₀ (l2_nonneg g) hg 2
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hp h₀) zero_le_two) (hp (h₁ false)))
      (hp (h₁ true))) (by positivity : 0 ≤ 4 * C^2)).trans_eq (by ring)

theorem skew (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) (ha : SmoothPeriodic a) :
    (∫ x in cell, f x * action K a x) = -(∫ x in cell, action K f x * a x) := by
  apply mul_left_cancel₀ (show ((2 * π)^2)⁻¹ ≠ (0 : ℝ) by positivity)
  rw [mul_neg]
  apply (Parseval.bilinear hf.1.continuous (regular hR hK ha).1.continuous).unique
  apply (Parseval.bilinear (regular hR hK hf).1.continuous ha.1.continuous).neg.congr_fun
  intro k
  rw [action_fourier hR hK hf, action_fourier hR hK ha, ← Complex.neg_re, map_mul,
    multiplier_skew hK]
  congr 1
  ring

private def quadratic (K f a : Field) (z x : Point) :=
  f x * (K z * ((a x - a (x-z)) * f (x-z)))

private theorem quadratic_identity (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f)
    (ha : SmoothPeriodic a) :
    (∫ x in cell, ∫ z, quadratic K f a z x) = 2 * GlobalEnergy.pair f (action K f * a) := by
  have haf := mul_reg ha hf
  have he (x : Point) : (∫ z, quadratic K f a z x) =
      f x * (a x * action K f x - action K (a*f) x) := by
    rw [action, action, ← integral_const_mul (a x),
      ← integral_sub ((action_integrable hR hK hf x).const_mul _) (action_integrable hR hK haf x),
      ← integral_const_mul (f x)]
    congr 1
    funext z
    simp only [quadratic, Pi.mul_apply]
    ring
  have h₁ : IntegrableOn (fun x => f x * (action K f * a) x) cell :=
    (mul_reg hf (mul_reg (regular hR hK hf) ha)).1.continuous.continuousOn.integrableOn_compact
      Gradient.cell_compact
  have h₂ : IntegrableOn (fun x => f x * action K (a*f) x) cell :=
    (mul_reg hf (regular hR hK haf)).1.continuous.continuousOn.integrableOn_compact
      Gradient.cell_compact
  have hg : (∫ x in cell, ∫ z, quadratic K f a z x) =
      GlobalEnergy.pair f (action K f * a) - (∫ x in cell, f x * action K (a*f) x) := by
    rw [GlobalEnergy.pair, ← integral_sub h₁ h₂]
    congr 1
    funext x
    rw [he]
    simp only [Pi.mul_apply]
    ring
  rw [hg, skew hR hK hf haf, sub_neg_eq_add, two_mul, GlobalEnergy.pair]
  congr 2
  funext x
  simp only [Pi.mul_apply]
  ring

private theorem quadratic_bound (hR : 0 < R) (K : Field) (hf : SmoothPeriodic f)
    (ha : SmoothPeriodic a) (hA : 0 ≤ A)
    (h₀ : ∀ x, |a x| ≤ A) (h₁ : ∀ i x, |step R i a x| ≤ A) (z : Point) :
    (∫ x in cell, ‖quadratic K f a z x‖) ≤
      envelope R K z * (2 * A * LocalComparison.mass f) := by
  have ht : Continuous (fun x : Point => x-z) := continuous_id.sub continuous_const
  have hF : Continuous (quadratic K f a z) := hf.1.continuous.mul
    (continuous_const.mul ((ha.1.continuous.sub (ha.1.continuous.comp ht)).mul
      (hf.1.continuous.comp ht)))
  have hG : Continuous (fun x => (envelope R K z * (2*A)) * (|f x| * |f (x-z)|)) :=
    continuous_const.mul (hf.1.continuous.abs.mul (hf.1.continuous.comp ht).abs)
  have hp (x : Point) : ‖quadratic K f a z x‖ ≤
      (envelope R K z * (2*A)) * (|f x| * |f (x-z)|) := by
    simp only [quadratic, Real.norm_eq_abs, abs_mul, abs_sub_comm (a x) (a (x-z))]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (scaled_difference hR ha hA h₀ h₁ x z) (abs_nonneg _))
      (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
    unfold envelope
    ring
  refine (integral_mono (hF.norm.continuousOn.integrableOn_compact Gradient.cell_compact)
    (hG.continuousOn.integrableOn_compact Gradient.cell_compact) hp).trans ?_
  rw [integral_const_mul, ← mul_assoc _ _ (LocalComparison.mass f)]
  have hh := translated_cauchy hf.1.continuous hf z
  rw [cellL2_mul_self] at hh
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg (envelope_nonneg hR K z) (by positivity))

theorem diagonal (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f)
    (ha : SmoothPeriodic a) (hA : 0 ≤ A)
    (h₀ : ∀ x, |a x| ≤ A) (h₁ : ∀ i x, |step R i a x| ≤ A) :
    |GlobalEnergy.pair f (action K f * a)| ≤ C * A * LocalComparison.mass f := by
  let F := quadratic K f a
  let μ := volume.restrict cell
  have hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ) := by
    have ht : Continuous (fun p : Point × Point => p.2 - p.1) :=
      continuous_snd.sub continuous_fst
    exact ((hf.1.continuous.comp continuous_snd).measurable.mul
      ((hK.measurable.comp measurable_fst).mul
        (((ha.1.continuous.comp continuous_snd).sub (ha.1.continuous.comp ht)).mul
          (hf.1.continuous.comp ht)).measurable)).aestronglyMeasurable
  have hi (z : Point) : Integrable (F z) μ := by
    have ht : Continuous (fun x : Point => x-z) := continuous_id.sub continuous_const
    exact (hf.1.continuous.mul
      (continuous_const.mul ((ha.1.continuous.sub (ha.1.continuous.comp ht)).mul
        (hf.1.continuous.comp ht)))).continuousOn.integrableOn_compact Gradient.cell_compact
  have hb := quadratic_bound hR K hf ha hA h₀ h₁
  have hM := hK.integrable.mul_const (2 * A * LocalComparison.mass f)
  have hj : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall hi,
      hM.mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards with z
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hb z
  have hq : ‖∫ x in cell, ∫ z, quadratic K f a z x‖ ≤
      (∫ z, envelope R K z) * (2 * A * LocalComparison.mass f) := by
    change ‖∫ x, ∫ z, F z x ∂volume ∂μ‖ ≤ _
    rw [← integral_integral_swap hj, ← integral_mul_const]
    exact norm_integral_le_of_norm_le hM (Eventually.of_forall fun z =>
      (norm_integral_le_integral_norm _).trans (hb z))
  rw [quadratic_identity hR hK hf ha, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two] at hq
  refine le_of_mul_le_mul_left (hq.trans ?_) zero_lt_two
  exact (mul_le_mul_of_nonneg_right hK.mass (mul_nonneg (by positivity)
    (LocalComparison.mass_nonneg f))).trans_eq (by ring)

theorem operator (hR : 0 < R) (hK : Bound K R C) :
    GlobalEnergy.Operator R (4*C) (action K) where
  reg := fun hf => regular hR hK hf
  commute := fun hf i => commute hR hK hf i
  bounded := by
    intro f A hf hA h₀ h₁ x
    have hC := hK.nonneg hR
    exact (linf hR hK hf hA h₀ h₁ x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hC) hA)
  square := fun hf hA h₀ h₁ => l2_le hR hK hf hA h₀ h₁
  diagonal := by
    intro f a A hf ha hA h₀ h₁
    have hC := hK.nonneg hR
    refine (diagonal hR hK hf ha hA h₀ h₁).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA)
      (LocalComparison.mass_nonneg _)

/-! ### Odd kernels arising from localized potentials -/

private theorem radius_power (ha : 1 < α) (z : Point) :
    radius z ^ (-1 - α) * radius z = radius z ^ (-α) := by
  rcases (radius_nonneg z).eq_or_lt with h | h
  · rw [← h, mul_zero, Real.zero_rpow (by linarith : -α ≠ 0)]
  rw [← Real.rpow_add_one h.ne', show -1 - α + 1 = -α by ring]

theorem of_power_bound (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hm : Measurable K) (ho : ∀ z, K (-z) = -K z)
    (hs : ∀ z, |K z| ≤ A * radius z ^ (-1 - α)) :
    Bound K R (A * (nearMass α R / R + farMass α R)) := by
  have hm' : Measurable (envelope R K) :=
    (continuous_abs.measurable.comp hm).mul ((radius_continuous.measurable.div_const R).min measurable_const)
  have hi : Integrable (fun z => A / R * radius z ^ (-α)) (volume.restrict (core R)) :=
    Integrable.const_mul (near_integrable hb hR) _
  have hj : Integrable (fun z => A * radius z ^ (-1 - α)) (volume.restrict (exterior R)) :=
    Integrable.const_mul (far_integrable ha hR) _
  have hnear : ∀ᵐ z ∂volume.restrict (core R),
      ‖envelope R K z‖ ≤ A / R * radius z ^ (-α) := by
    filter_upwards [ae_restrict_mem (core_measurable R)] with z hz
    rw [Real.norm_of_nonneg (envelope_nonneg hR K z), envelope, modulus,
      min_eq_left (div_le_one_of_le₀ (show radius z ≤ R from hz) hR.le)]
    refine (mul_le_mul_of_nonneg_right (hs z)
      (div_nonneg (radius_nonneg _) hR.le)).trans_eq ?_
    rw [← radius_power ha]
    ring
  have hfar : ∀ᵐ z ∂volume.restrict (exterior R),
      ‖envelope R K z‖ ≤ A * radius z ^ (-1 - α) := by
    filter_upwards [ae_restrict_mem (exterior_measurable R)] with z hz
    rw [Real.norm_of_nonneg (envelope_nonneg hR K z), envelope, modulus,
      min_eq_right ((one_le_div hR).mpr (show R < radius z from hz).le), mul_one]
    exact hs z
  have hi₁ : IntegrableOn (envelope R K) (core R) := hi.mono' hm'.aestronglyMeasurable hnear
  have hi₂ : IntegrableOn (envelope R K) (exterior R) := hj.mono' hm'.aestronglyMeasurable hfar
  have hi₀ := hi₁.union hi₂
  rw [← compl_core, union_compl_self, integrableOn_univ] at hi₀
  refine ⟨hm,ho,hi₀,?_⟩
  have hsplit := integral_add_compl (core_measurable R) hi₀
  rw [compl_core] at hsplit
  rw [← hsplit]
  refine (add_le_add ((le_abs_self _).trans (norm_integral_le_of_norm_le hi hnear))
    ((le_abs_self _).trans (norm_integral_le_of_norm_le hj hfar))).trans_eq ?_
  rw [integral_const_mul, integral_const_mul, near_integral hb hR, far_integral ha hR]
  ring

theorem of_scaled_power_bound (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hm : Measurable K) (ho : ∀ z, K (-z) = -K z) (hA : 0 ≤ A)
    (hs : ∀ z, |K z| ≤ (A * R ^ (α-1) * |PV.coefficient α|) * radius z ^ (-1 - α)) :
    Bound K R (A * (6 / (α * (α - 1)))) := by
  have hpow := Real.rpow_pos_of_pos hR (α-1)
  have hc := of_power_bound ha hb hR hm ho hs
  refine ⟨hm, ho, hc.integrable, hc.mass.trans ?_⟩
  rw [mul_assoc (A * R ^ (α-1))]
  refine (mul_le_mul_of_nonneg_left (normalized_mass ha hb hR)
    (mul_nonneg hA hpow.le)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add hR, show α-1+(1-α) = 0 by ring,
    Real.rpow_zero, mul_one]

variable {χ : Field} {B : ℝ}

/-- The radial potential before cutoff. Its sign is positive away from
the origin with the Fourier normalization of the periodic velocity. -/
def green (α : ℝ) (z : Point) := -(PV.coefficient α / α) * sqLen z ^ (-α / 2)

def localized (α : ℝ) (χ : Field) (z : Point) : Point :=
  χ z • kernel α z - (radius z ^ (-α) / α) • rotatedGradient χ z

/-- False selects the first coordinate and true the second. -/
def component (i : Bool) (z : Point) := if i then z.2 else z.1

def scaled (α R : ℝ) (χ : Field) (i : Bool) (z : Point) :=
  R ^ (α-1) * PV.coefficient α * component i (localized α χ z)

private theorem radius_sq (z : Point) : radius z ^ 2 = sqLen z :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem sqLen_pos {z : Point} (hz : z ≠ 0) : 0 < sqLen z := by
  rw [← radius_sq]
  exact sq_pos_of_pos ((norm_pos_iff.mpr hz).trans_le (norm_le_radius z))

private theorem sqLen_pow (z : Point) (b : ℝ) :
    sqLen z ^ b = radius z ^ (2*b) := by
  rw [← radius_sq, ← Real.rpow_natCast_mul (radius_nonneg _)]
  norm_num

theorem green_eq (α : ℝ) (z : Point) :
    green α z = -(PV.coefficient α / α) * radius z ^ (-α) := by
  rw [green, sqLen_pow, show 2 * (-α / 2) = -α by ring]

private theorem sqLen_deriv_at (z : Point) :
    HasFDerivAt sqLen ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h₁ : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h₂ : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  unfold sqLen
  simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using!
    (h₁.pow 2).add (h₂.pow 2)

theorem green_differentiable (α : ℝ) {z : Point} (hz : z ≠ 0) :
    DifferentiableAt ℝ (green α) z :=
  (((sqLen_deriv_at z).rpow_const (p := -α/2) (Or.inl (sqLen_pos hz).ne')).const_mul
    (-(PV.coefficient α / α))).differentiableAt

theorem green_deriv (ha : 1 < α) {z : Point} (hz : z ≠ 0) (v : Point) :
    fderiv ℝ (green α) z v =
      PV.coefficient α * radius z ^ (-2-α) * (z.1 * v.1 + z.2 * v.2) := by
  have h := ((sqLen_deriv_at z).rpow_const (p := -α/2) (Or.inl (sqLen_pos hz).ne')).const_mul
    (-(PV.coefficient α / α))
  change fderiv ℝ (fun x => -(PV.coefficient α / α) * sqLen x ^ (-α/2)) z v = _
  rw [h.fderiv, sqLen_pow, show 2 * (-α / 2 - 1) = -2 - α by ring]
  change -(PV.coefficient α / α) *
    ((-α / 2 * radius z ^ (-2-α)) * (2 * z.1 * v.1 + 2 * z.2 * v.2)) = _
  have h₀ := zero_lt_one.trans ha
  field_simp

/-- Product rule off the pole. The derivative of the cutoff is retained. -/
theorem localized_eq_gradient (ha : 1 < α) (hd : ContDiff ℝ 1 χ)
    {z : Point} (hz : z ≠ 0) :
    rotatedGradient (χ * green α) z = PV.coefficient α • localized α χ z := by
  have h := ((hd.differentiable (by simp) z).hasFDerivAt.mul (green_differentiable α hz).hasFDerivAt)
  have hv (v : Point) : fderiv ℝ (χ * green α) z v =
      χ z * fderiv ℝ (green α) z v + green α z * fderiv ℝ χ z v := by
    rw [h.fderiv]
    rfl
  rw [rotatedGradient, hv, hv, green_deriv ha hz, green_deriv ha hz, green_eq,
    localized, rotatedGradient, kernel]
  ext <;> simp <;> ring

private theorem rotatedGradient_odd (hd : ContDiff ℝ 1 χ) (he : ∀ z, χ (-z) = χ z)
    (z : Point) : rotatedGradient χ (-z) = -rotatedGradient χ z := by
  have hh : χ ∘ (fun y : Point => -y) = χ := funext he
  have ht := (hd.differentiable (by simp) (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
  change HasFDerivAt (χ ∘ fun y : Point => -y) _ z at ht
  rw [hh] at ht
  simp [rotatedGradient, ht.fderiv]

theorem scaled_odd (hd : ContDiff ℝ 1 χ) (he : ∀ z, χ (-z) = χ z) (α R : ℝ)
    (i : Bool) (z : Point) : scaled α R χ i (-z) = -scaled α R χ i z := by
  have ht : localized α χ (-z) = -localized α χ z := by
    rw [localized, localized, he, kernel_neg, radius_neg, rotatedGradient_odd hd he,
      smul_neg, smul_neg]
    abel
  rw [scaled, ht, scaled]
  cases i <;> simp [component]

theorem scaled_measurable (hd : ContDiff ℝ 1 χ) (α R : ℝ) (i : Bool) :
    Measurable (scaled α R χ i) := by
  have hv : Continuous (rotatedGradient χ) :=
    (FourierDeriv.derivative_continuous hd (0,1)).neg.prodMk
      (FourierDeriv.derivative_continuous hd (1,0))
  have hm : Measurable (localized α χ) :=
    (hd.continuous.measurable.smul (kernel_measurable α)).sub
      (((radius_continuous.measurable.pow_const _).div_const α).smul hv.measurable)
  cases i
  · exact measurable_const.mul hm.fst
  · exact measurable_const.mul hm.snd

private theorem component_le (i : Bool) (z : Point) : |component i z| ≤ ‖z‖ := by
  cases i
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_fst_le z)
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_snd_le z)

private theorem rotatedGradient_le (χ : Field) (z : Point) :
    ‖rotatedGradient χ z‖ ≤ ‖fderiv ℝ χ z‖ := by
  rw [rotatedGradient, Prod.norm_def, norm_neg]
  refine max_le ?_ ?_
  · simpa using (fderiv ℝ χ z).le_opNorm ((0,1) : Point)
  · simpa using (fderiv ℝ χ z).le_opNorm ((1,0) : Point)

theorem localized_bound (ha : 1 < α) (hb : ∀ z, |χ z| ≤ 1)
    (hD : ∀ z, radius z * ‖fderiv ℝ χ z‖ ≤ B) (z : Point) :
    ‖localized α χ z‖ ≤ (1+B) * radius z ^ (-1-α) := by
  have h₀ := zero_lt_one.trans ha
  have hr := radius_nonneg z
  have hrp := Real.rpow_nonneg hr (-1-α)
  have ht := Real.rpow_nonneg hr (-α)
  rw [localized, add_mul, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb z)).trans (norm_kernel α z)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht h₀.le)]
    refine (mul_le_mul (div_le_self ht ha.le) (rotatedGradient_le χ z)
      (norm_nonneg _) ht).trans ?_
    rw [← radius_power ha, mul_assoc, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hD z) hrp

theorem scaled_bound (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hd : ContDiff ℝ 1 χ) (he : ∀ z, χ (-z) = χ z) (hχ : ∀ z, |χ z| ≤ 1)
    (hD : ∀ z, radius z * ‖fderiv ℝ χ z‖ ≤ B) (i : Bool) :
    Bound (scaled α R χ i) R ((1+B) * (6 / (α * (α-1)))) := by
  have hB := (mul_nonneg (radius_nonneg 0) (norm_nonneg _)).trans (hD 0)
  refine of_scaled_power_bound ha hb hR (scaled_measurable hd α R i)
    (scaled_odd hd he α R i) (by positivity) ?_
  intro z
  rw [scaled, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _)]
  exact (mul_le_mul_of_nonneg_left ((component_le i _).trans (localized_bound ha hχ hD z))
    (mul_nonneg (Real.rpow_nonneg hR.le _) (abs_nonneg _))).trans_eq (by ring)

/-- This includes the derivative-of-cutoff term in the odd kernel, at
every orientation. The scale R of the energy is independent of the
support diameter of the cutoff. -/
theorem localized_operator (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hd : ContDiff ℝ 1 χ) (he : ∀ z, χ (-z) = χ z) (hχ : ∀ z, |χ z| ≤ 1)
    (hD : ∀ z, radius z * ‖fderiv ℝ χ z‖ ≤ B) (i : Bool) :
    GlobalEnergy.Operator R (4 * ((1+B) * (6 / (α * (α-1)))))
      (action (scaled α R χ i)) :=
  operator hR (scaled_bound ha hb hR hd he hχ hD i)

open scoped Topology

theorem localized_of_const {z : Point} {c : ℝ} (α : ℝ)
    (hc : χ =ᶠ[𝓝 z] fun _ => c) : localized α χ z = c • kernel α z := by
  rw [localized, hc.eq_of_nhds, rotatedGradient, hc.fderiv_eq]
  simp

theorem action_full (ha : 1 < α) (hb : α < 2) (R : ℝ)
    (hf : SmoothPeriodic f) (i : Bool) (x : Point) :
    action (scaled α R 1 i) f x = R ^ (α-1) * component i (velocity α f x) := by
  have hl (z : Point) : localized α 1 z = kernel α z := by
    simpa using (localized_of_const (χ := 1) (z := z) (c := 1) α EventuallyEq.rfl)
  have he (z : Point) : scaled α R 1 i z * (f (x-z) - f x) =
      R ^ (α-1) * PV.coefficient α * component i (compensated α f x z) := by
    rw [scaled, hl, compensated]
    cases i <;> simp [component] <;> ring
  have hi := compensated_integrable ha hb hf x
  rw [action, velocity_eq_integral ha hb hf (velocity_smooth hb.le hf).continuous
    (velocity_periodic _ _) (velocity_law hb.le hf)]
  simp_rw [he, integral_const_mul]
  cases i
  · change R ^ (α-1) * PV.coefficient α * (∫ z, (compensated α f x z).1) =
      R ^ (α-1) * (PV.coefficient α * (∫ z, compensated α f x z).1)
    rw [fst_integral hi, mul_assoc]
  · change R ^ (α-1) * PV.coefficient α * (∫ z, (compensated α f x z).2) =
      R ^ (α-1) * (PV.coefficient α * (∫ z, compensated α f x z).2)
    rw [snd_integral hi, mul_assoc]

/-! ### Scaled and rotated compact square cutoffs -/

theorem radius_le_twice (z : Point) : radius z ≤ 2 * ‖z‖ := by
  rw [radius]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  rw [sqLen]
  linarith [sq_nonneg ‖z‖]

theorem radius_smul (s : ℝ) (z : Point) : radius (s • z) = |s| * radius z := by
  have hh : sqLen (s • z) = s ^ 2 * sqLen z := by
    simp [sqLen]
    ring
  rw [radius, radius, hh, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem dilation_deriv (hd : ContDiff ℝ 1 χ)
    (hD : ∀ z, radius z * ‖fderiv ℝ χ z‖ ≤ B)
    {s : ℝ} (hs : 0 < s) {T : Point →L[ℝ] Point}
    (hT : ∀ z, radius (T z) = s * radius z) (z : Point) :
    radius z * ‖fderiv ℝ (χ ∘ T) z‖ ≤ 2 * B := by
  have hnorm : ‖T‖ ≤ 2*s := by
    apply T.opNorm_le_bound (by positivity)
    intro y
    refine (norm_le_radius (T y)).trans ?_
    rw [hT]
    exact (mul_le_mul_of_nonneg_left (radius_le_twice y) hs.le).trans_eq (by ring)
  have h := hD (T z)
  rw [hT] at h
  rw [fderiv_comp z (hd.differentiable (by simp) _) T.differentiableAt, T.fderiv]
  refine (mul_le_mul_of_nonneg_left (((fderiv ℝ χ (T z)).opNorm_comp_le T).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))) (radius_nonneg _)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h zero_le_two)

/-- An explicit flat cutoff. Both transition factors have affine arguments,
so the choice is compatible with order-dependent derivative estimates. -/
def taper (t : ℝ) :=
  Real.smoothTransition (2 - 2*t) * Real.smoothTransition (2 + 2*t)

theorem taper_smooth : ContDiff ℝ ∞ taper := by
  unfold taper
  fun_prop

theorem taper_even (t : ℝ) : taper (-t) = taper t := by
  rw [taper, taper, show 2-2*(-t) = 2+2*t by ring, show 2+2*(-t) = 2-2*t by ring, mul_comm]

theorem taper_mem (t : ℝ) : taper t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem taper_one {t : ℝ} (h : ‖t‖ ≤ 1/2) : taper t = 1 := by
  rw [Real.norm_eq_abs,abs_le] at h
  rw [taper, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - 2*t by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 + 2*t by linarith),one_mul]

theorem taper_zero {t : ℝ} (h : 1 ≤ ‖t‖) : taper t = 0 := by
  rw [Real.norm_eq_abs, le_abs] at h
  rcases h with h|h
  · rw [taper, Real.smoothTransition.zero_of_nonpos (show 2 - 2*t ≤ 0 by linarith),zero_mul]
  · rw [taper, Real.smoothTransition.zero_of_nonpos (show 2 + 2*t ≤ 0 by linarith),mul_zero]

def square (z : Point) : ℝ := taper z.1 * taper z.2

theorem square_smooth : ContDiff ℝ ∞ square :=
  (taper_smooth.comp contDiff_fst).mul (taper_smooth.comp contDiff_snd)

theorem square_even (z : Point) : square (-z) = square z := by
  simp only [square, Prod.fst_neg, Prod.snd_neg, taper_even]

theorem square_le (z : Point) : |square z| ≤ 1 := by
  rw [square, abs_of_nonneg (mul_nonneg (taper_mem _).1 (taper_mem _).1)]
  exact (mul_le_of_le_one_right (taper_mem _).1 (taper_mem _).2).trans (taper_mem _).2

theorem square_one (z : Point) (hz : radius z ≤ 1/2) : square z = 1 := by
  have h := (norm_le_radius z).trans hz
  rw [square, taper_one ((norm_fst_le z).trans h), taper_one ((norm_snd_le z).trans h), one_mul]

theorem square_zero (z : Point) (hz : 2 ≤ radius z) : square z = 0 := by
  have hh : 1 ≤ ‖z‖ := by linarith [radius_le_twice z]
  rw [Prod.norm_def] at hh
  rcases le_max_iff.mp hh with h | h
  · rw [square, taper_zero h, zero_mul]
  · rw [square, taper_zero h, mul_zero]

theorem square_deriv :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, radius z * ‖fderiv ℝ square z‖ ≤ B := by
  have hc : Continuous (fun z => radius z * ‖fderiv ℝ square z‖) :=
    radius_continuous.mul (square_smooth.continuous_fderiv (by simp)).norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Point) (2 : ℝ)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|B|, abs_nonneg _, fun z => ?_⟩
  by_cases hz : radius z ≤ 2
  · have hm : z ∈ Metric.closedBall (0 : Point) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_radius z).trans hz
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans ((hB z hm).trans (le_abs_self _)))
  · have he : square =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hz))]
        with y hy
      exact square_zero y hy.le
    rw [he.fderiv_eq]
    simp

def mask (d : ℝ) (O : Point →L[ℝ] Point) : Field := square ∘ ((d⁻¹ • O) : Point →L[ℝ] Point)

private theorem radius_dilation {d : ℝ} (hd : 0 < d) {O : Point →L[ℝ] Point}
    (hO : ∀ z, radius (O z) = radius z) (z : Point) :
    radius (((d⁻¹ • O) : Point →L[ℝ] Point) z) = d⁻¹ * radius z := by
  change radius (d⁻¹ • O z) = _
  rw [radius_smul, abs_of_pos (inv_pos.mpr hd), hO]

/-- One constant for all energy widths R, all physical cutoff widths d,
and all linear rotations or reflections in Euclidean coordinates. -/
theorem square_operator (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ d : ℝ, 0 < d →
      ∀ O : Point →L[ℝ] Point, (∀ z, radius (O z) = radius z) →
      ∀ i : Bool, GlobalEnergy.Operator R C (action (scaled α R (mask d O) i)) := by
  obtain ⟨B,hB,hD⟩ := square_deriv
  have h₀ := zero_lt_one.trans ha
  have h₁ := sub_pos.mpr ha
  refine ⟨4 * ((1+2*B) * (6 / (α * (α-1)))), by positivity,
    fun R hR d hd O hO i => ?_⟩
  have hs : ContDiff ℝ 1 square := square_smooth.of_le (by simp)
  refine localized_operator ha hb hR (χ := mask d O)
    (hs.comp (d⁻¹ • O).contDiff) ?_ (fun z => square_le _) ?_ i
  · intro z
    simp only [mask, Function.comp_apply, map_neg, square_even]
  · exact dilation_deriv (T := d⁻¹ • O) hs hD (inv_pos.mpr hd) (radius_dilation hd hO)

/-! ### Unsubtracted principal values for the localized kernel -/

theorem kernel_integrableOn (hR : 0 < R) (hK : Bound K R C) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn K (exterior ε) := by
  have ht := lt_min (div_pos hε hR) zero_lt_one
  have hi : Integrable (envelope R K) (volume.restrict (exterior ε)) :=
    hK.integrable.integrableOn
  refine (hi.const_mul (min (ε/R) 1)⁻¹).mono' hK.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (exterior_measurable ε)] with z hz
  rw [Real.norm_eq_abs, le_inv_mul_iff₀ ht, mul_comm, envelope, modulus]
  exact mul_le_mul_of_nonneg_left
    (min_le_min_right 1 (div_le_div_of_nonneg_right (show ε < radius z from hz).le hR.le))
    (abs_nonneg _)

private theorem odd_exterior (hK : Bound K R C) (ε : ℝ) :
    (∫ z in exterior ε, K z) = 0 := by
  rw [← integral_indicator (exterior_measurable _),
    ← Complex.volume_preserving_equiv_real_prod.integral_comp']
  let g := (exterior ε).indicator K
  have hg (z : Point) : g (-z) = -g z := by
    have hz : -z ∈ exterior ε ↔ z ∈ exterior ε := by simp [exterior, radius_neg]
    by_cases h : z ∈ exterior ε
    · simp only [g, indicator_of_mem h, indicator_of_mem (hz.mpr h), hK.odd]
    · simp only [g, indicator_of_notMem h, indicator_of_notMem (mt hz.mp h), neg_zero]
  have hp (z : ℂ) : coord (-z) = -coord z := rfl
  have h := integral_neg_eq_self (fun z : ℂ => g (coord z)) volume
  simp_rw [hp, hg, integral_neg] at h
  exact neg_eq_self.mp h

theorem raw_integrableOn (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f)
    {ε : ℝ} (hε : 0 < ε) (x : Point) :
    IntegrableOn (fun z => K z * f (x-z)) (exterior ε) := by
  have he : (fun z => K z * f (x-z)) =
      fun z => K z * (f (x-z) - f x) + K z * f x := by
    funext z
    ring
  rw [he]
  exact (action_integrable hR hK hf x).integrableOn.add
    (Integrable.mul_const (kernel_integrableOn hR hK hε) _)

private theorem envelope_tendsto (hR : 0 < R) (hK : Bound K R C) :
    Tendsto (fun ε => ∫ z in core ε, envelope R K z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let F (ε : ℝ) := (core ε).indicator (envelope R K)
  have hm (ε : ℝ) : AEStronglyMeasurable (F ε) :=
    (hK.integrable.indicator (core_measurable ε)).aestronglyMeasurable
  have hb (ε : ℝ) (z : Point) : ‖F ε z‖ ≤ envelope R K z := by
    by_cases h : z ∈ core ε
    · simp only [F, indicator_of_mem h, Real.norm_of_nonneg (envelope_nonneg hR K z), le_rfl]
    · rw [show F ε z = 0 from indicator_of_notMem h _, norm_zero]
      exact envelope_nonneg hR K z
  have ht (z : Point) : Tendsto (fun ε => F ε z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hz : z = 0
    · filter_upwards with ε
      by_cases h : z ∈ core ε
      · rw [show F ε z = envelope R K z from indicator_of_mem h _, hz]
        simp [envelope, modulus, radius, sqLen]
      · exact (indicator_of_notMem h _).symm
    have hr := (norm_pos_iff.mpr hz).trans_le (norm_le_radius z)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with ε hε
    have h : z ∉ core ε := not_le.mpr hε
    exact (indicator_of_notMem h _).symm
  have h := tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := fun _ => 0) (envelope R K) (Eventually.of_forall hm)
    (Eventually.of_forall fun ε => Eventually.of_forall (hb ε)) hK.integrable
    (Eventually.of_forall ht)
  simpa only [F, integral_indicator (core_measurable _), integral_zero] using h

theorem principal_uniform (hR : 0 < R) (hK : Bound K R C) (hf : SmoothPeriodic f) :
    TendstoUniformly (fun ε x => ∫ z in exterior ε, K z * f (x-z))
      (action K f) (𝓝[>] (0 : ℝ)) := by
  let M := (2+R) * firstMoment f
  have ht := (envelope_tendsto hR hK).const_mul M
  rw [mul_zero] at ht
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hδ)] with ε hε hlim
  intro x
  have hs := integral_add_compl (core_measurable ε) (action_integrable hR hK hf x)
  have hi := raw_integrableOn hR hK hf (show 0 < ε from hε) x
  have hc := kernel_integrableOn hR hK (show 0 < ε from hε)
  have he : (∫ z in exterior ε, K z * (f (x-z) - f x)) =
      (∫ z in exterior ε, K z * f (x-z)) := by
    simp_rw [mul_sub, integral_sub hi (Integrable.mul_const hc (f x)),
      integral_mul_const, odd_exterior hK, zero_mul, sub_zero]
  rw [compl_core, he] at hs
  rw [dist_eq_norm, action, ← hs, add_sub_cancel_right]
  refine lt_of_le_of_lt ?_ hlim
  rw [← integral_const_mul]
  have hg : Integrable (envelope R K) (volume.restrict (core ε)) := hK.integrable.integrableOn
  refine norm_integral_le_of_norm_le (hg.const_mul M) (Eventually.of_forall fun z => ?_)
  rw [← Complex.norm_real]
  exact (term_hasSum hf K x z).norm_le_of_bounded
    (((firstMoment_hasSum hf).mul_left (2+R)).mul_right (envelope R K z))
    (fun k => term_bound hR K f x k z)

theorem scaled_gradient (ha : 1 < α) (hd : ContDiff ℝ 1 χ) (R : ℝ) (i : Bool)
    {z : Point} (hz : z ≠ 0) :
    R ^ (α - 1) * component i (rotatedGradient (χ * green α) z) =
      scaled α R χ i z := by
  rw [localized_eq_gradient ha hd hz, scaled]
  cases i <;> simp [component, mul_assoc]

theorem gradient_principal_uniform (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hd : ContDiff ℝ 1 χ) (he : ∀ z, χ (-z) = χ z) (hχ : ∀ z, |χ z| ≤ 1)
    (hD : ∀ z, radius z * ‖fderiv ℝ χ z‖ ≤ B) (hf : SmoothPeriodic f) (i : Bool) :
    TendstoUniformly (fun ε x => ∫ z in exterior ε,
      R ^ (α - 1) * component i (rotatedGradient (χ * green α) z) * f (x-z))
      (action (scaled α R χ i) f) (𝓝[>] (0 : ℝ)) := by
  have h := principal_uniform hR (scaled_bound ha hb hR hd he hχ hD i) hf
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp h δ hδ] with ε hε hh
  intro x
  have ht : (∫ z in exterior ε, R ^ (α - 1) *
      component i (rotatedGradient (χ * green α) z) * f (x-z)) =
      ∫ z in exterior ε, scaled α R χ i z * f (x-z) := by
    refine setIntegral_congr_fun (exterior_measurable ε) ?_
    intro z hz
    have hz₀ : z ≠ 0 := by
      intro hzero
      have hp := (show 0 < ε from hε).trans (show ε < radius z from hz)
      simp [hzero, radius, sqLen] at hp
    simp only [scaled_gradient ha hd R i hz₀]
  rw [ht]
  exact hh x

theorem mask_inner {d : ℝ} (hd : 0 < d) {O : Point →L[ℝ] Point}
    (hO : ∀ z, radius (O z) = radius z) {z : Point} (hz : radius z < d/2) :
    localized α (mask d O) z = kernel α z := by
  have ht : mask d O =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [radius_continuous.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    apply square_one
    rw [radius_dilation hd hO, inv_mul_le_iff₀ hd]
    linarith
  rw [localized_of_const α ht, one_smul]

theorem mask_outer {d : ℝ} (hd : 0 < d) {O : Point →L[ℝ] Point}
    (hO : ∀ z, radius (O z) = radius z) {z : Point} (hz : 2*d < radius z) :
    localized α (mask d O) z = 0 := by
  have ht : mask d O =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    apply square_zero
    rw [radius_dilation hd hO, le_inv_mul_iff₀ hd]
    linarith
  rw [localized_of_const α ht, zero_smul]

/-- The integral operator used for a compact square cutoff is the
uniform principal value of the actual rotated potential gradient. -/
theorem square_principal_uniform (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    {d : ℝ} (hd : 0 < d) {O : Point →L[ℝ] Point}
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (i : Bool) :
    TendstoUniformly (fun ε x => ∫ z in exterior ε,
      R ^ (α - 1) * component i (rotatedGradient (mask d O * green α) z) * f (x-z))
      (action (scaled α R (mask d O) i) f) (𝓝[>] (0 : ℝ)) := by
  obtain ⟨B,_,hD⟩ := square_deriv
  have hs : ContDiff ℝ 1 square := square_smooth.of_le (by simp)
  refine gradient_principal_uniform ha hb hR (χ := mask d O) (B := 2*B)
    (hs.comp (d⁻¹ • O).contDiff) ?_ (fun z => square_le _) ?_ hf i
  · intro z
    simp only [mask, Function.comp_apply, map_neg, square_even]
  · exact dilation_deriv (T := d⁻¹ • O) hs hD (inv_pos.mpr hd) (radius_dilation hd hO)

/-- Exact separation on the lift. No lower bound on the period relative
to the cutoff diameter is required. -/
theorem square_separated (α R : ℝ) {d : ℝ} (hd : 0 < d) {O : Point →L[ℝ] Point}
    (hO : ∀ z, radius (O z) = radius z) (i : Bool) (x : Point)
    (hzero : ∀ z, radius z ≤ 2*d → f (x-z) = 0) :
    action (scaled α R (mask d O) i) f x = 0 := by
  have hx : f x = 0 := by
    simpa using hzero 0 (by simpa [radius, sqLen] using (mul_pos zero_lt_two hd).le)
  have ht (z : Point) : scaled α R (mask d O) i z * (f (x-z) - f x) = 0 := by
    by_cases hz : radius z ≤ 2*d
    · rw [hzero z hz, hx, sub_zero, mul_zero]
    · rw [scaled, mask_outer hd hO (lt_of_not_ge hz)]
      simp [component]
  simp_rw [action, ht, integral_zero]

/-! ### Smooth exterior correction represented without principal values -/

def correction (α R d : ℝ) (O : Point →L[ℝ] Point) (i : Bool) : Field :=
  scaled α R 1 i - scaled α R (mask d O) i

variable {d : ℝ} {O : Point →L[ℝ] Point}

theorem correction_zero (α R : ℝ) (hd : 0 < d) (hO : ∀ z, radius (O z) = radius z)
    (i : Bool) {z : Point} (hz : radius z < d/2) : correction α R d O i z = 0 := by
  have he : localized α 1 z = kernel α z := by
    simpa using (localized_of_const (χ := 1) (z := z) (c := 1) α EventuallyEq.rfl)
  rw [correction, Pi.sub_apply, scaled, scaled, he, mask_inner hd hO hz, sub_self]

private theorem scaled_smoothAt (α R : ℝ) (hχ : ContDiff ℝ ∞ χ)
    (i : Bool) {z : Point} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (scaled α R χ i) z := by
  have hsq : ContDiff ℝ ∞ sqLen := by unfold sqLen; fun_prop
  have hp (b : ℝ) : ContDiffAt ℝ ∞ (fun y => radius y ^ b) z := by
    have he : (fun y => radius y ^ b) = fun y => sqLen y ^ (b/2) := by
      funext y
      rw [sqLen_pow, show 2 * (b/2) = b by ring]
    rw [he]
    exact hsq.contDiffAt.rpow_const_of_ne (sqLen_pos hz).ne'
  have hu : ContDiffAt ℝ ∞ (kernel α) z :=
    (hp _).smul (contDiffAt_snd.neg.prodMk contDiffAt_fst)
  have hv : ContDiff ℝ ∞ (rotatedGradient χ) :=
    ((hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).neg.prodMk
      ((hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hw : ContDiffAt ℝ ∞ (localized α χ) z :=
    (hχ.contDiffAt.smul hu).sub (((hp _).div_const _).smul hv.contDiffAt)
  cases i
  · exact contDiffAt_const.mul hw.fst
  · exact contDiffAt_const.mul hw.snd

theorem correction_smooth (α R : ℝ) (hd : 0 < d) (hO : ∀ z, radius (O z) = radius z)
    (i : Bool) : ContDiff ℝ ∞ (correction α R d O i) := by
  have hm : ContDiff ℝ ∞ (mask d O) := square_smooth.comp (d⁻¹ • O).contDiff
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z = 0
  · subst z
    have hz₀ : radius 0 < d/2 := by simpa [radius, sqLen] using half_pos hd
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [radius_continuous.continuousAt.eventually (gt_mem_nhds hz₀)] with y hy
    exact correction_zero α R hd hO i hy
  exact (scaled_smoothAt α R (χ := 1) contDiff_const i hz).sub (scaled_smoothAt α R hm i hz)

private theorem same_core {L : Field} {C' ε : ℝ} (hR : 0 < R)
    (hK : Bound K R C) (hL : Bound L R C') (hε : 0 < ε)
    (hz : ∀ z, radius z ≤ ε → (K-L) z = 0) :
    Integrable (K-L) ∧ (∫ z, (K-L) z) = 0 := by
  have hi : IntegrableOn (K-L) (exterior ε) :=
    (kernel_integrableOn hR hK hε).sub (kernel_integrableOn hR hL hε)
  have he : ∀ z, z ∉ exterior ε → (K-L) z = 0 :=
    fun z h => hz z (le_of_not_gt h)
  refine ⟨hi.integrable_of_forall_notMem_eq_zero he, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  change (∫ z in exterior ε, K z - L z) = 0
  rw [integral_sub (kernel_integrableOn hR hK hε) (kernel_integrableOn hR hL hε),
    odd_exterior hK, odd_exterior hL, sub_zero]

private theorem square_bound (ha : 1 < α) (hb : α < 2) (hR : 0 < R) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (i : Bool) :
    ∃ D, Bound (scaled α R (mask d O) i) R D := by
  obtain ⟨B,_,hD⟩ := square_deriv
  have hs : ContDiff ℝ 1 square := square_smooth.of_le (by simp)
  refine ⟨_, scaled_bound ha hb hR (χ := mask d O) (B := 2*B)
    (hs.comp (d⁻¹ • O).contDiff) ?_ (fun z => square_le _) ?_ i⟩
  · intro z
    simp only [mask, Function.comp_apply, map_neg, square_even]
  · exact dilation_deriv (T := d⁻¹ • O) hs hD (inv_pos.mpr hd) (radius_dilation hd hO)

private theorem full_bound (ha : 1 < α) (hb : α < 2) (hR : 0 < R) (i : Bool) :
    Bound (scaled α R 1 i) R ((1+0) * (6 / (α * (α-1)))) :=
  scaled_bound ha hb hR (χ := 1) contDiff_const (fun _ => rfl) (fun _ => by simp)
    (fun z => by change radius z * ‖fderiv ℝ (fun _ : Point => (1:ℝ)) z‖ ≤ 0; simp) i

theorem correction_integrable (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hd : 0 < d) (hO : ∀ z, radius (O z) = radius z) (i : Bool) :
    Integrable (correction α R d O i) ∧ (∫ z, correction α R d O i z) = 0 := by
  obtain ⟨_,hK⟩ := square_bound ha hb hR hd hO i
  exact same_core hR (full_bound ha hb hR i) hK (show 0 < d/4 by positivity)
    (fun _ hz => correction_zero α R hd hO i (by linarith))

theorem correction_action (ha : 1 < α) (hb : α < 2) (hR : 0 < R)
    (hd : 0 < d) (hO : ∀ z, radius (O z) = radius z) (i : Bool)
    (hf : SmoothPeriodic f) (x : Point) :
    Integrable (fun z => correction α R d O i z * f (x-z)) ∧
    R ^ (α-1) * component i (velocity α f x) - action (scaled α R (mask d O) i) f x =
      ∫ z, correction α R d O i z * f (x-z) := by
  obtain ⟨_,hK⟩ := square_bound ha hb hR hd hO i
  obtain ⟨hi,hzero⟩ := correction_integrable ha hb hR hd hO i
  let U := scaled α R 1 i
  let V := scaled α R (mask d O) i
  have hu := action_integrable hR (full_bound ha hb hR i) hf x
  have hv := action_integrable hR hK hf x
  have he : (fun z => correction α R d O i z * f (x-z)) =
      fun z => ((U z * (f (x-z)-f x)) - (V z * (f (x-z)-f x))) +
        correction α R d O i z * f x := by
    funext z
    change (U z - V z) * f (x-z) = _ + (U z - V z) * f x
    ring
  rw [he]
  have hj : Integrable (fun z => U z * (f (x-z)-f x) - V z * (f (x-z)-f x)) := hu.sub hv
  refine ⟨hj.add (hi.mul_const _), ?_⟩
  rw [integral_add hj (hi.mul_const _), integral_mul_const, hzero, zero_mul, add_zero,
    integral_sub hu hv, ← action_full ha hb R hf i x]
  rfl

/-- Uniform absolute mass of the smooth correction. Here
`farMass α (d/4) = 2π (d/4)^(1-α)/(α-1)`, so the scale dependence
is exactly `(R/d)^(α-1)`. -/
theorem correction_mass :
    ∃ M : ℝ, 0 < M ∧ ∀ α : ℝ, 1 < α → α < 2 →
      ∀ R : ℝ, 0 < R → ∀ d : ℝ, 0 < d →
      ∀ O : Point →L[ℝ] Point, (∀ z, radius (O z) = radius z) → ∀ i : Bool,
      (∫ z, |correction α R d O i z|) ≤
        M * R ^ (α-1) * |PV.coefficient α| * farMass α (d/4) := by
  obtain ⟨B,hB,hD⟩ := square_deriv
  refine ⟨2+2*B, by positivity, fun α ha hb R hR d hd O hO i => ?_⟩
  have hq : 0 < d/4 := by positivity
  have hmd : ∀ z, radius z * ‖fderiv ℝ (mask d O) z‖ ≤ 2*B :=
    dilation_deriv (T := d⁻¹ • O) (square_smooth.of_le (by simp)) hD
      (inv_pos.mpr hd) (radius_dilation hd hO)
  have hpt (z : Point) :
      |correction α R d O i z| ≤
        (2+2*B) * R ^ (α-1) * |PV.coefficient α| * radius z ^ (-1-α) := by
    have hu : localized α 1 z = kernel α z := by
      simpa using (localized_of_const (χ := 1) (z := z) (c := 1) α EventuallyEq.rfl)
    rw [correction, Pi.sub_apply, scaled, scaled, hu, ← mul_sub,
      abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _)]
    have hv := (component_le i _).trans
      (localized_bound (χ := mask d O) ha (fun _ => square_le _) hmd z)
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add ((component_le i _).trans (norm_kernel α z)) hv))
      (mul_nonneg (Real.rpow_nonneg hR.le _) (abs_nonneg _))).trans_eq ?_
    ring
  have hz (z : Point) (hz : z ∉ exterior (d/4)) : |correction α R d O i z| = 0 := by
    have : radius z ≤ d/4 := le_of_not_gt hz
    rw [correction_zero α R hd hO i (by linarith), abs_zero]
  have hi : IntegrableOn (fun z => |correction α R d O i z|) (exterior (d/4)) :=
    (correction_integrable ha hb hR hd hO i).1.abs.integrableOn
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (integral_mono hi (Integrable.const_mul (far_integrable ha hq) _) hpt).trans_eq
    (by rw [integral_const_mul, far_integral ha hq])

/-! ### Integration by parts through a single singularity

On almost every line parallel to a coordinate axis, the origin is
absent. Fubini across these lines is valid for the compensated test
function. In particular, differentiating the compact potential in
the sense of distributions gives precisely the kernel above.
-/

/-- No periodicity or global bounds are required for a compact kernel. -/
theorem compact_action_integrable (hR : 0 < R) (hK : Bound K R C)
    {H : ℝ} (hH : 0 < H) (hzero : ∀ z, H < radius z → K z = 0)
    (hf : ContDiff ℝ 1 f) (x : Point) :
    Integrable (fun z => K z * (f (x-z) - f x)) := by
  obtain ⟨L,hL⟩ := (isCompact_closedBall x H).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  have hx : x ∈ Metric.closedBall x H := Metric.mem_closedBall_self hH.le
  have hL₀ := (norm_nonneg _).trans (hL x hx)
  have hm : Continuous (fun z => f (x-z)) := hf.continuous.comp (continuous_const.sub continuous_id)
  refine (hK.integrable.mul_const (L*(R+H))).mono'
    (hK.measurable.aestronglyMeasurable.mul (hm.sub continuous_const).aestronglyMeasurable) ?_
  filter_upwards with z
  change ‖K z * (f (x-z) - f x)‖ ≤ envelope R K z * _
  by_cases hz : radius z ≤ H
  · have hy : x-z ∈ Metric.closedBall x H := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, sub_sub_cancel]
      exact (norm_le_radius z).trans hz
    have ht := (convex_closedBall x H).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hf.differentiable (by simp) y) hL hy hx
    rw [sub_sub_cancel, norm_sub_rev] at ht
    have hp : radius z ≤ modulus R z * (R+H) := by
      rcases le_total (radius z / R) 1 with h | h
      · rw [modulus, min_eq_left h, mul_add, div_mul_cancel₀ _ hR.ne']
        exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (radius_nonneg _) hR.le) hH.le)
      · rw [modulus, min_eq_right h, one_mul]
        exact hz.trans (le_add_of_nonneg_left hR.le)
    rw [norm_mul, Real.norm_eq_abs (K z), envelope, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((ht.trans (mul_le_mul_of_nonneg_left ((norm_le_radius z).trans hp) hL₀)).trans_eq
        (by ring)) (abs_nonneg _)
  · simp [envelope, hzero z (lt_of_not_ge hz)]

private theorem ibp_line {U V : Field} {v : Point} {φ : ℝ → Point}
    (hφ : ∀ t, HasDerivAt φ v t) (hz : ∀ t, φ t ≠ 0)
    (hU : ∀ z, z ≠ 0 → DifferentiableAt ℝ U z)
    (hV : Differentiable ℝ V)
    (h₁ : Integrable (fun t => U (φ t) * fderiv ℝ V (φ t) v))
    (h₂ : Integrable (fun t => fderiv ℝ U (φ t) v * V (φ t)))
    (h₃ : Integrable (fun t => U (φ t) * V (φ t))) :
    (∫ t, U (φ t) * fderiv ℝ V (φ t) v) = - ∫ t, fderiv ℝ U (φ t) v * V (φ t) :=
  integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := U ∘ φ) (v := V ∘ φ)
    (u' := fun t => fderiv ℝ U (φ t) v) (v' := fun t => fderiv ℝ V (φ t) v)
    (fun t _ => (hU _ (hz t)).hasFDerivAt.comp_hasDerivAt t (hφ t))
    (fun t _ => (hV _).hasFDerivAt.comp_hasDerivAt t (hφ t)) h₁ h₂ h₃

private theorem ibp_punctured {U V : Field} (i : Bool)
    (hU : ∀ z, z ≠ 0 → DifferentiableAt ℝ U z)
    (hV : Differentiable ℝ V)
    (h₁ : Integrable (fun z => U z * fderiv ℝ V z (axis i)))
    (h₂ : Integrable (fun z => fderiv ℝ U z (axis i) * V z))
    (h₃ : Integrable (fun z => U z * V z)) :
    (∫ z, U z * fderiv ℝ V z (axis i)) = - ∫ z, fderiv ℝ U z (axis i) * V z := by
  rw [Measure.volume_eq_prod] at h₁ h₂ h₃ ⊢
  cases i
  · rw [integral_prod_symm _ h₁, integral_prod_symm _ h₂, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h₁.prod_left_ae,h₂.prod_left_ae,h₃.prod_left_ae,
      (volume : Measure ℝ).ae_ne 0] with y h₁' h₂' h₃' hy
    exact ibp_line (φ := fun t => (t,y)) (v := axis false)
      (fun t => (hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
      (fun _ h => hy (congrArg Prod.snd h)) hU hV h₁' h₂' h₃'
  · rw [integral_prod _ h₁, integral_prod _ h₂, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae,h₃.prod_right_ae,
      (volume : Measure ℝ).ae_ne 0] with y h₁' h₂' h₃' hy
    exact ibp_line (φ := fun t => (y,t)) (v := axis true)
      (fun t => (hasDerivAt_const t y).prodMk (hasDerivAt_id' t))
      (fun _ h => hy (congrArg Prod.fst h)) hU hV h₁' h₂' h₃'

private def stream (α R : ℝ) (χ : Field) (i : Bool) (z : Point) : ℝ :=
  ((if i then 1 else -1) * R ^ (α-1)) * (χ * green α) z

private theorem stream_deriv (ha : 1 < α) (hχ : ContDiff ℝ 1 χ)
    (R : ℝ) (i : Bool) {z : Point} (hz : z ≠ 0) :
    DifferentiableAt ℝ (stream α R χ i) z ∧
    fderiv ℝ (stream α R χ i) z (axis (!i)) = scaled α R χ i z := by
  have hp : DifferentiableAt ℝ (χ * green α) z :=
    (hχ.differentiable (by simp) z).mul (green_differentiable α hz)
  refine ⟨hp.const_mul _, ?_⟩
  unfold stream
  rw [← scaled_gradient ha hχ R i hz, fderiv_const_mul hp]
  cases i <;> simp [component, axis, rotatedGradient]

theorem masked_integrable (hb : α < 2) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) {g : Field} (hg : Continuous g) :
    Integrable (fun z => (mask d O * green α) z * g z) := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : Point) (2*d)).exists_bound_of_continuousOn
    hg.continuousOn
  have hm : Continuous (mask d O) := square_smooth.continuous.comp (d⁻¹ • O).continuous
  have hi : IntegrableOn (fun z => (mask d O * green α) z * g z) (core (2*d)) := by
    have h₁ : IntegrableOn (green α) (core (2*d)) := by
      simp_rw [show green α = fun z => -(PV.coefficient α / α) * radius z ^ (-α)
        from funext (green_eq α)]
      exact Integrable.const_mul (near_integrable hb (show 0 < 2*d by positivity)) _
    have h₂ : IntegrableOn (mask d O * green α) (core (2*d)) :=
      Integrable.bdd_mul (c := 1) h₁ hm.aestronglyMeasurable
        (Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (square_le _))
    refine Integrable.mul_bdd (c := A) h₂ hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (core_measurable (2*d))] with z hz
    refine hA z ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_radius z).trans hz
  refine hi.integrable_of_forall_notMem_eq_zero ?_
  intro z hz
  have hz' : 2*d < radius z := lt_of_not_ge hz
  have he : mask d O z = 0 := by
    apply square_zero
    rw [radius_dilation hd hO, le_inv_mul_iff₀ hd]
    linarith
  simp [he]

/-- The local velocity is the integral of the potential against the
rotated scalar gradient, including the sign of both components. -/
theorem square_integral (ha : 1 < α) (hb : α < 2) (hR : 0 < R) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : ContDiff ℝ 1 f) (i : Bool) (x : Point) :
    action (scaled α R (mask d O) i) f x =
      ((if i then 1 else -1) * R ^ (α-1)) *
        ∫ z, (mask d O * green α) z * fderiv ℝ f (x-z) (axis (!i)) := by
  let U := stream α R (mask d O) i
  let V : Field := fun z => f (x-z) - f x
  let v := axis (!i)
  have hm : ContDiff ℝ 1 (mask d O) :=
    (square_smooth.of_le (by simp)).comp (d⁻¹ • O).contDiff
  have hU (z : Point) (hz : z ≠ 0) := stream_deriv ha hm R i hz
  have hV (z : Point) : DifferentiableAt ℝ V z ∧
      fderiv ℝ V z v = -fderiv ℝ f (x-z) v := by
    have h := (((hf.differentiable (by simp) (x-z)).hasFDerivAt).comp z
      ((hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id z))).sub_const (f x)
    refine ⟨h.differentiableAt, ?_⟩
    change fderiv ℝ (fun y => (f ∘ HSub.hSub x) y - f x) z v = _
    rw [h.fderiv]
    simp
  have hV' (z : Point) : fderiv ℝ V z v = -fderiv ℝ f (x-z) v := (hV z).2
  have hi {g : Field} (hg : Continuous g) : Integrable (fun z => U z * g z) := by
    simp only [U, stream, mul_assoc _ ((mask d O * green α) _)]
    exact (masked_integrable hb hd hO hg).const_mul _
  have h₁ : Integrable (fun z => U z * fderiv ℝ V z v) := by
    simp_rw [hV']
    exact hi (((FourierDeriv.derivative_continuous hf v).comp
      (continuous_const.sub continuous_id)).neg)
  have he : (fun z => scaled α R (mask d O) i z * (f (x-z)-f x)) =ᵐ[volume]
      fun z => fderiv ℝ U z v * V z := by
    filter_upwards with z
    by_cases hz : z = 0
    · simp [hz,V]
    exact congrArg (· * V z) (hU z hz).2.symm
  obtain ⟨_,hK⟩ := square_bound ha hb hR hd hO i
  have hzero (z : Point) (hz : 2*d < radius z) : scaled α R (mask d O) i z = 0 := by
    rw [scaled, mask_outer hd hO hz]
    simp [component]
  have h₂ := (compact_action_integrable hR hK (by positivity : 0 < 2*d) hzero hf x).congr he
  have h₃ := hi (show Continuous V from
    (hf.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const)
  have ht := ibp_punctured (U := U) (V := V) (!i)
    (fun z hz => (hU z hz).1) (fun z => (hV z).1) h₁ h₂ h₃
  rw [action, integral_congr_ae he, ← neg_inj, ← ht]
  change (∫ z, U z * fderiv ℝ V z v) = _
  simp_rw [hV', U, stream, mul_neg, mul_assoc _ ((mask d O * green α) _),
    integral_neg, integral_const_mul]
  rfl

def squareVelocity (α d : ℝ) (O : Point →L[ℝ] Point) (f : Field) (x : Point) : Point :=
  (action (scaled α 1 (mask d O) false) f x, action (scaled α 1 (mask d O) true) f x)

/-- Distributional identification also gives incompressibility at
every point for the actual localized velocity, for every orientation. -/
theorem square_divergence (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) :
    FourierDeriv.divergence (squareVelocity α d O f) = 0 := by
  let K := scaled α 1 (mask d O)
  have he (i : Bool) (x : Point) :
      fderiv ℝ (action (K i) f) x (axis i) =
        (if i then 1 else -1) *
          ∫ z, (mask d O * green α) z * step 1 (!i) (step 1 i f) (x-z) := by
    obtain ⟨_,hK⟩ := square_bound ha hb zero_lt_one hd hO i
    have h := congrFun (commute zero_lt_one hK hf i) x
    rw [step_apply, one_mul, square_integral ha hb zero_lt_one hd hO
      ((step_reg hf 1 i).1.of_le (by simp))] at h
    simpa only [K, step_apply, one_mul, Real.one_rpow, mul_one] using h
  funext x
  change fderiv ℝ (action (K false) f) x (axis false) +
    fderiv ℝ (action (K true) f) x (axis true) = 0
  rw [he false, he true]
  simp [step_comm hf 1 true false]

/-- On C¹ profiles the local velocity integrates the undifferentiated
potential against the rotated scalar gradient. This applies on the
plane even when the profile is not periodic. -/
theorem squareVelocity_eq (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : ContDiff ℝ 1 f) (x : Point) :
    Integrable (fun z => (mask d O * green α) z • rotatedGradient f (x-z)) ∧
    squareVelocity α d O f x =
      ∫ z, (mask d O * green α) z • rotatedGradient f (x-z) := by
  have hi (v : Point) : Continuous (fun z => fderiv ℝ f (x-z) v) :=
    (FourierDeriv.derivative_continuous hf v).comp (continuous_const.sub continuous_id)
  have hj : Integrable (fun z => (mask d O * green α) z • rotatedGradient f (x-z)) :=
    (masked_integrable hb hd hO (hi (0,1)).neg).prodMk (masked_integrable hb hd hO (hi (1,0)))
  refine ⟨hj, Prod.ext ?_ ?_⟩
  · rw [fst_integral hj]
    simp [squareVelocity, square_integral ha hb zero_lt_one hd hO hf, axis, rotatedGradient, integral_neg]
  · rw [snd_integral hj]
    simp [squareVelocity, square_integral ha hb zero_lt_one hd hO hf, axis, rotatedGradient]

/-- Pointwise principal values require only an integrable compensated
difference. This includes C¹ profiles for compact kernels. -/
theorem principal_of_integrable (hR : 0 < R) (hK : Bound K R C) (x : Point)
    (hi : Integrable (fun z => K z * (f (x-z) - f x))) :
    Tendsto (fun ε => ∫ z in exterior ε, K z * f (x-z))
      (𝓝[>] (0 : ℝ)) (𝓝 (action K f x)) := by
  let T : Field := fun z => K z * (f (x-z) - f x)
  let F (ε : ℝ) := (exterior ε).indicator T
  have hm (ε : ℝ) : AEStronglyMeasurable (F ε) :=
    (hi.indicator (exterior_measurable ε)).aestronglyMeasurable
  have hb (ε : ℝ) (z : Point) : ‖F ε z‖ ≤ ‖T z‖ := by
    by_cases hz : z ∈ exterior ε
    · rw [show F ε z = T z from indicator_of_mem hz _]
    · rw [show F ε z = 0 from indicator_of_notMem hz _, norm_zero]
      exact norm_nonneg _
  have ht : ∀ᵐ z ∂volume, Tendsto (fun ε => F ε z) (𝓝[>] (0 : ℝ)) (𝓝 (T z)) := by
    filter_upwards with z
    by_cases hz : z = 0
    · subst z
      have h (ε : ℝ) : F ε 0 = T 0 := by
        by_cases hε : 0 ∈ exterior ε
        · exact indicator_of_mem hε _
        · rw [show F ε 0 = 0 from indicator_of_notMem hε _]
          simp [T]
      simp_rw [h]
      exact tendsto_const_nhds
    have hr := (norm_pos_iff.mpr hz).trans_le (norm_le_radius z)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with ε hε
    exact (indicator_of_mem (show z ∈ exterior ε from hε) _).symm
  have h := tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := T) (fun z => ‖T z‖) (Eventually.of_forall hm)
    (Eventually.of_forall fun ε => Eventually.of_forall (hb ε)) hi.norm ht
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he (z : Point) : K z * f (x-z) = T z + K z * f x := by unfold T; ring
  simp_rw [F, integral_indicator (exterior_measurable ε), he,
    integral_add (show IntegrableOn T (exterior ε) from hi.integrableOn)
      (Integrable.mul_const (kernel_integrableOn hR hK (show 0 < ε from hε)) (f x)),
    integral_mul_const, odd_exterior hK, zero_mul, add_zero]

theorem square_principal (ha : 1 < α) (hb : α < 2) (hR : 0 < R) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : ContDiff ℝ 1 f) (i : Bool) (x : Point) :
    Tendsto (fun ε => ∫ z in exterior ε, scaled α R (mask d O) i z * f (x-z))
      (𝓝[>] (0 : ℝ)) (𝓝 (action (scaled α R (mask d O) i) f x)) := by
  obtain ⟨_,hK⟩ := square_bound ha hb hR hd hO i
  refine principal_of_integrable hR hK x
    (compact_action_integrable hR hK (by positivity : 0 < 2*d) ?_ hf x)
  intro z hz
  rw [scaled, mask_outer hd hO hz]
  simp [component]

/-! ### Symmetry of the velocity split -/

private theorem action_odd (hK : Bound K R C) (he : ∀ y, f (-y) = f y) (x : Point) :
    action K f (-x) = -action K f x := by
  have hp : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hm (z : Point) : -x - -z = -(x-z) := by abel
  rw [action, action, ← hp.integral_comp measurableEmbedding_neg
    (fun z => K z * (f (-x-z) - f (-x)))]
  simp_rw [hm, he, hK.odd, neg_mul, integral_neg]

theorem square_regular (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) :
    ContDiff ℝ ∞ (squareVelocity α d O f) ∧ Periodic (squareVelocity α d O f) := by
  obtain ⟨_,h₁⟩ := square_bound ha hb zero_lt_one hd hO false
  obtain ⟨_,h₂⟩ := square_bound ha hb zero_lt_one hd hO true
  have h₃ := regular zero_lt_one h₁ hf
  have h₄ := regular zero_lt_one h₂ hf
  exact ⟨h₃.1.prodMk h₄.1, fun x k => Prod.ext (h₃.2 x k) (h₄.2 x k)⟩

theorem square_odd (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z)
    (he : ∀ y, f (-y) = f y) (x : Point) :
    squareVelocity α d O f (-x) = -squareVelocity α d O f x := by
  have h (i : Bool) :
      action (scaled α 1 (mask d O) i) f (-x) =
        -action (scaled α 1 (mask d O) i) f x := by
    obtain ⟨_,hK⟩ := square_bound ha hb zero_lt_one hd hO i
    exact action_odd hK he x
  exact Prod.ext (h false) (h true)

/-- The exterior field has a smooth kernel, so its definition needs
no principal value. -/
def exteriorVelocity (α d : ℝ) (O : Point →L[ℝ] Point) (f : Field) (x : Point) : Point :=
  (∫ z, correction α 1 d O false z * f (x-z),
   ∫ z, correction α 1 d O true z * f (x-z))

theorem exteriorVelocity_eq (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) :
    exteriorVelocity α d O f = velocity α f - squareVelocity α d O f := by
  funext x
  have h (i : Bool) := correction_action ha hb zero_lt_one hd hO i hf x
  simp only [Real.one_rpow, one_mul] at h
  exact Prod.ext (h false).2.symm (h true).2.symm

theorem exterior_odd (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f)
    (he : ∀ y, f (-y) = f y) (x : Point) :
    exteriorVelocity α d O f (-x) = -exteriorVelocity α d O f x := by
  have h (i : Bool) := action_odd (full_bound ha hb zero_lt_one i) he x
  simp only [action_full ha hb _ hf, Real.one_rpow, one_mul] at h
  have hv : velocity α f (-x) = -velocity α f x := Prod.ext (h false) (h true)
  rw [exteriorVelocity_eq ha hb hd hO hf, Pi.sub_apply, Pi.sub_apply, hv,
    square_odd ha hb hd hO he]
  abel

theorem exterior_divergence (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) :
    FourierDeriv.divergence (exteriorVelocity α d O f) = 0 := by
  rw [exteriorVelocity_eq ha hb hd hO hf]
  have h₁ := velocity_smooth hb.le hf
  have h₂ := (square_regular ha hb hd hO hf).1
  have h₃ := FourierDeriv.divergence_free (h₁.of_le (by simp))
    (velocity_periodic α f) (velocity_law hb.le hf)
  have h₄ := square_divergence ha hb hd hO hf
  let a := fun x => (velocity α f x).1
  let b := fun x => (velocity α f x).2
  let c := fun x => (squareVelocity α d O f x).1
  let e := fun x => (squareVelocity α d O f x).2
  funext x
  have hs : fderiv ℝ a x (1,0) + fderiv ℝ b x (0,1) = 0 := congrFun h₃ x
  have ht : fderiv ℝ c x (1,0) + fderiv ℝ e x (0,1) = 0 := congrFun h₄ x
  change fderiv ℝ (a-c) x (1,0) + fderiv ℝ (b-e) x (0,1) = 0
  rw [fderiv_sub (f := a) (g := c) (h₁.fst.differentiable (by simp) x)
      (h₂.fst.differentiable (by simp) x),
    fderiv_sub (f := b) (g := e) (h₁.snd.differentiable (by simp) x)
      (h₂.snd.differentiable (by simp) x)]
  change (fderiv ℝ a x (1,0) - fderiv ℝ c x (1,0)) +
    (fderiv ℝ b x (0,1) - fderiv ℝ e x (0,1)) = 0
  linarith only [hs,ht]

/-- Quantitative exterior estimate for bounded measurable input.
Neither derivative bounds nor periodicity of f enter this estimate. -/
theorem exterior_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ α : ℝ, 1 < α → α < 2 →
      ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point, (∀ z, radius (O z) = radius z) →
      ∀ f : Field, Measurable f → ∀ A : ℝ, (∀ x, |f x| ≤ A) → ∀ x : Point,
      (∀ i : Bool, Integrable (fun z => correction α 1 d O i z * f (x-z))) ∧
      ‖exteriorVelocity α d O f x‖ ≤ M * |PV.coefficient α| * farMass α (d/4) * A := by
  obtain ⟨M,hM,hbnd⟩ := correction_mass
  refine ⟨M,hM,fun α ha hb d hd O hO f hf A hA x => ?_⟩
  have hi (i : Bool) := (correction_integrable ha hb zero_lt_one hd hO i).1
  have hi' (i : Bool) : Integrable (fun z => correction α 1 d O i z * f (x-z)) :=
    (hi i).mul_bdd (c := A)
      (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hA _))
  have he (i : Bool) : ‖∫ z, correction α 1 d O i z * f (x-z)‖ ≤
      M * |PV.coefficient α| * farMass α (d/4) * A := by
    have hm := hbnd α ha hb 1 zero_lt_one d hd O hO i
    rw [Real.one_rpow, mul_one] at hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm ((abs_nonneg _).trans (hA 0)))
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hi i).abs.mul_const A) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)
  refine ⟨hi', ?_⟩
  rw [Prod.norm_def]
  exact max_le (he false) (he true)

/-! ### Scale dependence of every spatial derivative of the exterior kernel

The constants below may depend on the order n. The proofs give the
exact radial exponents and are uniform in the orientation and width.
No bound on the growth in n of the bump derivatives is asserted.
-/

def exteriorPotential (α d : ℝ) (O : Point →L[ℝ] Point) : Field :=
  green α - mask d O * green α

private theorem masked_one (hd : 0 < d) (hO : ∀ z, radius (O z) = radius z)
    {z : Point} (hz : radius z < d/2) : mask d O z = 1 := by
  apply square_one
  rw [radius_dilation hd hO, inv_mul_le_iff₀ hd]
  linarith

private theorem masked_zero (hd : 0 < d) (hO : ∀ z, radius (O z) = radius z)
    {z : Point} (hz : 2*d < radius z) : mask d O z = 0 := by
  apply square_zero
  rw [radius_dilation hd hO, le_inv_mul_iff₀ hd]
  linarith

private theorem exterior_near_zero (α : ℝ) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) :
    exteriorPotential α d O =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
  have hz : radius 0 < d/2 := by simpa [radius,sqLen] using half_pos hd
  filter_upwards [radius_continuous.continuousAt.eventually (gt_mem_nhds hz)] with z h
  simp [exteriorPotential, masked_one hd hO h]

theorem exteriorPotential_smooth (α : ℝ) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) : ContDiff ℝ ∞ (exteriorPotential α d O) := by
  have hm : ContDiff ℝ ∞ (mask d O) := square_smooth.comp (d⁻¹ • O).contDiff
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z = 0
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq (exterior_near_zero α hd hO)
  have hs : ContDiff ℝ ∞ sqLen := by unfold sqLen; fun_prop
  have hg : ContDiffAt ℝ ∞ (green α) z :=
    contDiffAt_const.mul (hs.contDiffAt.rpow_const_of_ne (sqLen_pos hz).ne')
  exact hg.sub (hm.contDiffAt.mul hg)

def direction (i : Bool) : Point := if i then (1,0) else (0,-1)

theorem correction_gradient (ha : 1 < α) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (i : Bool) :
    correction α 1 d O i =
      fun z => fderiv ℝ (exteriorPotential α d O) z (direction i) := by
  funext z
  by_cases hz : z = 0
  · subst z
    have hz₀ : radius 0 < d/2 := by simpa [radius,sqLen] using half_pos hd
    rw [correction_zero α 1 hd hO i hz₀, (exterior_near_zero α hd hO).fderiv_eq]
    simp
  have hm : ContDiff ℝ 1 (mask d O) :=
    (square_smooth.of_le (by simp)).comp (d⁻¹ • O).contDiff
  have hg := green_differentiable α hz
  have hmg : DifferentiableAt ℝ (mask d O * green α) z :=
    (hm.differentiable (by simp) z).mul hg
  rw [correction, Pi.sub_apply, ← scaled_gradient ha (χ := 1) contDiff_const 1 i hz,
    ← scaled_gradient ha hm 1 i hz, exteriorPotential, fderiv_sub hg hmg, one_mul]
  cases i
  · have he : direction false = -((0,1) : Point) := by simp [direction]
    rw [he,map_neg]
    simp [component, rotatedGradient]
    ring
  · simp [direction, component, rotatedGradient]

abbrev unitPotential (α : ℝ) :=
  exteriorPotential α 1 (ContinuousLinearMap.id ℝ Point)

private theorem unit_smooth (α : ℝ) : ContDiff ℝ ∞ (unitPotential α) :=
  exteriorPotential_smooth α zero_lt_one (fun _ => rfl)

theorem exteriorPotential_dilate (α : ℝ) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) :
    exteriorPotential α d O =
      (d ^ (-α)) • (unitPotential α ∘ ((d⁻¹ • O) : Point →L[ℝ] Point)) := by
  funext z
  let T : Point →L[ℝ] Point := d⁻¹ • O
  have hg : d ^ (-α) * green α (T z) = green α z := by
    have ht : radius (T z) = d⁻¹ * radius z := radius_dilation hd hO z
    rw [green_eq, green_eq, ht, Real.mul_rpow (inv_nonneg.mpr hd.le) (radius_nonneg _),
      Real.inv_rpow hd.le]
    have hn := (Real.rpow_pos_of_pos hd (-α)).ne'
    field_simp
  have he : mask 1 (ContinuousLinearMap.id ℝ Point) (T z) = mask d O z := by
    simp [mask, T]
  change green α z - mask d O z * green α z =
    d ^ (-α) * (green α (T z) - mask 1 (ContinuousLinearMap.id ℝ Point) (T z) * green α (T z))
  rw [he,mul_sub,mul_left_comm (d ^ (-α)) (mask d O z),hg]

private theorem dilation_norm (hd : 0 < d) (hO : ∀ z, radius (O z) = radius z) :
    ‖(d⁻¹ • O : Point →L[ℝ] Point)‖ ≤ 2*d⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  refine (norm_le_radius _).trans ?_
  rw [radius_dilation hd hO]
  exact (mul_le_mul_of_nonneg_left (radius_le_twice z) (inv_nonneg.mpr hd.le)).trans_eq
    (by ring)

/-! ### Tracking constants from the unit annulus through the velocity estimate -/

private def UnitEstimate (α : ℝ) (n : ℕ) (A : ℝ) : Prop :=
  ∀ x ∈ Metric.closedBall (0 : Point) 4,
    ‖iteratedFDeriv ℝ n (unitPotential α) x‖ ≤ A

private theorem unit_exists (α : ℝ) (n : ℕ) : ∃ A : ℝ, 0 < A ∧ UnitEstimate α n A := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Point) (4 : ℝ)).exists_bound_of_continuousOn
    ((unit_smooth α).continuous_iteratedFDeriv (m := n) (by simp)).continuousOn
  exact ⟨1+|M|, by positivity,fun x hx =>
    (hM x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))⟩

private def potentialFactor (α : ℝ) (n : ℕ) (A : ℝ) :=
  A * 2^n / (4 : ℝ) ^ (-α - (n : ℝ))

private theorem potentialFactor_pos (α : ℝ) (n : ℕ) {A : ℝ} (hA : 0 < A) :
    0 < potentialFactor α n A := by unfold potentialFactor; positivity

private def velocityFactor (α : ℝ) (n : ℕ) (M : ℝ) :=
  potentialFactor α (n+1) M * farMass (α+n) (1/4)

private theorem velocityFactor_pos (ha : 1 < α) (n : ℕ) {M : ℝ} (hM : 0 < M) :
    0 < velocityFactor α n M :=
  mul_pos (potentialFactor_pos _ _ hM)
    (farMass_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))

private theorem on_annulus (α : ℝ) (n : ℕ) {A : ℝ}
    (hA : 0 < A) (huA : UnitEstimate α n A) :
    ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point,
      (∀ z, radius (O z) = radius z) → ∀ z : Point, radius z ≤ 4*d →
      ‖iteratedFDeriv ℝ n (exteriorPotential α d O) z‖ ≤ A * 2^n * d ^ (-α - (n : ℝ)) := by
  have hu := unit_smooth α
  intro d hd O hO z hz
  let T : Point →L[ℝ] Point := d⁻¹ • O
  have hm : T z ∈ Metric.closedBall (0 : Point) 4 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_radius _).trans ?_
    rw [show radius (T z) = d⁻¹ * radius z from radius_dilation hd hO z, inv_mul_le_iff₀ hd]
    linarith
  have ht : ContDiff ℝ n (unitPotential α ∘ T) := (hu.of_le (by simp)).comp T.contDiff
  rw [exteriorPotential_dilate α hd hO, iteratedFDeriv_const_smul_apply ht.contDiffAt,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hd _),
    T.iteratedFDeriv_comp_right hu z (by simp)]
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n (unitPotential α) (T z)) (fun _ => T)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hm' := huA _ hm
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul hm'
    (pow_le_pow_left₀ (norm_nonneg _) (dilation_norm hd hO) n)
    (by positivity) (by positivity))) (Real.rpow_nonneg hd.le _)).trans_eq ?_
  rw [Real.rpow_sub_natCast hd.ne',mul_pow,inv_pow,div_eq_mul_inv]
  ring

private theorem potential_control (ha : 1 < α) (n : ℕ) {M₀ : ℝ}
    (h₀ : 0 < M₀) (hu₀ : UnitEstimate α n M₀) :
    ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point,
      (∀ z, radius (O z) = radius z) → ∀ z : Point, 0 < radius z →
      ‖iteratedFDeriv ℝ n (exteriorPotential α d O) z‖ ≤
        potentialFactor α n M₀ * radius z ^ (-α - (n : ℝ)) := by
  let M := M₀ * (2:ℝ)^n
  have hM : 0 < M := by unfold M; positivity
  have hb := on_annulus α n h₀ hu₀
  let p : ℝ := -α - n
  intro d hd O hO z hz
  have h : ‖iteratedFDeriv ℝ n (exteriorPotential α d O) z‖ ≤ M * (radius z/4)^p := by
    rcases le_or_gt (radius z/4) d with h|h
    · exact (hb d hd O hO z (by linarith)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith [Nat.cast_nonneg (α:=ℝ) n])) hM.le)
    have hd' : 0 < radius z/4 := by positivity
    have he : exteriorPotential α d O =ᶠ[𝓝 z] exteriorPotential α (radius z/4) O := by
      filter_upwards [radius_continuous.continuousAt.eventually
        (lt_mem_nhds (show 2*(radius z/4) < radius z by linarith))] with y hy
      simp [exteriorPotential, masked_zero hd hO (show 2*d < radius y by linarith),
        masked_zero hd' hO hy]
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    exact hb _ hd' O hO z (by linarith)
  refine h.trans_eq ?_
  rw [Real.div_rpow hz.le (by norm_num)]
  unfold potentialFactor M p
  ring

theorem exteriorPotential_derivative (ha : 1 < α) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point,
      (∀ z, radius (O z) = radius z) → ∀ z : Point, 0 < radius z →
      ‖iteratedFDeriv ℝ n (exteriorPotential α d O) z‖ ≤
        B * radius z ^ (-α - (n : ℝ)) := by
  obtain ⟨M,hM,h⟩ := unit_exists α n
  exact ⟨_, potentialFactor_pos α n hM, potential_control ha n hM h⟩

private theorem correction_control (ha : 1 < α) (n : ℕ) {M₀ : ℝ}
    (h₀ : 0 < M₀) (hu₀ : UnitEstimate α (n+1) M₀) :
    ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point,
      (∀ z, radius (O z) = radius z) → ∀ i : Bool, ∀ z : Point, 0 < radius z →
      ‖iteratedFDeriv ℝ n (correction α 1 d O i) z‖ ≤
        potentialFactor α (n+1) M₀ * radius z ^ (-1 - (α + n)) := by
  have h := potential_control ha (n+1) h₀ hu₀
  intro d hd O hO i z hz
  have hs := (exteriorPotential_smooth α hd hO).fderiv_right (m := ∞) (by simp)
  have hv : ‖direction i‖ = 1 := by cases i <;> simp [direction]
  rw [correction_gradient ha hd hO]
  refine (norm_iteratedFDeriv_clm_apply_const hs.contDiffAt (by simp)).trans ?_
  rw [hv,one_mul,norm_iteratedFDeriv_fderiv,
    show (-1:ℝ) - (α+n) = -α - ↑(n+1) by push_cast; ring]
  exact h d hd O hO z hz

theorem correction_derivative (ha : 1 < α) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point,
      (∀ z, radius (O z) = radius z) → ∀ i : Bool, ∀ z : Point, 0 < radius z →
      ‖iteratedFDeriv ℝ n (correction α 1 d O i) z‖ ≤
        B * radius z ^ (-1 - (α + n)) := by
  obtain ⟨M,hM,h⟩ := unit_exists α (n+1)
  exact ⟨_, potentialFactor_pos α (n+1) hM, correction_control ha n hM h⟩

theorem correction_derivative_zero (α : ℝ) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (i : Bool) (n : ℕ)
    {z : Point} (hz : radius z < d/2) :
    iteratedFDeriv ℝ n (correction α 1 d O i) z = 0 := by
  have he : correction α 1 d O i =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [radius_continuous.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    exact correction_zero α 1 hd hO i hy
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  cases n with
  | zero => ext v; simp
  | succ n => rw [iteratedFDeriv_succ_const]; rfl

private theorem mass_control (ha : 1 < α) (n : ℕ) {M₀ : ℝ}
    (h₀ : 0 < M₀) (hu₀ : UnitEstimate α (n+1) M₀) :
    ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point,
      (∀ z, radius (O z) = radius z) → ∀ i : Bool,
      Integrable (iteratedFDeriv ℝ n (correction α 1 d O i)) ∧
      (∫ z, ‖iteratedFDeriv ℝ n (correction α 1 d O i) z‖) ≤ potentialFactor α (n+1) M₀ * farMass (α+n) (d/4) := by
  let B := potentialFactor α (n+1) M₀
  have h := correction_control ha n h₀ hu₀
  intro d hd O hO i
  let F := iteratedFDeriv ℝ n (correction α 1 d O i)
  have ha' : 1 < α + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd' : 0 < d/4 := by positivity
  have hc : Continuous F := (correction_smooth α 1 hd hO i).continuous_iteratedFDeriv (by simp)
  have he (z : Point) (hz : z ∉ exterior (d/4)) : F z = 0 := by
    exact correction_derivative_zero α hd hO i n
      ((le_of_not_gt hz : radius z ≤ d/4).trans_lt (by linarith))
  have hg := Integrable.const_mul (far_integrable ha' hd') B
  have hb : ∀ᵐ z ∂volume.restrict (exterior (d/4)), ‖F z‖ ≤ B * radius z ^ (-1 - (α+n)) := by
    filter_upwards [ae_restrict_mem (exterior_measurable (d/4))] with z hz
    exact h d hd O hO i z (hd'.trans hz)
  have hi : IntegrableOn F (exterior (d/4)) := hg.mono' hc.aestronglyMeasurable hb
  have he' (z : Point) (hz : z ∉ exterior (d/4)) : ‖F z‖ = 0 := by rw [he z hz,norm_zero]
  have hj : IntegrableOn (fun z => ‖F z‖) (exterior (d/4)) := hi.norm
  have hi' : Integrable (fun z => ‖F z‖) := hj.integrable_of_forall_notMem_eq_zero he'
  refine ⟨hi'.mono' hc.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl), ?_⟩
  change (∫ z, ‖F z‖) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he']
  exact (integral_mono_ae hi.norm hg hb).trans_eq (by rw [integral_const_mul,far_integral ha' hd'])

/-- The rate is `d^(1-α-n)` at each fixed order and is independent
of the period and orientation. -/
theorem correction_derivative_mass (ha : 1 < α) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point,
      (∀ z, radius (O z) = radius z) → ∀ i : Bool,
      Integrable (iteratedFDeriv ℝ n (correction α 1 d O i)) ∧
      (∫ z, ‖iteratedFDeriv ℝ n (correction α 1 d O i) z‖) ≤ B * farMass (α+n) (d/4) := by
  obtain ⟨M,hM,h⟩ := unit_exists α (n+1)
  exact ⟨_, potentialFactor_pos α (n+1) hM, mass_control ha n hM h⟩

/-! ### The exterior kernel smooths bounded measurable data -/

private def reflect (x : Point) : Point ≃ᵐ Point where
  toFun z := x-z
  invFun z := x-z
  left_inv z := sub_sub_cancel x z
  right_inv z := sub_sub_cancel x z
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

private theorem reflect_preserves (x : Point) :
    MeasurePreserving (reflect x) volume volume := by
  rw [Measure.volume_eq_prod]
  exact ((volume : Measure ℝ).measurePreserving_sub_left x.1).prod
    ((volume : Measure ℝ).measurePreserving_sub_left x.2)

section BoundedData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Point → E}

omit [NormedSpace ℝ E] in
private theorem local_majorant {β : ℝ} (hβ : 1 < β)
    (hc : Continuous H) (hB : 0 < B)
    (hb : ∀ z, 0 < radius z → ‖H z‖ ≤ B * radius z ^ (-1-β)) :
    ∃ M : Field, Integrable M ∧ ∀ z w : Point, ‖w-z‖ ≤ 1 → ‖H w‖ ≤ M z := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Point) (5 : ℝ)).exists_bound_of_continuousOn
    hc.continuousOn
  let U := Metric.closedBall (0 : Point) 4
  let p := -1-β
  let L : Field := U.indicator (fun _ => |C|)
  let N : Field := (exterior 4).indicator (fun z => (B / (4:ℝ)^p) * radius z ^ p)
  have hL : Integrable L :=
    (integrableOn_const (C := |C|) (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  have hN : Integrable N := IntegrableOn.integrable_indicator
    (Integrable.const_mul (far_integrable hβ (by norm_num : (0:ℝ) < 4)) _)
    (exterior_measurable 4)
  refine ⟨L+N,hL.add hN,fun z w hw => ?_⟩
  rw [Pi.add_apply]
  by_cases hz : radius z ≤ 4
  · have hz' := (norm_le_radius z).trans hz
    have hw' : w ∈ Metric.closedBall (0 : Point) 5 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_le_norm_sub_add w z]
    have hm : z ∈ U := Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz')
    have hn : z ∉ exterior 4 := not_lt.mpr hz
    rw [show L z = |C| from indicator_of_mem hm _, show N z = 0 from indicator_of_notMem hn _,
      add_zero]
    exact (hC _ hw').trans (le_abs_self _)
  · have hz' := lt_of_not_ge hz
    have hq : 0 < radius z/4 := by linarith
    have hw' : radius z/4 ≤ radius w := by
      rw [norm_sub_rev] at hw
      linarith [norm_le_norm_sub_add z w, radius_le_twice z, norm_le_radius w]
    have hL₀ : 0 ≤ L z := indicator_nonneg (fun _ _ => abs_nonneg _) _
    refine le_add_of_nonneg_of_le hL₀ ?_
    rw [show N z = (B / (4:ℝ)^p) * radius z ^ p from
      indicator_of_mem (show z ∈ exterior 4 from hz') _]
    refine (hb w (hq.trans_le hw')).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hq hw' (by linarith : -1-β ≤ 0)) hB.le).trans_eq ?_
    rw [Real.div_rpow (radius_nonneg _) (by norm_num)]
    unfold p
    ring

private def average (H : Point → E) (f : Field) (x : Point) := ∫ y, f y • H (x-y)

private theorem average_integrable (hi : Integrable H)
    (hf : Measurable f) (hA : ∀ x, |f x| ≤ A) (x : Point) :
    Integrable (fun y => f y • H (x-y)) :=
  ((reflect_preserves x).integrable_comp_of_integrable hi).bdd_smul A
    hf.aestronglyMeasurable (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hA y))

private theorem average_deriv [CompleteSpace E] {β : ℝ} (hβ : 1 < β) (hc : ContDiff ℝ 1 H)
    (hi : Integrable H) (hB : 0 < B)
    (hb : ∀ z, 0 < radius z → ‖fderiv ℝ H z‖ ≤ B * radius z ^ (-1-β))
    (hf : Measurable f) (hA : ∀ x, |f x| ≤ A) (x : Point) :
    HasFDerivAt (average H f) (average (fderiv ℝ H) f x) x := by
  obtain ⟨M,hM,hbnd⟩ := local_majorant hβ (hc.continuous_fderiv (by simp)) hB hb
  have hmi : Integrable (fun y => A * M (x-y)) :=
    ((reflect_preserves x).integrable_comp_of_integrable hM).const_mul _
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w y => f y • H (w-y)) (F' := fun w y => f y • fderiv ℝ H (w-y))
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun w => (average_integrable hi hf hA w).aestronglyMeasurable)
    (average_integrable hi hf hA x) ?_ ?_ hmi ?_
  · exact hf.aestronglyMeasurable.smul
      ((hc.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards with y w hw
    have h : ‖w-y-(x-y)‖ ≤ 1 := by
      rw [show w-y-(x-y) = w-x by abel, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hw).le
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hA y) (hbnd _ _ h) (norm_nonneg _) ((abs_nonneg _).trans (hA y))
  · filter_upwards with y w _
    have h : HasFDerivAt (fun w => H (w-y)) (fderiv ℝ H (w-y)) w := by
      simpa using! (hc.differentiable (by simp) (w-y)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).sub (hasFDerivAt_const y w))
    exact h.const_smul (f y)

private theorem average_norm (hi : Integrable H)
    (hf : Measurable f) (hA : ∀ x, |f x| ≤ A) (x : Point) :
    ‖average H f x‖ ≤ A * ∫ z, ‖H z‖ := by
  rw [← (reflect_preserves x).integral_comp' (fun z => ‖H z‖), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (average_integrable hi hf hA x).norm
    (((reflect_preserves x).integrable_comp_of_integrable hi.norm).const_mul A) ?_)
  intro y
  change ‖f y • H (x-y)‖ ≤ A * ‖H (x-y)‖
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)

end BoundedData

private theorem exterior_as_average (α d : ℝ) (O : Point →L[ℝ] Point)
    (f : Field) (i : Bool) :
    (fun x => component i (exteriorVelocity α d O f x)) = average (correction α 1 d O i) f := by
  funext x
  rw [average, ← (reflect_preserves x).integral_comp' (fun y => f y • correction α 1 d O i (x-y))]
  have ht (z : Point) : reflect x z = x-z := rfl
  cases i <;> simp [exteriorVelocity,component,ht,mul_comm]

private theorem average_correction_deriv (ha : 1 < α) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : Measurable f) (hA : ∀ x, |f x| ≤ A)
    (i : Bool) (n : ℕ) (x : Point) :
    let H := iteratedFDeriv ℝ n (correction α 1 d O i)
    HasFDerivAt (average H f) (average (fderiv ℝ H) f x) x := by
  intro H
  obtain ⟨_,_,hi⟩ := correction_derivative_mass ha n
  obtain ⟨B,hB,h⟩ := correction_derivative ha (n+1)
  have hc : ContDiff ℝ 1 H := (correction_smooth α 1 hd hO i).iteratedFDeriv_right (by simp)
  refine average_deriv (β := α + ↑(n+1))
    (by linarith [Nat.cast_nonneg (α := ℝ) (n+1)]) hc
    (hi d hd O hO i).1 hB ?_ hf hA x
  intro z hz
  rw [show ‖fderiv ℝ H z‖ = ‖iteratedFDeriv ℝ (n+1) (correction α 1 d O i) z‖ from
    norm_fderiv_iteratedFDeriv]
  exact h d hd O hO i z hz

private theorem exterior_iterated (ha : 1 < α) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : Measurable f) (hA : ∀ x, |f x| ≤ A)
    (i : Bool) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => component i (exteriorVelocity α d O f x)) =
      average (iteratedFDeriv ℝ n (correction α 1 d O i)) f := by
  induction n with
  | zero =>
    funext x
    let L := (continuousMultilinearCurryFin0 ℝ Point ℝ).symm.toContinuousLinearEquiv
    rw [exterior_as_average, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    change L (∫ y, f y • correction α 1 d O i (x-y)) =
      ∫ y, f y • L (correction α 1 d O i (x-y))
    rw [← L.integral_comp_comm]
    simp only [map_smul]
  | succ n ih =>
    funext x
    let H := iteratedFDeriv ℝ n (correction α 1 d O i)
    let L := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => Point) ℝ).symm.toContinuousLinearEquiv
    rw [iteratedFDeriv_succ_eq_comp_left,ih, Function.comp_apply,
      (average_correction_deriv ha hd hO hf hA i n x).fderiv,
      iteratedFDeriv_succ_eq_comp_left]
    change L (∫ y, f y • fderiv ℝ H (x-y)) = ∫ y, f y • L (fderiv ℝ H (x-y))
    have he := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
      (E := Point →L[ℝ] (Point [×n]→L[ℝ] ℝ)) (F := Point [×(n+1)]→L[ℝ] ℝ)
      (μ := (volume : Measure Point)) L (fun y => f y • fderiv ℝ H (x-y))
    exact he.symm.trans (integral_congr_ae (Eventually.of_forall fun y =>
      L.map_smul (f y) (fderiv ℝ H (x-y))))

theorem exterior_smooth (ha : 1 < α) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : Measurable f) (hA : ∀ x, |f x| ≤ A) :
    ContDiff ℝ ∞ (exteriorVelocity α d O f) := by
  have h (i : Bool) : ContDiff ℝ ∞ (fun x => component i (exteriorVelocity α d O f x)) := by
    apply contDiff_of_differentiable_iteratedFDeriv
    intro n _
    rw [exterior_iterated ha hd hO hf hA i n]
    exact fun x => (average_correction_deriv ha hd hO hf hA i n x).differentiableAt
  exact (h false).prodMk (h true)

private theorem derivative_control (ha : 1 < α) (n : ℕ) {M₀ : ℝ}
    (h₀ : 0 < M₀) (hu₀ : UnitEstimate α (n+1) M₀) :
    ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point,
      (∀ z, radius (O z) = radius z) → ∀ f : Field, Measurable f →
      ∀ A : ℝ, (∀ x, |f x| ≤ A) → ∀ i : Bool, ∀ x : Point,
      ‖iteratedFDeriv ℝ n (fun y => component i (exteriorVelocity α d O f y)) x‖ ≤
        A * (potentialFactor α (n+1) M₀ * farMass (α+n) (d/4)) := by
  have hb := mass_control ha n h₀ hu₀
  intro d hd O hO f hf A hA i x
  rw [exterior_iterated ha hd hO hf hA i n]
  exact (average_norm (hb d hd O hO i).1 hf hA x).trans
    (mul_le_mul_of_nonneg_left (hb d hd O hO i).2 ((abs_nonneg _).trans (hA 0)))

/-- No derivatives of the input appear. At order n the estimate is
bounded by a constant depending on α and n times A d^(1-α-n). -/
theorem exterior_derivative_bound (ha : 1 < α) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point,
      (∀ z, radius (O z) = radius z) → ∀ f : Field, Measurable f →
      ∀ A : ℝ, (∀ x, |f x| ≤ A) → ∀ i : Bool, ∀ x : Point,
      ‖iteratedFDeriv ℝ n (fun y => component i (exteriorVelocity α d O f y)) x‖ ≤
        A * (B * farMass (α+n) (d/4)) := by
  obtain ⟨M,hM,h⟩ := unit_exists α (n+1)
  exact ⟨_, potentialFactor_pos α (n+1) hM, derivative_control ha n hM h⟩

/-- Move a spatial derivative of the exterior field onto the smooth
correction. This is valid for bounded measurable scalar profiles. -/
theorem exterior_fderiv (ha : 1 < α) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : Measurable f) (hA : ∀ x, |f x| ≤ A)
    (i : Bool) (x v : Point) :
    fderiv ℝ (fun w => component i (exteriorVelocity α d O f w)) x v =
      ∫ y, f y * fderiv ℝ (correction α 1 d O i) (x-y) v := by
  obtain ⟨_,_,h⟩ := correction_derivative_mass ha 1
  have hi := average_integrable (h d hd O hO i).1 hf hA x
  let g : Field := fun w => component i (exteriorVelocity α d O f w)
  change fderiv ℝ g x v = _
  rw [show fderiv ℝ g x v = iteratedFDeriv ℝ 1 g x (fun _ => v) by
    rw [iteratedFDeriv_one_apply]]
  unfold g
  rw [exterior_iterated ha hd hO hf hA, average, ContinuousMultilinearMap.integral_apply hi]
  simp only [_root_.smul_apply, smul_eq_mul, iteratedFDeriv_one_apply]

private theorem correction_trace (ha : 1 < α) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (z : Point) :
    fderiv ℝ (correction α 1 d O false) z (1,0) =
      -fderiv ℝ (correction α 1 d O true) z (0,1) := by
  have h := exteriorPotential_smooth α hd hO
  have h' := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have he (i : Bool) (v : Point) :
      fderiv ℝ (correction α 1 d O i) z v =
        fderiv ℝ (fderiv ℝ (exteriorPotential α d O)) z v (direction i) := by
    rw [correction_gradient ha hd hO i,
      fderiv_clm_apply h' (differentiableAt_const (c := direction i))]
    simp
  have hv : direction false = -((0,1) : Point) := by simp [direction]
  rw [he false, he true, hv, map_neg, (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq]
  rfl

theorem exterior_incompressible (ha : 1 < α) (hd : 0 < d)
    (hO : ∀ z, radius (O z) = radius z) (hf : Measurable f) (hA : ∀ x, |f x| ≤ A) :
    FourierDeriv.divergence (exteriorVelocity α d O f) = 0 := by
  funext x
  change fderiv ℝ (fun w => component false (exteriorVelocity α d O f w)) x (1,0) +
    fderiv ℝ (fun w => component true (exteriorVelocity α d O f w)) x (0,1) = 0
  rw [exterior_fderiv ha hd hO hf hA, exterior_fderiv ha hd hO hf hA]
  simp_rw [correction_trace ha hd hO, mul_neg, integral_neg, neg_add_cancel]

theorem exterior_periodic (α d : ℝ) (O : Point →L[ℝ] Point)
    (hf : Periodic f) : Periodic (exteriorVelocity α d O f) := by
  intro x k
  have he (z : Point) : f (x + lattice k - z) = f (x-z) := by
    rw [show x + lattice k - z = x-z + lattice k by abel, hf]
  simp_rw [exteriorVelocity, he]

theorem exterior_symmetry (α d : ℝ) (O : Point →L[ℝ] Point)
    (he : ∀ y, f (-y) = f y) (x : Point) :
    exteriorVelocity α d O f (-x) = -exteriorVelocity α d O f x := by
  have hp : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hm : ContDiff ℝ 1 (mask d O) :=
    (square_smooth.of_le (by simp)).comp (d⁻¹ • O).contDiff
  have hs (z : Point) : mask d O (-z) = mask d O z := by
    simp only [mask, Function.comp_apply, map_neg, square_even]
  have ho (i : Bool) (z : Point) :
      correction α 1 d O i (-z) = -correction α 1 d O i z := by
    simp only [correction, Pi.sub_apply, scaled_odd hm hs,
      scaled_odd (χ := 1) contDiff_const (fun _ => rfl)]
    abel
  have h (i : Bool) : (∫ z, correction α 1 d O i z * f (-x-z)) =
      - ∫ z, correction α 1 d O i z * f (x-z) := by
    rw [← hp.integral_comp measurableEmbedding_neg (fun z => correction α 1 d O i z * f (-x-z))]
    have ht (z : Point) : -x - -z = -(x-z) := by abel
    simp_rw [ho,ht,he,neg_mul,integral_neg]
  exact Prod.ext (h false) (h true)


/-! ### Derivative estimates for the uncut kernel away from the pole -/

/-- One component of the physical kernel with its signed Fourier normalization. -/
def physicalKernel (α : ℝ) (i : Bool) : Field := scaled α 1 1 i

theorem physicalKernel_eq (α : ℝ) (i : Bool) (z : Point) :
    physicalKernel α i z = PV.coefficient α * component i (kernel α z) := by
  have he : localized α 1 z = kernel α z := by
    simpa using (localized_of_const (χ := 1) (z := z) (c := 1) α EventuallyEq.rfl)
  rw [physicalKernel,scaled,Real.one_rpow,one_mul,he]

theorem physicalKernel_smoothAt (α : ℝ) (i : Bool) {z : Point} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (physicalKernel α i) z :=
  scaled_smoothAt α 1 (χ := 1) contDiff_const i hz

theorem correction_eq_physical (α : ℝ) (hd : 0 < d) (hO : ∀ z, radius (O z) = radius z)
    (i : Bool) {z : Point} (hz : 2*d < radius z) :
    correction α 1 d O i =ᶠ[𝓝 z] physicalKernel α i := by
  filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  have he : scaled α 1 (mask d O) i y = 0 := by
    rw [scaled,mask_outer hd hO hy]
    simp [component]
  rw [correction,Pi.sub_apply,he,sub_zero,physicalKernel]

theorem physicalKernel_derivative (ha : 1 < α) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : Bool, ∀ z : Point, 0 < radius z →
      ‖iteratedFDeriv ℝ n (physicalKernel α i) z‖ ≤ B * radius z ^ (-1 - (α+n)) := by
  obtain ⟨B,hB,h⟩ := correction_derivative ha n
  refine ⟨B,hB,fun i z hz => ?_⟩
  let O := ContinuousLinearMap.id ℝ Point
  have hO : ∀ z, radius (O z) = radius z := fun _ => rfl
  have hd : 0 < radius z / 4 := by positivity
  have he := correction_eq_physical α hd hO i (z := z) (by linarith)
  rw [← (he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact h _ hd O hO i z hz

theorem physicalKernel_fderiv_bound (ha : 1 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : Bool, ∀ z : Point, 0 < radius z →
      ‖fderiv ℝ (physicalKernel α i) z‖ ≤ B * radius z ^ (-2-α) := by
  obtain ⟨B,hB,h⟩ := physicalKernel_derivative ha 1
  refine ⟨B,hB,fun i z hz => ?_⟩
  have hi := h i z hz
  rw [norm_iteratedFDeriv_one, show (-1:ℝ)-(α+((1:ℕ):ℝ)) = -2-α by push_cast; ring] at hi
  exact hi

theorem physicalKernel_second_bound (ha : 1 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : Bool, ∀ z : Point, 0 < radius z →
      ‖fderiv ℝ (fderiv ℝ (physicalKernel α i)) z‖ ≤ B * radius z ^ (-3-α) := by
  obtain ⟨B,hB,h⟩ := physicalKernel_derivative ha 2
  refine ⟨B,hB,fun i z hz => ?_⟩
  have hi := h i z hz
  have he : ‖iteratedFDeriv ℝ 2 (physicalKernel α i) z‖ =
      ‖fderiv ℝ (fderiv ℝ (physicalKernel α i)) z‖ :=
    (norm_iteratedFDeriv_fderiv (n := 1)).symm.trans (norm_iteratedFDeriv_one _)
  rw [he,show (-1:ℝ)-(α+((2:ℕ):ℝ)) = -3-α by push_cast; ring] at hi
  exact hi

theorem physicalKernel_derivative_mass (ha : 1 < α) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : Bool, ∀ R : ℝ, 0 < R →
      IntegrableOn (iteratedFDeriv ℝ n (physicalKernel α i)) (exterior R) ∧
      (∫ z in exterior R, ‖iteratedFDeriv ℝ n (physicalKernel α i) z‖) ≤
        B * farMass (α+n) R := by
  obtain ⟨B,hB,h⟩ := physicalKernel_derivative ha n
  obtain ⟨_,_,hc⟩ := correction_derivative_mass ha n
  refine ⟨B,hB,fun i R hR => ?_⟩
  have ha' : 1 < α + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let O := ContinuousLinearMap.id ℝ Point
  have hO : ∀ z, radius (O z) = radius z := fun _ => rfl
  have hd : 0 < R / 4 := by positivity
  have hi : IntegrableOn (iteratedFDeriv ℝ n (physicalKernel α i)) (exterior R) := by
    refine ((hc _ hd O hO i).1.integrableOn).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem (exterior_measurable R)] with z hz
    have he := correction_eq_physical α hd hO i (z := z)
      (lt_trans (by linarith : 2 * (R/4) < R) hz)
    exact (he.iteratedFDeriv ℝ n).eq_of_nhds
  refine ⟨hi, (integral_mono_ae hi.norm (Integrable.const_mul (far_integrable ha' hR) B)
    ?_).trans_eq (by rw [integral_const_mul,far_integral ha' hR])⟩
  filter_upwards [ae_restrict_mem (exterior_measurable R)] with z hz
  exact h i z (hR.trans hz)

theorem velocity_odd (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (he : ∀ y, f (-y) = f y) (x : Point) :
    velocity α f (-x) = -velocity α f x := by
  have h (i : Bool) := action_odd (full_bound ha hb zero_lt_one i) he x
  simp only [action_full ha hb _ hf, Real.one_rpow, one_mul] at h
  exact Prod.ext (h false) (h true)

private theorem scaled_control (ha : 1 < α) (n : ℕ) {M₀ : ℝ}
    (h₀ : 0 < M₀) (hu₀ : UnitEstimate α (n+1) M₀) :
    ∀ δ : ℝ, 0 < δ → ∀ d : ℝ, 0 < d →
      ∀ O : Point →L[ℝ] Point, (∀ z, radius (O z) = radius z) →
      ∀ f : Field, Measurable f → ∀ ν : ℝ, (∀ x, |f x| ≤ ν * δ ^ α) →
      ∀ i : Bool, ∀ x : Point,
      δ ^ ((n : ℝ)-1) *
          ‖iteratedFDeriv ℝ n (fun y => component i (exteriorVelocity α (δ*d) O f y)) x‖ ≤
        velocityFactor α n M₀ * ν * d ^ (1-α-n) := by
  let β : ℝ := α + n
  let B := potentialFactor α (n+1) M₀
  have h := derivative_control ha n h₀ hu₀
  intro δ hδ d hd O hO f hf ν hν i x
  have he : farMass β (δ*d/4) =
      (δ ^ (1-β) * d ^ (1-β)) * farMass β (1/4) := by
    rw [farMass,farMass,show δ*d/4 = (δ*d)*(1/4) by ring,
      Real.mul_rpow (mul_nonneg hδ.le hd.le) (by norm_num), Real.mul_rpow hδ.le hd.le]
    ring
  have hc : δ ^ ((n:ℝ)-1) * δ ^ α * δ ^ (1-β) = 1 := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, show (n:ℝ)-1 + α + (1-β) = 0 by
      unfold β; ring, Real.rpow_zero]
  refine (mul_le_mul_of_nonneg_left
    (h _ (mul_pos hδ hd) O hO f hf _ hν i x) (Real.rpow_nonneg hδ.le _)).trans_eq ?_
  rw [he, show 1-α-(n:ℝ) = 1-β by unfold β; ring]
  calc
    _ = (B * farMass β (1/4) * ν * d ^ (1-β)) *
          (δ ^ ((n:ℝ)-1) * δ ^ α * δ ^ (1-β)) := by ring
    _ = _ := by rw [hc,mul_one]; rfl

/-- Scaled estimate for the exterior velocity induced by a strip
whose physical width is δ and whose cutoff radius is δd. The input
may be merely bounded and measurable. The constant is independent
of δ, d, the orientation, and the input. -/
theorem exterior_scaled (ha : 1 < α) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ d : ℝ, 0 < d →
      ∀ O : Point →L[ℝ] Point, (∀ z, radius (O z) = radius z) →
      ∀ f : Field, Measurable f → ∀ ν : ℝ, (∀ x, |f x| ≤ ν * δ ^ α) →
      ∀ i : Bool, ∀ x : Point,
      δ ^ ((n : ℝ)-1) *
          ‖iteratedFDeriv ℝ n (fun y => component i (exteriorVelocity α (δ*d) O f y)) x‖ ≤
        C * ν * d ^ (1-α-n) := by
  obtain ⟨M,hM,h⟩ := unit_exists α (n+1)
  exact ⟨_, velocityFactor_pos ha n hM, scaled_control ha n hM h⟩

private theorem plateau_control (ha : 1 < α) (hb : α < 2) (n : ℕ) {M₀ : ℝ}
    (h₀ : 0 < M₀) (hu₀ : UnitEstimate α (n+1) M₀) :
    ∀ δ : ℝ, 0 < δ → ∀ f : Field, SmoothPeriodic f →
      ∀ ν : ℝ, (∀ y, |f y| ≤ ν * δ ^ α) → ∀ x : Point,
      (∀ y : Point, radius (y - x) ≤ δ/4 → f y = f x) → ∀ i : Bool,
      δ ^ ((n : ℝ) - 1) *
          ‖iteratedFDeriv ℝ n (fun y => component i (velocity α f y)) x‖ ≤
        velocityFactor α n M₀ * (1/32 : ℝ) ^ (1-α-n) * ν := by
  have h := scaled_control ha n h₀ hu₀
  intro δ hδ f hf ν hν x hx i
  let O := ContinuousLinearMap.id ℝ Point
  have hO : ∀ z, radius (O z) = radius z := fun _ => rfl
  let d : ℝ := δ * (1/32)
  have hd : 0 < d := by unfold d; positivity
  have he : velocity α f =ᶠ[𝓝 x] exteriorVelocity α d O f := by
    rw [exteriorVelocity_eq ha hb hd hO hf]
    filter_upwards [Metric.ball_mem_nhds x (show 0 < δ/16 by positivity)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hz : ∀ z, radius z ≤ 2*d → (fun w => f w - f x) (y-z) = 0 := by
      intro z hZ
      apply sub_eq_zero.mpr
      apply hx
      refine (radius_le_twice _).trans ?_
      rw [show y-z-x = y-x-z by abel]
      unfold d at hZ
      linarith only [hy, norm_sub_le (y-x) z, norm_le_radius z, hZ]
    have hv (j : Bool) : action (scaled α 1 (mask d O) j) f y = 0 := by
      simpa only [action, sub_sub_sub_cancel_right] using
        square_separated (f := fun w => f w - f x) α 1 hd hO j y hz
    have ht : squareVelocity α d O f y = 0 := Prod.ext (hv false) (hv true)
    rw [Pi.sub_apply, ht, sub_zero]
  have hg : (fun y => component i (velocity α f y)) =ᶠ[𝓝 x]
      (fun y => component i (exteriorVelocity α d O f y)) := by
    filter_upwards [he] with y hy
    rw [hy]
  rw [(hg.iteratedFDeriv ℝ n).eq_of_nhds]
  exact (h δ hδ (1/32) (by norm_num) O hO f hf.1.continuous.measurable ν hν i x).trans_eq
    (by ring)

/-- A fixed-order estimate for the full periodic velocity on an old plateau.
The derivative bound is independent of all derivatives of the input. -/
theorem plateau_scaled (ha : 1 < α) (hb : α < 2) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ f : Field, SmoothPeriodic f →
      ∀ ν : ℝ, (∀ y, |f y| ≤ ν * δ ^ α) → ∀ x : Point,
      (∀ y : Point, radius (y - x) ≤ δ/4 → f y = f x) → ∀ i : Bool,
      δ ^ ((n : ℝ) - 1) *
          ‖iteratedFDeriv ℝ n (fun y => component i (velocity α f y)) x‖ ≤ C * ν := by
  obtain ⟨M,hM,h⟩ := unit_exists α (n+1)
  exact ⟨_, mul_pos (velocityFactor_pos ha n hM) (by positivity), plateau_control ha hb n hM h⟩

end GsqgSingular.PV.Convolution

/-! ### Gevrey bounds for the explicit localized potential -/

open scoped Topology
namespace GsqgSingular.PV.Convolution.Growth

private def hol (z : ℂ) := Complex.exp (-z⁻¹)

private theorem hol_analytic (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (iteratedDeriv n hol) z := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    unfold hol
    exact ((analyticAt_id.inv hz).neg).cexp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private theorem glue_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n expNegInvGlue x = (iteratedDeriv n hol x).re := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, expNegInvGlue, ite_eq_right (not_le.mpr hx), hol,
      ← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  | succ n ih =>
    have he : iteratedDeriv n expNegInvGlue =ᶠ[𝓝 x]
        fun t : ℝ => (iteratedDeriv n hol t).re := by
      filter_upwards [lt_mem_nhds hx] with t ht using ih ht
    rw [iteratedDeriv_succ, iteratedDeriv_succ, he.deriv_eq]
    exact (hol_analytic n (Complex.ofReal_ne_zero.mpr hx.ne')).differentiableAt.hasDerivAt.real_of_complex.deriv

private theorem glue_zero (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    iteratedDeriv n expNegInvGlue x = 0 := by
  have he : EqOn (iteratedDeriv n expNegInvGlue) (fun _ => 0) (Iio (0:ℝ)) := by
    intro y hy
    have hz : expNegInvGlue =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds hy] with z hz using expNegInvGlue.zero_of_nonpos hz.le
    rw [hz.iteratedDeriv_eq n]
    simp
  have hc : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  exact he.closure (hc.continuous_iteratedDeriv n (by simp))
    continuous_const (by rw [closure_Iio]; exact hx : x ∈ closure (Iio (0:ℝ)))

private theorem hol_bound {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : ‖z-x‖ ≤ x/2) :
    z ≠ 0 ∧ ‖hol z‖ ≤ Real.exp (-(2/(9*x))) := by
  have hx' : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg hx.le
  have hb : x/2 ≤ z.re := by
    have ht := (Complex.re_le_norm ((x:ℂ)-z)).trans ((norm_sub_rev _ _).le.trans hz)
    rw [Complex.sub_re, Complex.ofReal_re] at ht
    linarith
  have hn : z ≠ 0 := by
    intro h
    rw [h,Complex.zero_re] at hb
    linarith
  refine ⟨hn, ?_⟩
  have hu : ‖z‖ ≤ 3*x/2 :=
    (norm_le_norm_sub_add z (x:ℂ)).trans (by rw [hx']; linarith)
  rw [hol, Complex.norm_exp, Complex.neg_re, Real.exp_le_exp, neg_le_neg_iff, Complex.inv_re,
    Complex.normSq_eq_norm_sq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg z) hu 2, mul_le_mul_of_nonneg_right hb hx.le]

def weight (n : ℕ) : ℝ := (n.factorial : ℝ)^2

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem glue_bound (x : ℝ) (n : ℕ) :
    |iteratedDeriv n expNegInvGlue x| ≤ 9^n * weight n := by
  by_cases hx : x ≤ 0
  · rw [glue_zero n hx,abs_zero]
    exact (mul_pos (by positivity) (weight_pos _)).le
  replace hx : 0 < x := lt_of_not_ge hx
  have hd : DifferentiableOn ℂ hol (Metric.closedBall (x:ℂ) (x/2)) := by
    intro z hz
    have hz' := (hol_bound hx (mem_closedBall_iff_norm.mp hz)).1
    have ha := hol_analytic 0 hz'
    rw [iteratedDeriv_zero] at ha
    exact ha.differentiableAt.differentiableWithinAt
  have hi := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity)
    (hd.diffContOnCl_ball (Subset.refl _)) (fun _ hz =>
      (hol_bound hx (mem_sphere_iff_norm.mp hz).le).2)
  rw [glue_deriv n hx]
  refine ((Complex.abs_re_le_norm _).trans hi).trans ?_
  let a : ℝ := 2 / (9*x)
  have ha : 0 < a := by unfold a; positivity
  have h := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp a ha.le n)
  have hw : a^n * Real.exp (-a) ≤ (n.factorial : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  calc
    _ = 9^n * (n.factorial : ℝ) * (a^n * Real.exp (-a)) := by
      have hq : 9 * a * (x/2) = 1 := by unfold a; field_simp
      rw [div_eq_iff (by positivity)]
      change (n.factorial:ℝ) * Real.exp (-a) = _
      calc
        _ = (n.factorial:ℝ) * Real.exp (-a) * (9*a*(x/2))^n := by rw [hq,one_pow,mul_one]
        _ = _ := by simp only [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by unfold weight; ring)

private theorem choose_weight {n i : ℕ} (h : i ≤ n) :
    (n.choose i : ℝ) * weight i * weight (n-i) ≤ weight n := by
  have h₁ : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n-i).factorial : ℝ) = (n.factorial : ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have h₂ : 1 ≤ (n.choose i : ℝ) := by exact_mod_cast (show 1 ≤ n.choose i from Nat.choose_pos h)
  have h₃ : (n.choose i : ℝ) ≤ (n.choose i : ℝ)^2 := by nlinarith
  unfold weight
  rw [← h₁, mul_pow, mul_pow]
  gcongr

private def den (x : ℝ) := expNegInvGlue x + expNegInvGlue (1-x)
private def low : ℝ := expNegInvGlue (1/2)
private def rat : ℝ := low / (low + 2)
private def rate : ℝ := 9 / rat

private theorem low_pos : 0 < low := expNegInvGlue.pos_of_pos (by norm_num)
private theorem rat_pos : 0 < rat := div_pos low_pos (add_pos low_pos zero_lt_two)
private theorem rate_pos : 0 < rate := div_pos (by norm_num) rat_pos

private theorem den_lower (x : ℝ) : low ≤ den x := by
  rcases le_total (1/2) x with h|h
  · exact (expNegInvGlue.monotone h).trans (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  · exact (expNegInvGlue.monotone (show 1/2 ≤ 1-x by linarith)).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

private theorem den_smooth : ContDiff ℝ ∞ den :=
  expNegInvGlue.contDiff.add
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem den_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv n den x| ≤ 2 * (9^n * weight n) := by
  have h₁ : ContDiff ℝ n expNegInvGlue := expNegInvGlue.contDiff
  have h₂ : ContDiff ℝ n (fun t => expNegInvGlue (1-t)) :=
    h₁.comp (contDiff_const.sub contDiff_id)
  change |iteratedDeriv n (expNegInvGlue + (fun t => expNegInvGlue (1-t))) x| ≤ _
  rw [iteratedDeriv_add h₁.contDiffAt h₂.contDiffAt, iteratedDeriv_comp_const_sub]
  simp only [smul_eq_mul,two_mul]
  refine (abs_add_le _ _).trans (add_le_add (glue_bound _ _) ?_)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact glue_bound _ _

private theorem rat_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, 2 * rat^(i+1) ≤ low := by
  induction n with
  | zero => simpa using low_pos.le
  | succ n ih =>
    rw [Finset.sum_range_succ']
    calc
      _ = (∑ i ∈ Finset.range n, 2 * rat^(i+1)) * rat + 2*rat := by
        rw [Finset.sum_mul]
        simp only [pow_succ,pow_zero,mul_one, ← mul_assoc]
      _ ≤ low * rat + 2*rat := by gcongr; exact rat_pos.le
      _ = low := by rw [← add_mul, rat, mul_div_cancel₀ _ (add_pos low_pos zero_lt_two).ne']

private theorem inv_smooth : ContDiff ℝ ∞ (fun t => (den t)⁻¹) :=
  den_smooth.inv (fun t => (low_pos.trans_le (den_lower t)).ne')

private theorem term {n j : ℕ} (hj : j ≤ n) (x : ℝ)
    (ih : |iteratedDeriv (n-j) (fun t => (den t)⁻¹) x| ≤
      low⁻¹ * rate^(n-j) * weight (n-j)) :
    |(n.choose j : ℝ) * iteratedDeriv j den x * iteratedDeriv (n-j) (fun t => (den t)⁻¹) x| ≤
        2 * rat^j * (low⁻¹ * rate^n * weight n) := by
  have ha := low_pos
  have hb := rate_pos
  have hc := rat_pos
  have hm : 9^j * rate^(n-j) = rat^j * rate^n := by
    conv_rhs => rw [← Nat.add_sub_of_le hj, pow_add, ← mul_assoc, ← mul_pow,
      show rat * rate = 9 by rw [rate, mul_div_cancel₀ _ hc.ne']]
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (den_bound _ _) (Nat.cast_nonneg _)) ih
    (abs_nonneg _) (by unfold weight; positivity)).trans ?_
  calc
    _ = 2 * low⁻¹ * (9^j * rate^(n-j)) *
        ((n.choose j : ℝ) * weight j * weight (n-j)) := by ring
    _ ≤ _ := by
      rw [hm]
      exact (mul_le_mul_of_nonneg_left (choose_weight hj) (by positivity)).trans_eq (by ring)

private theorem inv_bound (x : ℝ) (n : ℕ) :
    |iteratedDeriv n (fun t => (den t)⁻¹) x| ≤ low⁻¹ * rate^n * weight n := by
  have hd := low_pos.trans_le (den_lower x)
  have hp := low_pos
  have hr := rate_pos
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [iteratedDeriv_zero,abs_inv,abs_of_pos hd,pow_zero,weight,Nat.factorial_zero,
        Nat.cast_one,one_pow,mul_one]
      exact inv_anti₀ hp (den_lower x)
    let f : ℝ → ℝ := fun t => (den t)⁻¹
    have he : den * f = (fun _ => (1:ℝ)) := by
      funext t
      exact mul_inv_cancel₀ (low_pos.trans_le (den_lower t)).ne'
    have h : 0 = iteratedDeriv n (den * f) x := by rw [he,iteratedDeriv_const,ite_eq_right hn]
    have h₁ : ContDiff ℝ n den := den_smooth.of_le (by simp)
    have h₂ : ContDiff ℝ n f := inv_smooth.of_le (by simp)
    rw [iteratedDeriv_mul h₁.contDiffAt h₂.contDiffAt, Finset.sum_range_succ',
      Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,Nat.sub_zero] at h
    rw [add_comm] at h
    have eq := eq_neg_of_add_eq_zero_left h.symm
    let B := low⁻¹ * rate^n * weight n
    have hB : 0 ≤ B := by unfold B weight; positivity
    apply (mul_le_mul_iff_right₀ hd).mp
    change den x * |iteratedDeriv n f x| ≤ den x * B
    rw [← abs_of_pos hd, ← abs_mul, eq, abs_neg, abs_of_pos hd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun i => 2 * rat^(i+1) * B) ?_).trans ?_
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      exact term hi' x (ih _ (by omega))
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((rat_sum n).trans (den_lower x)) hB


section Algebra
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E} {f g : E → ℝ}

/-- Pointwise bounds on an open set with constants uniform in derivative order. -/
def Gevrey (U : Set E) (f : E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, ∀ x ∈ U,
    ‖iteratedFDeriv ℝ n f x‖ ≤ A * B^n * weight n

theorem Gevrey.restrict (h : Gevrey U f) (hs : V ⊆ U) : Gevrey V f := by
  obtain ⟨hf,A,B,hA,hB,h⟩ := h
  exact ⟨hf.mono hs,A,B,hA,hB,fun n x hx => h n x (hs hx)⟩

theorem Gevrey.const (U : Set E) (c : ℝ) : Gevrey U (fun _ => c) := by
  refine ⟨contDiffOn_const, 1+|c|, 1, by positivity, zero_lt_one, fun n x _ => ?_⟩
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    simp [weight]
  | succ n =>
    rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
    unfold weight
    positivity

theorem Gevrey.sub (hU : IsOpen U) (hf : Gevrey U f) (hg : Gevrey U g) :
    Gevrey U (f - g) := by
  obtain ⟨hf,A,B,hA,hB,h⟩ := hf
  obtain ⟨hg,C,D,hC,hD,k⟩ := hg
  refine ⟨hf.sub hg,A+C,B+D,by positivity,by positivity,fun n x hx => ?_⟩
  have h₁ := (hf.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)).contDiffAt (hU.mem_nhds hx)
  have h₂ := (hg.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)).contDiffAt (hU.mem_nhds hx)
  rw [iteratedFDeriv_sub_apply h₁ h₂]
  refine (norm_sub_le _ _).trans ((add_le_add (h n x hx) (k n x hx)).trans ?_)
  rw [add_mul,add_mul]
  have hw := weight_pos n
  gcongr <;> linarith

theorem Gevrey.mul (hU : IsOpen U) (hf : Gevrey U f) (hg : Gevrey U g) :
    Gevrey U (f * g) := by
  obtain ⟨hf,A,B,hA,hB,h⟩ := hf
  obtain ⟨hg,C,D,hC,hD,k⟩ := hg
  refine ⟨hf.mul hg,A*C,2*(B+D),by positivity,by positivity,fun n x hx => ?_⟩
  have he (i : ℕ) (u : E → ℝ) :
      iteratedFDerivWithin ℝ i u U x = iteratedFDeriv ℝ i u x :=
    iteratedFDerivWithin_of_isOpen _ hU hx
  have hp := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx
    (show (n:ℕ∞ω) ≤ ∞ by simp)
  simp only [he] at hp
  let M := A*C*(B+D)^n*weight n
  have hm : 0 < M := by unfold M weight; positivity
  refine hp.trans ((Finset.sum_le_sum (g := fun _ => M) ?_).trans ?_)
  · intro i hi
    have hi' := Finset.mem_range_succ_iff.mp hi
    have hw := weight_pos i
    have ht := weight_pos (n-i)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (h i x hx) (Nat.cast_nonneg _))
      (k (n-i) x hx) (norm_nonneg _) (by positivity)).trans ?_
    have hbd : B^i * D^(n-i) ≤ (B+D)^n := by
      conv_rhs => rw [← Nat.add_sub_of_le hi',pow_add]
      gcongr <;> linarith
    refine (le_of_eq ?_).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hbd (show 0 ≤ A*C by positivity))
        (choose_weight hi') (by positivity) (by positivity))
    ring
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hn : ((n+1:ℕ):ℝ) ≤ 2^n := by
      exact_mod_cast (show n+1 ≤ (2:ℕ)^n from Nat.lt_two_pow_self)
    exact (mul_le_mul_of_nonneg_right hn hm.le).trans_eq (by unfold M; rw [mul_pow]; ring)

theorem Gevrey.linear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : Gevrey univ f) (L : F →L[ℝ] E) :
    Gevrey univ (f ∘ L) := by
  obtain ⟨hf,A,B,hA,hB,h⟩ := hf
  have hs := contDiffOn_univ.mp hf
  refine ⟨(hs.comp L.contDiff).contDiffOn,A,B*(1+‖L‖),hA,by positivity,
    fun n x _ => ?_⟩
  rw [L.iteratedFDeriv_comp_right hs x (by simp)]
  have hk := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n f (L x)) (fun _ => L)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hk
  have hw := weight_pos n
  refine (hk.trans (mul_le_mul (h n (L x) (mem_univ _))
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) n)
    (by positivity) (by positivity))).trans_eq ?_
  rw [mul_pow]
  ring

end Algebra

theorem smoothTransition_gevrey : Gevrey univ Real.smoothTransition := by
  have h₁ : Gevrey univ expNegInvGlue := by
    refine ⟨expNegInvGlue.contDiff.contDiffOn,1,9,by norm_num,by norm_num,fun n x _ => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,one_mul]
    exact glue_bound _ _
  have h₂ : Gevrey univ (fun x => (den x)⁻¹) := by
    refine ⟨inv_smooth.contDiffOn,low⁻¹,rate,inv_pos.mpr low_pos,rate_pos,fun n x _ => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact inv_bound _ _
  rw [show Real.smoothTransition = expNegInvGlue * (fun x => (den x)⁻¹) by
    funext x
    exact div_eq_mul_inv _ _]
  exact Gevrey.mul isOpen_univ h₁ h₂

theorem taper_gevrey : Gevrey univ taper := by
  obtain ⟨_,A,B,hA,hB,h⟩ := smoothTransition_gevrey
  have hk (x : ℝ) (n : ℕ) : |iteratedDeriv n Real.smoothTransition x| ≤ A * B^n * weight n := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using h n x (mem_univ _)
  have hp (c : ℝ) (hc : |c| = 2) :
      Gevrey univ (fun t => Real.smoothTransition (2+c*t)) := by
    have hs : ContDiff ℝ ∞ (fun t => Real.smoothTransition (2+t)) := by fun_prop
    refine ⟨(show ContDiff ℝ ∞ (fun t => Real.smoothTransition (2+c*t)) by
      fun_prop).contDiffOn,A,2*B,hA,by positivity,fun n x _ => ?_⟩
    have hs' : ContDiff ℝ n (fun t => Real.smoothTransition (2+t)) := hs.of_le (by simp)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,
      iteratedDeriv_comp_const_mul hs' c, iteratedDeriv_comp_const_add,abs_mul,abs_pow,hc]
    exact (mul_le_mul_of_nonneg_left (hk _ n) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  rw [show taper = (fun t => Real.smoothTransition (2+(-2)*t)) *
      (fun t => Real.smoothTransition (2+2*t)) by
    funext t
    simp [taper,sub_eq_add_neg]]
  exact Gevrey.mul isOpen_univ (hp _ (by norm_num)) (hp _ (by norm_num))

theorem square_gevrey : Gevrey univ square :=
  Gevrey.mul isOpen_univ (taper_gevrey.linear (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (taper_gevrey.linear (ContinuousLinearMap.snd ℝ ℝ ℝ))


/-! The radial potential on a fixed annulus. -/

private def falling (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => falling p n * (p - n)

private theorem falling_le {p : ℝ} (hp : -1 ≤ p) (hq : p ≤ 0) (n : ℕ) :
    |falling p n| ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    rw [falling,abs_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm
      ((n:ℝ) + 1)]
    have ht : |p - n| ≤ (n:ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul ih ht (abs_nonneg _) (Nat.cast_nonneg _)

private theorem pow_deriv (p : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun t : ℝ => t^p) x = falling p n * x ^ (p-n) := by
  induction n generalizing x with
  | zero => simp [falling]
  | succ n ih =>
    have he : iteratedDeriv n (fun t : ℝ => t^p) =ᶠ[𝓝 x]
        fun y => falling p n * y ^ (p-n) := by
      filter_upwards [lt_mem_nhds hx] with y hy using ih hy
    rw [iteratedDeriv_succ,he.deriv_eq,
      ((Real.hasDerivAt_rpow_const (p := p-n) (Or.inl hx.ne')).const_mul (falling p n)).deriv,
      falling, Nat.cast_succ, ← sub_sub, mul_assoc]

private theorem pow_deriv_bound {p : ℝ} (hp : -1 ≤ p) (hq : p ≤ 0) (n : ℕ)
    {x : ℝ} (hx : 1/16 < x) :
    ‖iteratedFDeriv ℝ n (fun t : ℝ => t^p) x‖ ≤ (n.factorial:ℝ) * 16^(n+1) := by
  have hx' : 0 < x := by linarith
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,pow_deriv p n hx',abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx' _)]
  refine mul_le_mul (falling_le hp hq _) ?_ (Real.rpow_nonneg hx'.le _) (Nat.cast_nonneg _)
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hx.le (by
    linarith [Nat.cast_nonneg (α := ℝ) n])).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (show -((n+1:ℕ):ℝ) ≤ p - n by push_cast; linarith)).trans_eq ?_
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast, ← inv_pow]
  norm_num

private def quadraticMap : Point →L[ℝ] Point →L[ℝ] ℝ :=
  ((2:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
  ((2:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem dsq : fderiv ℝ sqLen = quadraticMap := by
  funext z
  have h₁ : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h₂ : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h : HasFDerivAt sqLen ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    unfold sqLen
    simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using!
      (h₁.pow 2).add (h₂.pow 2)
  exact h.fderiv

private def annulus : Set Point := {z | 1/16 < sqLen z ∧ ‖z‖ < 5}

private theorem open_annulus : IsOpen annulus := by
  have h : Continuous sqLen := by unfold sqLen; fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt continuous_norm continuous_const)

private theorem sq_bound {z : Point} (hz : z ∈ annulus) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i sqLen z‖ ≤ (1 + 5 * ‖quadraticMap‖)^i := by
  cases i with
  | zero => omega
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv,dsq]
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero,pow_one]
      have hh : ‖z‖ < 5 := hz.2
      exact (quadraticMap.le_opNorm z).trans (by nlinarith [norm_nonneg quadraticMap])
    | succ i =>
      have he : fderiv ℝ quadraticMap = fun _ => quadraticMap := funext fun x => quadraticMap.fderiv
      rw [← norm_iteratedFDeriv_fderiv,he]
      cases i with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        change ‖quadraticMap‖ ≤ (1 + 5 * ‖quadraticMap‖)^2
        nlinarith [norm_nonneg quadraticMap]
      | succ i =>
        rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
        positivity

private theorem sqpow_gevrey {p : ℝ} (hp : -1 ≤ p) (hq : p ≤ 0) :
    Gevrey annulus ((fun t : ℝ => t^p) ∘ sqLen) := by
  have hs : ContDiff ℝ ∞ sqLen := by unfold sqLen; fun_prop
  have hg : ContDiffOn ℝ ∞ (fun t : ℝ => t^p) (Ioi 0) := by
    intro x hx
    exact (contDiffAt_id.rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  have hm : MapsTo sqLen annulus (Ioi 0) := fun _ hz => lt_trans (by norm_num) hz.1
  let D := 1 + 5 * ‖quadraticMap‖
  refine ⟨hg.comp hs.contDiffOn hm, 16, 16*D,by norm_num,by unfold D; positivity,
    fun n x hx => ?_⟩
  have hC (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t^p) (Ioi 0) (sqLen x)‖ ≤
        (n.factorial:ℝ)*16^(n+1) := by
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hm hx)]
    refine (pow_deriv_bound hp hq i hx.1).trans ?_
    exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hi))
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (Nat.succ_le_succ hi))
      (by positivity) (Nat.cast_nonneg _)
  have hD (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i sqLen annulus x‖ ≤ D^i := by
    rw [iteratedFDerivWithin_of_isOpen i open_annulus hx]
    exact sq_bound hx hi
  have h := norm_iteratedFDerivWithin_comp_le hg hs.contDiffOn (by simp)
    isOpen_Ioi.uniqueDiffOn open_annulus.uniqueDiffOn hm hx hC hD
  rw [iteratedFDerivWithin_of_isOpen _ open_annulus hx] at h
  exact h.trans_eq (by unfold weight; rw [pow_succ,mul_pow]; ring)

private theorem green_gevrey {α : ℝ} (ha : 1 < α) (hb : α < 2) :
    Gevrey annulus (green α) := by
  have h := sqpow_gevrey (p := -α/2) (by linarith) (by linarith)
  exact Gevrey.mul open_annulus (Gevrey.const _ (-(PV.coefficient α / α))) h

theorem unit_gevrey {α : ℝ} (ha : 1 < α) (hb : α < 2) :
    Gevrey (Metric.closedBall (0 : Point) 4) (unitPotential α) := by
  have hg := green_gevrey ha hb
  have hχ : Gevrey annulus (mask 1 (ContinuousLinearMap.id ℝ Point)) := by
    simpa [mask] using square_gevrey.restrict (subset_univ annulus)
  have h : Gevrey annulus (unitPotential α) :=
    Gevrey.sub open_annulus hg (Gevrey.mul open_annulus hχ hg)
  obtain ⟨_,A,B,hA,hB,H⟩ := h
  refine ⟨(exteriorPotential_smooth α zero_lt_one (fun _ => rfl)).contDiffOn,
    A,B,hA,hB,fun n x hx => ?_⟩
  by_cases ht : 1/16 < sqLen x
  · rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact H n x ⟨ht,by linarith⟩
  · have hx' : radius x < 1/2 := by
      rw [radius,Real.sqrt_lt' (by norm_num)]
      linarith
    have he : unitPotential α =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [radius_continuous.continuousAt.eventually (gt_mem_nhds hx')] with z hz
      simp [unitPotential, exteriorPotential,mask, square_one z hz.le]
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    have hw := weight_pos n
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; positivity
    | succ n => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity

end GsqgSingular.PV.Convolution.Growth

namespace GsqgSingular.PV.Convolution
open Synthesis
variable {α : ℝ}


/-! ### Uniform derivative estimates for the exterior and plateau fields -/

open Growth

private theorem weight_step (n : ℕ) : Growth.weight (n+1) ≤ 4^n * Growth.weight n := by
  have h : ((n+1:ℕ):ℝ) ≤ 2^n := by
    exact_mod_cast (show n+1 ≤ (2:ℕ)^n from Nat.lt_two_pow_self)
  unfold Growth.weight
  rw [Nat.factorial_succ,Nat.cast_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans_eq
    (by rw [← pow_mul,mul_comm, pow_mul]; norm_num)

private def growthBase (α A B : ℝ) :=
  8*A*B/(4:ℝ)^(-α) * (2*π*(1/4:ℝ)^(1-α))

private theorem velocityFactor_exact (α A B : ℝ) (n : ℕ) :
    velocityFactor α n (A * B^(n+1) * Growth.weight (n+1)) =
      growthBase α A B * (32*B)^n * Growth.weight (n+1) / (α+n-1) := by
  rw [velocityFactor,potentialFactor,farMass,show 1 - (α+n) = 1-α-n by ring,
    Real.rpow_sub_natCast (by norm_num),Real.rpow_sub_natCast (by norm_num),
    div_eq_mul_inv ((1/4:ℝ) ^ (1-α)) ((1/4:ℝ)^n),← inv_pow,show (1/4:ℝ)⁻¹ = 4 by norm_num,
    div_div_eq_mul_div, pow_succ B n, pow_succ (2:ℝ) n,pow_succ (4:ℝ) n]
  unfold growthBase
  rw [show (32:ℝ)*B = 2*4*4*B by ring,mul_pow,mul_pow,mul_pow]
  ring

private theorem uniform_control (ha : 1 < α) (hb : α < 2) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ n : ℕ,
      ∃ M : ℝ, 0 < M ∧ UnitEstimate α (n+1) M ∧
        velocityFactor α n M ≤ D * E^n * Growth.weight n := by
  obtain ⟨_,A,B,hA,hB,h⟩ := unit_gevrey ha hb
  have hbase : 0 < growthBase α A B := by unfold growthBase; positivity
  have hd : 0 < α-1 := by linarith
  refine ⟨growthBase α A B / (α-1),128*B,by positivity,by positivity,
    fun n => ⟨A * B^(n+1) * Growth.weight (n+1),
      mul_pos (by positivity) (Growth.weight_pos _),h (n+1),?_⟩⟩
  rw [velocityFactor_exact]
  calc
    _ ≤ growthBase α A B * (32*B)^n * (4^n * Growth.weight n) / (α-1) := by
      have hw := Growth.weight_pos (n+1)
      have hw' := Growth.weight_pos n
      gcongr
      · exact weight_step n
      · linarith [Nat.cast_nonneg (α := ℝ) n]
    _ = _ := by rw [show 128*B = (32*B)*4 by ring,mul_pow (32*B) 4 n]; ring

private theorem geometric {D E : ℝ} (hD : 0 < D) (hE : 0 < E) (n : ℕ) :
    D * E^n * Growth.weight n ≤ (D+E)^(n+1) * Growth.weight n := by
  have hw := Growth.weight_pos n
  rw [pow_succ']
  gcongr <;> linarith

/-- The sharp spatial power for the differentiated exterior kernel is
uniform in derivative order up to order two Gevrey growth. -/
theorem correction_gevrey (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ d : ℝ, 0 < d → ∀ O : Point →L[ℝ] Point,
      (∀ z, radius (O z) = radius z) → ∀ i : Bool,
      Integrable (iteratedFDeriv ℝ n (correction α 1 d O i)) ∧
      (∫ z, ‖iteratedFDeriv ℝ n (correction α 1 d O i) z‖) ≤
        C^(n+1) * (n.factorial : ℝ)^2 * d ^ (1-α-n) := by
  obtain ⟨D,E,hD,hE,h⟩ := uniform_control ha hb
  refine ⟨D+E,by positivity,fun n d hd O hO i => ?_⟩
  obtain ⟨M,hM,h₀,hv⟩ := h n
  have hm := mass_control ha n hM h₀ d hd O hO i
  refine ⟨hm.1,hm.2.trans ?_⟩
  have he : farMass (α+n) (d/4) =
      farMass (α+n) (1/4) * d ^ (1-α-n) := by
    rw [farMass,farMass,show d/4 = d*(1/4) by ring,
      Real.mul_rpow hd.le (by norm_num),show 1-(α+n) = 1-α-n by ring]
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv.trans (geometric hD hE n)) (Real.rpow_nonneg hd.le _)

/-- Exterior estimate uniform in width, cutoff scale, orientation,
derivative order and the bounded measurable input. -/
theorem exterior_gevrey (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∀ d : ℝ, 0 < d →
      ∀ O : Point →L[ℝ] Point, (∀ z, radius (O z) = radius z) →
      ∀ f : Field, Measurable f → ∀ ν : ℝ, (∀ x, |f x| ≤ ν * δ ^ α) →
      ∀ i : Bool, ∀ x : Point,
      δ ^ ((n : ℝ)-1) *
          ‖iteratedFDeriv ℝ n (fun y => component i (exteriorVelocity α (δ*d) O f y)) x‖ ≤
        C^(n+1) * (n.factorial : ℝ)^2 * ν * d ^ (1-α-n) := by
  obtain ⟨D,E,hD,hE,h⟩ := uniform_control ha hb
  refine ⟨D+E,by positivity,fun n δ hδ d hd O hO f hf ν hν i x => ?_⟩
  obtain ⟨M,hM,h₀,hv⟩ := h n
  have hn : 0 ≤ ν := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hν 0))
    (Real.rpow_pos_of_pos hδ _)
  refine (scaled_control ha n hM h₀ δ hδ d hd O hO f hf ν hν i x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hv.trans (geometric hD hE n)) hn) (Real.rpow_nonneg hd.le _)

/-- The actual periodic velocity has a uniform order two Gevrey
estimate on a plateau, with no derivatives of the input. -/
theorem plateau_gevrey (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∀ f : Field, SmoothPeriodic f →
      ∀ ν : ℝ, (∀ y, |f y| ≤ ν * δ ^ α) → ∀ x : Point,
      (∀ y : Point, radius (y - x) ≤ δ/4 → f y = f x) → ∀ i : Bool,
      δ ^ ((n : ℝ) - 1) *
          ‖iteratedFDeriv ℝ n (fun y => component i (velocity α f y)) x‖ ≤
        C^(n+1) * (n.factorial : ℝ)^2 * ν := by
  obtain ⟨D,E,hD,hE,h⟩ := uniform_control ha hb
  let a : ℝ := (1/32:ℝ) ^ (1-α)
  have ha' : 0 < a := by unfold a; positivity
  refine ⟨D*a + E*32,by positivity,fun n δ hδ f hf ν hν x hx i => ?_⟩
  obtain ⟨M,hM,h₀,hv⟩ := h n
  have hn : 0 ≤ ν := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hν 0))
    (Real.rpow_pos_of_pos hδ _)
  refine (plateau_control ha hb n hM h₀ δ hδ f hf ν hν x hx i).trans
    (mul_le_mul_of_nonneg_right ?_ hn)
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
  refine (le_of_eq ?_).trans (geometric (mul_pos hD ha') (show 0 < E*32 by positivity) n)
  rw [Real.rpow_sub_natCast (by norm_num),div_eq_mul_inv,← inv_pow,
    show (1/32:ℝ)⁻¹ = 32 by norm_num,mul_pow]
  unfold a
  ring

private theorem component_contDiff {v : Point → Point} (hv : ContDiff ℝ ∞ v)
    (i : Bool) (n : ℕ) (x : Point) :
    ContDiffAt ℝ n (fun y => component i (v y)) x := by
  cases i
  · exact (hv.fst.of_le (by simp)).contDiffAt
  · exact (hv.snd.of_le (by simp)).contDiffAt

/-- All older plateau velocities and the current exterior field.
The estimate is uniform in the number of older fields. The lower
bound ρ on their individual widths is used only for orders n ≥ 1. -/
theorem layers_gevrey (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → ∀ d : ℝ, 0 < d →
      ∀ O : Point →L[ℝ] Point, (∀ z, radius (O z) = radius z) →
      ∀ f : Field, Measurable f → ∀ ν : ℝ, (∀ x, |f x| ≤ ν * δ ^ α) →
      ∀ ρ : ℝ, 0 < ρ → ∀ S : Finset ℕ, ∀ g : ℕ → Field, ∀ r b : ℕ → ℝ, ∀ H : ℝ,
      (∑ j ∈ S, b j) ≤ H →
      (∀ j ∈ S, ρ ≤ r j ∧ SmoothPeriodic (g j) ∧ ∀ y, |g j y| ≤ b j * (r j)^α) →
      ∀ x : Point, (∀ j ∈ S, ∀ y : Point, radius (y-x) ≤ r j/4 → g j y = g j x) →
      ∀ i : Bool,
      δ ^ ((n : ℝ)-1) * ‖iteratedFDeriv ℝ n
        ((∑ j ∈ S, (fun y => component i (velocity α (g j) y))) +
          (fun y => component i (exteriorVelocity α (δ*d) O f y))) x‖ ≤
        C^(n+1) * (n.factorial : ℝ)^2 *
          (H * (δ/ρ)^((n:ℝ)-1) + ν * d^(1-α-n)) := by
  obtain ⟨C₁,h₁,old⟩ := plateau_gevrey ha hb
  obtain ⟨C₂,h₂,far⟩ := exterior_gevrey ha hb
  refine ⟨C₁+C₂,add_pos h₁ h₂,fun n hn δ hδ d hd O hO f hf ν hν ρ hρ S g r b H hH hg
    x hx i => ?_⟩
  let K := (C₁+C₂)^(n+1) * (n.factorial:ℝ)^2
  let p : ℝ := n - 1
  have hK : 0 ≤ K := by unfold K; positivity
  have hp : 0 ≤ p := sub_nonneg.mpr (by exact_mod_cast hn)
  let u (j : ℕ) : Field := fun y => component i (velocity α (g j) y)
  let v : Field := fun y => component i (exteriorVelocity α (δ*d) O f y)
  have hu (j : ℕ) (hj : j ∈ S) : ContDiffAt ℝ n (u j) x :=
    component_contDiff (velocity_smooth hb.le (hg j hj).2.1) i n x
  have hv : ContDiffAt ℝ n v x :=
    component_contDiff (exterior_smooth ha (mul_pos hδ hd) hO hf hν) i n x
  have hold (j : ℕ) (hj : j ∈ S) : ρ^p * ‖iteratedFDeriv ℝ n (u j) x‖ ≤ K * b j := by
    obtain ⟨hr,hs,hm⟩ := hg j hj
    have hr' := hρ.trans_le hr
    have hnn : 0 ≤ b j := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hm 0))
      (Real.rpow_pos_of_pos hr' _)
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ.le hr hp) (norm_nonneg _)).trans
      ((old n _ hr' _ hs _ hm x (hx j hj) i).trans ?_)
    apply mul_le_mul_of_nonneg_right _ hnn
    unfold K
    gcongr
    linarith
  have hsum : ρ^p * ‖iteratedFDeriv ℝ n (∑ j ∈ S, u j) x‖ ≤ K * H := by
    rw [iteratedFDeriv_sum_apply hu]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg hρ.le _)).trans ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hold).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hH hK)
  have hratio : (δ/ρ)^p * ρ^p = δ^p := by
    rw [Real.div_rpow hδ.le hρ.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ _).ne']
  have hnear : δ^p * ‖iteratedFDeriv ℝ n (∑ j ∈ S, u j) x‖ ≤ K * (H * (δ/ρ)^p) := by
    rw [← hratio,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (δ/ρ)^p)).trans_eq (by ring)
  have hfar : δ^p * ‖iteratedFDeriv ℝ n v x‖ ≤ K * (ν * d^(1-α-n)) := by
    have hnn : 0 ≤ ν := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hν 0))
      (Real.rpow_pos_of_pos hδ _)
    refine (far n δ hδ d hd O hO f hf ν hν i x).trans ?_
    rw [mul_assoc _ ν]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold K
    gcongr
    linarith
  change δ^p * ‖iteratedFDeriv ℝ n ((∑ j ∈ S, u j)+v) x‖ ≤ K * _
  have hus : ContDiffAt ℝ n (∑ j ∈ S, u j) x := by
    simpa only [← Finset.sum_apply] using ContDiffAt.sum (f := u) hu
  rw [iteratedFDeriv_add_apply hus hv,mul_add K]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg hδ.le _)).trans ?_
  rw [mul_add]
  exact add_le_add hnear hfar

end GsqgSingular.PV.Convolution
