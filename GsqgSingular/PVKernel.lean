module

public import GsqgSingular.PVSymbol
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# The periodic Fourier velocity as a singular integral on the plane

For the periodic lift, the full-plane integral already sums all lattice
images. The integration variable has Euclidean radius even though Lean's
product norm on the target is the maximum of the two coordinate norms.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace GsqgSingular.PV
open Synthesis

variable {α : ℝ} {f : Field}

def radius (z : Point) : ℝ := Real.sqrt (sqLen z)
def kernel (α : ℝ) (z : Point) : Point := radius z ^ (-2 - α) • (-z.2, z.1)
def compensated (α : ℝ) (f : Field) (x z : Point) : Point := (f (x-z) - f x) • kernel α z
def coefficient (α : ℝ) : ℝ := -(α * normal α)⁻¹

theorem coefficient_neg (ha : 1 < α) (hb : α < 2) : coefficient α < 0 :=
  neg_lt_zero.mpr (inv_pos.mpr (mul_pos (zero_lt_one.trans ha) (normal_pos ha hb)))

theorem radius_continuous : Continuous radius := by
  unfold radius sqLen
  fun_prop

theorem radius_coord (z : ℂ) : radius (coord z) = ‖z‖ := by
  have he : sqLen (coord z) = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sqLen, coord, sq]
  rw [radius, he, Real.sqrt_sq (norm_nonneg _)]

theorem kernel_coord (α : ℝ) (z : ℂ) :
    kernel α (coord z) = radial α z • (-z.im, z.re) := by
  rw [kernel, radius_coord]
  rfl

theorem kernel_bound (α : ℝ) (z : ℂ) : ‖kernel α (coord z)‖ ≤ radial α z * ‖z‖ := by
  rw [kernel_coord, norm_smul, Real.norm_eq_abs, abs_of_nonneg (radial_nonneg _ _)]
  apply mul_le_mul_of_nonneg_left _ (radial_nonneg _ _)
  simp only [Prod.norm_def, norm_neg, Real.norm_eq_abs]
  exact max_le (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _)

theorem kernel_measurable (α : ℝ) : Measurable (kernel α) :=
  (radius_continuous.measurable.pow_const _).smul (measurable_snd.neg.prodMk measurable_fst)

theorem basis_sub (k : Mode) (x y : Point) :
    basis k (x-y) = basis k x * Shift.phase k y := by
  simp only [basis, Function.comp_apply, character, map_sub, Shift.phase,
    Constant.angle_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem inversion_hasSum (hf : SmoothPeriodic f) (x : Point) :
    HasSum (fun k => fourier f k * basis k x) (f x : ℂ) := by
  have hs : Summable (fun k => fourier f k * basis k x) :=
    (moments hf).summable.of_norm_bounded fun k => by rw [norm_mul, basis_norm, mul_one]
  have h := realSeries_eq (fourier_symmetric f) x
  rw [inversion hf] at h
  rw [h]
  exact hs.hasSum

theorem difference_hasSum (hf : SmoothPeriodic f) (x y : Point) :
    HasSum (fun k => fourier f k * basis k x * (Shift.phase k y - 1)) (↑(f (x-y) - f x) : ℂ) := by
  rw [Complex.ofReal_sub]
  refine ((inversion_hasSum hf (x-y)).sub (inversion_hasSum hf x)).congr_fun ?_
  intro k
  rw [basis_sub]
  ring

def firstMoment (f : Field) : ℝ := ∑' k, Decay.weight k * ‖fourier f k‖

theorem firstMoment_hasSum (hf : SmoothPeriodic f) :
    HasSum (fun k => Decay.weight k * ‖fourier f k‖) (firstMoment f) := by
  have hs := moments hf 1
  rw [show (fun k => weight k ^ 1 * ‖fourier f k‖) =
    (fun k => Decay.weight k * ‖fourier f k‖) by simp [weight]] at hs
  exact hs.hasSum

/-- One integrable bound works uniformly in the base point, for the full
periodic lift including the far field. -/
theorem difference_bound (hf : SmoothPeriodic f) (x : Point) (z : ℂ) :
    |f (x-coord z) - f x| ≤ (2 * firstMoment f) * min ‖z‖ 1 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine (difference_hasSum hf x (coord z)).norm_le_of_bounded
    (((firstMoment_hasSum hf).mul_left 2).mul_right (min ‖z‖ 1)) ?_
  intro k
  rw [norm_mul, norm_mul, basis_norm, mul_one]
  refine (mul_le_mul_of_nonneg_left (phase_bound k z) (norm_nonneg _)).trans_eq ?_
  ring

theorem compensated_bound (α : ℝ) (hf : SmoothPeriodic f) (x : Point) (z : ℂ) :
    ‖compensated α f x (coord z)‖ ≤ 2 * firstMoment f * major α z := by
  rw [compensated, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul (difference_bound hf x z) (kernel_bound α z) (norm_nonneg _)
    ((abs_nonneg _).trans (difference_bound hf x z))).trans_eq ?_
  unfold major
  ring

theorem compensated_integrable (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f) (x : Point) :
    Integrable (compensated α f x) := by
  have hm : Measurable (compensated α f x) :=
    ((hf.1.continuous.comp (continuous_const.sub continuous_id)).measurable.sub
      measurable_const).smul (kernel_measurable α)
  apply (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mp
  exact ((major_integrable ha hb).const_mul (2 * firstMoment f)).mono'
    (hm.comp Complex.measurableEquivRealProd.measurable).aestronglyMeasurable
    (Eventually.of_forall (compensated_bound α hf x))

theorem projected_integral (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (v x : Point) :
    (∫ z : ℂ, radial α z * pair v z * (f (x - coord z) - f x)) =
      -(α * normal α) * realSeries (coeff α f (projected v)) x := by
  let F (k : Mode) (z : ℂ) := fourier f k * basis k x * factor α v k z
  have hi (k : Mode) : Integrable (F k) :=
    (factor_integrable ha hb v k).const_mul _
  let M (k : Mode) := 2 * size v * (Decay.weight k * ‖fourier f k‖)
  have hbound (k : Mode) (z : ℂ) : ‖F k z‖ ≤ M k * major α z := by
    unfold F
    rw [norm_mul, norm_mul, basis_norm, mul_one]
    refine (mul_le_mul_of_nonneg_left (factor_bound α v k z) (norm_nonneg _)).trans_eq ?_
    unfold M
    ring
  have hsum : Summable fun k => ∫ z, ‖F k z‖ := by
    have hs : Summable M := (firstMoment_hasSum hf).summable.mul_left _
    refine (hs.mul_right (∫ z, major α z)).of_nonneg_of_le
      (fun k => integral_nonneg (fun _ => norm_nonneg _)) fun k => ?_
    rw [← integral_const_mul]
    exact integral_mono (hi k).norm ((major_integrable ha hb).const_mul _) (hbound k)
  have htsum (z : ℂ) : (∑' k, F k z) =
      (↑(radial α z * pair v z * (f (x - coord z) - f x)) : ℂ) := by
    rw [Complex.ofReal_mul]
    refine HasSum.tsum_eq ?_
    refine ((difference_hasSum hf x (coord z)).mul_left
      (↑(radial α z * pair v z) : ℂ)).congr_fun ?_
    intro k
    unfold F factor
    ring
  have hs (k : Mode) : projected v (-k) = -projected v k := by
    simp [projected]
    ring
  have hterm (k : Mode) : (∫ z, F k z) =
      (↑(-(α * normal α)) : ℂ) * (coeff α f (projected v) k * basis k x) := by
    unfold F coeff
    rw [integral_const_mul, factor_integral ha hb]
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, realSeries_eq (coeff_symmetric α f hs)]
  simp_rw [← htsum, ← integral_tsum_of_summable_integral_norm hi hsum, hterm, tsum_mul_left]
  rfl

theorem compensated_integral (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (x : Point) :
    (∫ z : Point, compensated α f x z) = -(α * normal α) • velocity α f x := by
  have hi := compensated_integrable ha hb hf x
  apply Prod.ext
  · have he : projected (0,-1) = west := by funext k; simp [projected, west]
    rw [fst_integral hi, ← Complex.volume_preserving_equiv_real_prod.integral_comp']
    have h := projected_integral ha hb hf (0,-1) x
    rw [he] at h
    refine Eq.trans ?_ h
    congr 1
    funext z
    change (compensated α f x (coord z)).1 = _
    rw [compensated, kernel_coord]
    change (f (x - coord z) - f x) * (radial α z * -z.im) = _
    simp only [pair]
    ring
  · have he : projected (1,0) = north := by funext k; simp [projected, north]
    rw [snd_integral hi, ← Complex.volume_preserving_equiv_real_prod.integral_comp']
    have h := projected_integral ha hb hf (1,0) x
    rw [he] at h
    refine Eq.trans ?_ h
    congr 1
    funext z
    change (compensated α f x (coord z)).2 = _
    rw [compensated, kernel_coord]
    change (f (x - coord z) - f x) * (radial α z * z.re) = _
    simp only [pair]
    ring

/-- The actual Fourier velocity, at every point of the lift, with no
mean constraint on the scalar and no principal-value convention needed
after subtracting its value at the base point. -/
theorem velocity_eq_integral (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    {u : Point → Point} (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    (x : Point) :
    u x = coefficient α • ∫ z : Point, compensated α f x z := by
  have h₀ := (mul_pos (zero_lt_one.trans ha) (normal_pos ha hb)).ne'
  have hu : u = velocity α f := FourierUnique.velocity_unique hc
    (velocity_smooth hb.le hf).continuous hp (velocity_periodic _ _) hl (velocity_law hb.le hf)
  rw [hu, compensated_integral ha hb hf, coefficient, smul_smul, neg_mul_neg,
    inv_mul_cancel₀ h₀, one_smul]

/-! ## Sharp powers for the omitted core and the far tail -/

def profile (α r : ℝ) : ℝ := r ^ (-2 - α) * r * min r 1
def density (α : ℝ) (z : Point) : ℝ := profile α (radius z)
def core (R : ℝ) : Set Point := radius ⁻¹' Iic R
def exterior (R : ℝ) : Set Point := radius ⁻¹' Ioi R

theorem core_measurable (R : ℝ) : MeasurableSet (core R) :=
  radius_continuous.measurable measurableSet_Iic

theorem exterior_measurable (R : ℝ) : MeasurableSet (exterior R) :=
  radius_continuous.measurable measurableSet_Ioi

theorem compl_core (R : ℝ) : (core R)ᶜ = exterior R := by
  rw [core, exterior, ← preimage_compl, compl_Iic]

theorem density_coord (α : ℝ) (z : ℂ) : density α (coord z) = major α z := by
  rw [density, radius_coord]
  rfl

theorem density_integrable (ha : 1 < α) (hb : α < 2) : Integrable (density α) := by
  apply (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mp
  change Integrable (fun z : ℂ => density α (coord z))
  simp_rw [density_coord]
  exact major_integrable ha hb

theorem radial_area (g : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ z : Point in radius ⁻¹' s, g (radius z)) =
      2 * π * (∫ r in Ioi 0 ∩ s, r * g r) := by
  rw [← integral_indicator (radius_continuous.measurable hs),
    ← Complex.volume_preserving_equiv_real_prod.integral_comp']
  have he : (fun z : ℂ => (radius ⁻¹' s).indicator (fun w => g (radius w)) (coord z)) =
      fun z : ℂ => s.indicator g ‖z‖ := by
    funext z
    by_cases h : ‖z‖ ∈ s
    · have hz : coord z ∈ radius ⁻¹' s := by simpa [radius_coord] using h
      rw [indicator_of_mem hz, indicator_of_mem h, radius_coord]
    · have hz : coord z ∉ radius ⁻¹' s := by simpa [radius_coord] using h
      rw [indicator_of_notMem hz, indicator_of_notMem h]
  change (∫ z : ℂ, (radius ⁻¹' s).indicator (fun w => g (radius w)) (coord z)) = _
  rw [he, integral_fun_norm_addHaar volume, Complex.finrank_real_complex]
  have hπ : volume.real (Metric.ball (0 : ℂ) 1) = π := by
    simp [measureReal_def]
  have hg : (fun r => r * s.indicator g r) = s.indicator (fun r => r * g r) := by
    funext r
    by_cases h : r ∈ s <;> simp [h]
  simp only [hπ, Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hg, setIntegral_indicator hs, mul_assoc]

theorem core_mass (hb : α < 2) {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1) :
    (∫ z in core ε, density α z) = 2 * π * (ε ^ (2 - α) / (2 - α)) := by
  unfold core density
  rw [radial_area (profile α) measurableSet_Iic, Ioi_inter_Iic]
  have he : EqOn (fun r => r * profile α r) (fun r => r ^ (1 - α)) (Ioc 0 ε) := by
    intro r hr
    have hr₀ : 0 < r := hr.1
    change r * profile α r = r ^ (1 - α)
    rw [profile, min_eq_left (hr.2.trans h₁), show 1 - α = -2 - α + 1 + 1 + 1 by ring,
      Real.rpow_add_one hr₀.ne', Real.rpow_add_one hr₀.ne', Real.rpow_add_one hr₀.ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc he, ← intervalIntegral.integral_of_le hε.le,
    integral_rpow (Or.inl (by linarith)), show 1 - α + 1 = 2 - α by ring,
    Real.zero_rpow (by linarith : 2 - α ≠ 0), sub_zero]

theorem exterior_mass (ha : 1 < α) {R : ℝ} (hR : 1 ≤ R) :
    (∫ z in exterior R, density α z) = 2 * π * (R ^ (1 - α) / (α - 1)) := by
  have hR₀ := zero_lt_one.trans_le hR
  unfold exterior density
  rw [radial_area (profile α) measurableSet_Ioi, Ioi_inter_Ioi,
    sup_eq_right.mpr hR₀.le]
  have he : EqOn (fun r => r * profile α r) (fun r => r ^ (-α)) (Ioi R) := by
    intro r hr
    have hr₀ := hR₀.trans (show R < r from hr)
    change r * profile α r = r ^ (-α)
    rw [profile, min_eq_right (hR.trans (show R < r from hr).le), mul_one,
      show -α = -2 - α + 1 + 1 by ring, Real.rpow_add_one hr₀.ne', Real.rpow_add_one hr₀.ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_rpow_of_lt (by linarith : -α < -1) hR₀, show -α + 1 = 1 - α by ring,
    show 1 - α = -(α - 1) by ring, neg_div_neg_eq]

theorem norm_setIntegral_compensated (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (x : Point) (s : Set Point) :
    ‖∫ z in s, compensated α f x z‖ ≤ 2 * firstMoment f * ∫ z in s, density α z := by
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (compensated_integrable ha hb hf x).norm.integrableOn
      ((density_integrable ha hb).const_mul _).integrableOn ?_)
  intro y
  obtain ⟨z, rfl⟩ := Complex.measurableEquivRealProd.surjective y
  change ‖compensated α f x (coord z)‖ ≤ 2 * firstMoment f * density α (coord z)
  rw [density_coord]
  exact compensated_bound α hf x z

theorem core_error (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1) (x : Point) :
    ‖∫ z in core ε, compensated α f x z‖ ≤
      2 * firstMoment f * (2 * π * (ε ^ (2 - α) / (2 - α))) := by
  rw [← core_mass hb hε h₁]
  exact norm_setIntegral_compensated ha hb hf x _

theorem tail_error (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    {R : ℝ} (hR : 1 ≤ R) (x : Point) :
    ‖∫ z in exterior R, compensated α f x z‖ ≤
      2 * firstMoment f * (2 * π * (R ^ (1 - α) / (α - 1))) := by
  rw [← exterior_mass ha hR]
  exact norm_setIntegral_compensated ha hb hf x _

/-! ## Honest punctured integrals and the principal value -/

theorem radius_neg (z : Point) : radius (-z) = radius z := by
  simp [radius, sqLen]

theorem kernel_neg (α : ℝ) (z : Point) : kernel α (-z) = -kernel α z := by
  rw [kernel, radius_neg, kernel, ← smul_neg]
  rfl

theorem kernel_integrable_exterior (ha : 1 < α) (hb : α < 2) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (kernel α) (exterior ε) := by
  have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
  have hi : Integrable (density α) (volume.restrict (exterior ε)) :=
    (density_integrable ha hb).integrableOn
  refine (hi.const_mul (min ε 1)⁻¹).mono' (kernel_measurable α).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (exterior_measurable ε)] with z hz
  obtain ⟨w, rfl⟩ := Complex.measurableEquivRealProd.surjective z
  change ε < radius (coord w) at hz
  rw [radius_coord] at hz
  change ‖kernel α (coord w)‖ ≤ (min ε 1)⁻¹ * density α (coord w)
  rw [density_coord, le_inv_mul_iff₀ hmin, mul_comm]
  exact mul_le_mul (kernel_bound α w) (min_le_min_right 1 hz.le) hmin.le
    (mul_nonneg (radial_nonneg _ _) (norm_nonneg _))

/-- Oddness cancels the kernel on the exterior of every centered disk. -/
theorem kernel_integral_exterior (α ε : ℝ) : (∫ z in exterior ε, kernel α z) = 0 := by
  rw [← integral_indicator (exterior_measurable _)]
  let g := (exterior ε).indicator (kernel α)
  have hg (z : Point) : g (-z) = -g z := by
    have hz : -z ∈ exterior ε ↔ z ∈ exterior ε := by simp [exterior, radius_neg]
    by_cases h : z ∈ exterior ε
    · simp only [g, indicator_of_mem h, indicator_of_mem (hz.mpr h), kernel_neg]
    · simp only [g, indicator_of_notMem h, indicator_of_notMem (mt hz.mp h), neg_zero]
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp']
  have hp (z : ℂ) : coord (-z) = -coord z := rfl
  have h := integral_neg_eq_self (fun z : ℂ => g (coord z)) volume
  simp_rw [hp, hg, integral_neg] at h
  exact neg_eq_self.mp h

def truncated (α : ℝ) (f : Field) (ε : ℝ) (x : Point) : Point :=
  coefficient α • ∫ z in exterior ε, f (x-z) • kernel α z

private theorem raw_eq_add (α : ℝ) (f : Field) (x : Point) :
    (fun z => f (x-z) • kernel α z) =
      fun z => compensated α f x z + f x • kernel α z := by
  funext z
  simp only [compensated, sub_smul, sub_add_cancel]

theorem raw_integrable (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    {ε : ℝ} (hε : 0 < ε) (x : Point) :
    IntegrableOn (fun z => f (x-z) • kernel α z) (exterior ε) := by
  rw [raw_eq_add]
  have hk : Integrable (kernel α) (volume.restrict (exterior ε)) :=
    kernel_integrable_exterior ha hb hε
  exact (compensated_integrable ha hb hf x).integrableOn.add (hk.smul (f x))

theorem truncated_eq (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    {ε : ℝ} (hε : 0 < ε) (x : Point) :
    truncated α f ε x = coefficient α • ∫ z in exterior ε, compensated α f x z := by
  have hk : Integrable (kernel α) (volume.restrict (exterior ε)) :=
    kernel_integrable_exterior ha hb hε
  rw [truncated, raw_eq_add, integral_add (compensated_integrable ha hb hf x).integrableOn
    (show Integrable (fun z => f x • kernel α z) (volume.restrict (exterior ε))
      from hk.smul (f x)), integral_smul, kernel_integral_exterior, smul_zero, add_zero]

theorem truncated_error (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    {u : Point → Point} (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1) (x : Point) :
    dist (u x) (truncated α f ε x) ≤
      |coefficient α| * (2 * firstMoment f * (2 * π * (ε ^ (2 - α) / (2 - α)))) := by
  have he := integral_add_compl (core_measurable ε) (compensated_integrable ha hb hf x)
  rw [compl_core] at he
  rw [dist_eq_norm, velocity_eq_integral ha hb hf hc hp hl, truncated_eq ha hb hf hε,
    ← he, ← smul_sub, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (core_error ha hb hf hε h₁ x) (abs_nonneg _)

/-- Uniform convergence in the base point of the raw punctured integral.
In particular its limit is identified on the whole plane, with no
exceptional set and the prescribed zero-frequency normalization. -/
theorem principal_value_uniform (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    {u : Point → Point} (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u) :
    TendstoUniformly (truncated α f) u (𝓝[>] (0 : ℝ)) := by
  let b (ε : ℝ) := |coefficient α| * (2 * firstMoment f * (2 * π * (ε ^ (2 - α) / (2 - α))))
  have he : 0 < 2 - α := sub_pos.mpr hb
  have hcont : ContinuousAt b 0 := by
    exact continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.mul
      ((continuousAt_id.rpow_const (Or.inr he.le)).div_const _)))
  have hlim : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hb₀ : b 0 = 0 := by simp [b, Real.zero_rpow he.ne']
    have ht := (hcont.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
    rwa [hb₀] at ht
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    hlim.eventually (gt_mem_nhds hδ)] with ε hε h₁ hδ'
  exact fun x => (truncated_error ha hb hf hc hp hl hε (show ε < 1 from h₁).le x).trans_lt hδ'

theorem principal_value (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    {u : Point → Point} (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    (x : Point) :
    Tendsto (fun ε => coefficient α • ∫ z in exterior ε, f (x-z) • kernel α z)
      (𝓝[>] (0 : ℝ)) (𝓝 (u x)) :=
  (principal_value_uniform ha hb hf hc hp hl).tendsto_at x

/-! ## The normalization at the inactive endpoint

The sum of the two orthogonal cosine defects has isotropic quadratic
part. Its fourth-order remainder admits one fixed integrable bound for
the entire interval. No asymptotics of special functions are needed.
-/

private theorem cos_pair_bound (z : ℂ) (hz : ‖z‖ ≤ 1) :
    |(1 - Real.cos z.re) + (1 - Real.cos z.im) - ‖z‖ ^ 2 / 2| ≤ ‖z‖ ^ 4 := by
  have he : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have h (x : ℝ) (hx : |x| ≤ ‖z‖) : |Real.cos x - (1 - x^2 / 2)| ≤ ‖z‖ ^ 4 / 2 := by
    refine (Real.cos_bound (hx.trans hz)).trans ?_
    linarith [pow_le_pow_left₀ (abs_nonneg x) hx 4, pow_nonneg (norm_nonneg z) 4]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h _ (Complex.abs_re_le_norm z))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h _ (Complex.abs_im_le_norm z))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem fourth_bound (hb : α < 2) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    radial α z * ‖z‖ ^ 4 ≤ major (3/2) z := by
  by_cases h : z = 0
  · simp [h, major]
  have h₀ := norm_pos_iff.mpr h
  rw [major, min_eq_left hz, radial, radial, ← Real.rpow_add_one h₀.ne',
    ← Real.rpow_add_one h₀.ne', ← Real.rpow_add_natCast h₀.ne']
  exact Real.rpow_le_rpow_of_exponent_ge h₀ hz (by push_cast; linarith)

private theorem far_radial_bound (ha : 1 < α) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    radial α z ≤ major (3/2) z := by
  have h₀ := zero_lt_one.trans_le hz
  rw [major, min_eq_right hz, mul_one, radial, radial, ← Real.rpow_add_one h₀.ne']
  exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)

private def unitPart (α : ℝ) (z : ℂ) : ℝ :=
  (core 1).indicator (density α) (coord z)

private theorem unitPart_integrable (ha : 1 < α) (hb : α < 2) :
    Integrable (unitPart α) :=
  (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr
    ((density_integrable ha hb).indicator (core_measurable 1))

private theorem unitPart_integral (hb : α < 2) :
    (∫ z : ℂ, unitPart α z) = 2 * π * (1 / (2 - α)) := by
  change (∫ z : ℂ, (core 1).indicator (density α) (Complex.measurableEquivRealProd z)) = _
  rw [Complex.volume_preserving_equiv_real_prod.integral_comp',
    integral_indicator (core_measurable 1), core_mass hb zero_lt_one le_rfl, Real.one_rpow]

private theorem normal_bound_pointwise (ha : 1 < α) (hb : α < 2) (z : ℂ) :
    ‖phaseDefect α (1,0) z + phaseDefect α (0,1) z - (1/2) * unitPart α z‖ ≤
      4 * major (3/2) z := by
  rw [Real.norm_eq_abs]
  by_cases hz : ‖z‖ ≤ 1
  · have hc : coord z ∈ core 1 := by simpa [core, radius_coord] using hz
    have hu : unitPart α z = radial α z * ‖z‖ ^ 2 := by
      rw [unitPart, indicator_of_mem hc, density_coord, major, min_eq_left hz, sq, mul_assoc]
    rw [hu]
    simp only [phaseDefect, pair, one_mul, zero_mul, add_zero, zero_add]
    have he :
        radial α z * (1 - Real.cos z.re) + radial α z * (1 - Real.cos z.im) -
          1/2 * (radial α z * ‖z‖ ^ 2) =
        radial α z * ((1 - Real.cos z.re) + (1 - Real.cos z.im) - ‖z‖ ^ 2 / 2) := by ring
    rw [he, abs_mul, abs_of_nonneg (radial_nonneg _ _)]
    refine (mul_le_mul_of_nonneg_left (cos_pair_bound z hz) (radial_nonneg _ _)).trans
      ((fourth_bound hb z hz).trans ?_)
    linarith [major_nonneg (3/2) z]
  · have hc : coord z ∉ core 1 := by simpa [core, radius_coord] using hz
    rw [unitPart, indicator_of_notMem hc, mul_zero, sub_zero, abs_of_nonneg
      (add_nonneg (phaseDefect_nonneg _ _ _) (phaseDefect_nonneg _ _ _))]
    have h (w : Point) : phaseDefect α w z ≤ radial α z * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos (pair w z)]) (radial_nonneg _ _)
    linarith [h (1,0), h (0,1), far_radial_bound ha z (le_of_not_ge hz)]

theorem normal_remainder (ha : 1 < α) (hb : α < 2) :
    |2 * normal α - π / (2 - α)| ≤ 4 * ∫ z : ℂ, major (3/2) z := by
  have hi := (major_integrable (α := 3/2) (by norm_num) (by norm_num)).const_mul 4
  have h := norm_integral_le_of_norm_le hi (Eventually.of_forall (normal_bound_pointwise ha hb))
  have h₁ := phaseDefect_integrable ha hb (1,0)
  have h₂ := phaseDefect_integrable ha hb (0,1)
  have he : (∫ z : ℂ, phaseDefect α (0,1) z) = normal α := by
    rw [phaseDefect_integral ha]
    simp [sqLen]
  have hs : Integrable (fun z => phaseDefect α (1,0) z + phaseDefect α (0,1) z) := h₁.add h₂
  rw [integral_sub hs ((unitPart_integrable ha hb).const_mul _),
    integral_add h₁ h₂, he, integral_const_mul, unitPart_integral hb, integral_const_mul,
    Real.norm_eq_abs] at h
  refine Eq.trans_le ?_ h
  congr 1
  change 2 * normal α - π / (2 - α) = normal α + normal α - 1 / 2 * (2 * π * (1 / (2 - α)))
  ring

theorem normal_asymptotic :
    Tendsto (fun α => (2 - α) * (2 * normal α)) (𝓝[<] (2 : ℝ)) (𝓝 π) := by
  let C := 4 * ∫ z : ℂ, major (3/2) z
  have hlim : Tendsto (fun α => (2 - α) * C) (𝓝[<] (2 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun α : ℝ => α) (𝓝[<] (2 : ℝ)) (𝓝 2) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((tendsto_const_nhds.sub h).mul_const C :
      Tendsto (fun α => (2 - α) * C) (𝓝[<] (2 : ℝ)) (𝓝 ((2 - 2) * C)))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    (fun _ => norm_nonneg _)) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))] with α hb ha
  have h := sub_pos.mpr (show α < 2 from hb)
  change ‖(2 - α) * (2 * normal α) - π‖ ≤ _
  rw [Real.norm_eq_abs, show (2 - α) * (2 * normal α) - π =
    (2 - α) * (2 * normal α - π / (2 - α)) by rw [mul_sub, mul_div_cancel₀ _ h.ne'],
    abs_mul, abs_of_pos h]
  exact mul_le_mul_of_nonneg_left (normal_remainder ha hb) h.le

/-- With Jz = (−z₂,z₁) and translation by −z the normalized constant
is asymptotic to −(2−α)/π. -/
theorem coefficient_asymptotic :
    Tendsto (fun α => coefficient α / (2 - α)) (𝓝[<] (2 : ℝ)) (𝓝 (-π⁻¹)) := by
  have ht : Tendsto (fun α => α / 2) (𝓝[<] (2 : ℝ)) (𝓝 1) := by
    have h : Tendsto (fun α : ℝ => α) (𝓝[<] (2 : ℝ)) (𝓝 2) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.div_const 2
  have h := ht.mul normal_asymptotic
  rw [one_mul] at h
  refine (h.inv₀ Real.pi_pos.ne').neg.congr (fun α => ?_)
  simp only [coefficient, div_eq_mul_inv, neg_mul, ← mul_inv]
  congr 2
  ring

end GsqgSingular.PV
