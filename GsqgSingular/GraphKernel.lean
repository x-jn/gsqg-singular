/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/CauchyKernel.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   Changes include the range 1 < α < 2, the Green function normalization,
   and removing the exceptional vertical line from primitive identities. -/
module

public import GsqgSingular.PVCommutator
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Vertical derivatives of the graph potential

The actual Green kernel is `potential α (greenConstant α)`. Estimates with
a general nonnegative prefactor also apply to scalar multiples. All radii
in this module use the same Euclidean distance as the principal value.
-/

noncomputable section
open Metric Filter Set MeasureTheory
open scoped Topology Real

namespace GsqgSingular.GraphKernel

/-- Planar Green kernel coefficient for convolution against area measure. -/
def greenConstant (α : ℝ) : ℝ :=
  2 ^ (α - 2) * Real.Gamma (α / 2) / (π * Real.Gamma (1 - α / 2))

theorem greenConstant_pos {α : ℝ} (ha : 1 < α) (hb : α < 2) :
    0 < greenConstant α := by
  have hα : 0 < α := zero_lt_one.trans ha
  have hβ : 0 < 1 - α / 2 := by linarith
  unfold greenConstant
  positivity

/-- For the graph primitive we use only sections with `r ≠ 0`. -/
def primitive (K : ℝ → ℝ → ℝ) (r v : ℝ) : ℝ := ∫ u in (0:ℝ)..v, K r u

/-- The real kernel. -/
def potential (α c r v : ℝ) : ℝ := c * (r^2 + v^2) ^ (-α / 2)

/-- Extend the vertical coordinate to the complex plane using the principal power. -/
def extension (α c r : ℝ) (w : ℂ) : ℂ :=
  c * ((r : ℂ)^2 + w^2) ^ ((-α/2 : ℝ) : ℂ)

lemma radius_sq (r v : ℝ) : PV.radius (r,v) ^ 2 = r^2 + v^2 :=
  Real.sq_sqrt (by simp only [PV.sqLen]; positivity)

lemma radius_pos {r v : ℝ} (hne : (r,v) ≠ (0,0)) : 0 < PV.radius (r,v) := by
  apply Real.sqrt_pos.mpr
  change 0 < r^2 + v^2
  rcases eq_or_ne r 0 with hr|hr
  · have hv : v ≠ 0 := by intro hv; exact hne (Prod.ext hr hv)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg _)

theorem extension_restrict (α c r v : ℝ) :
    extension α c r v = (potential α c r v : ℂ) := by
  rw [extension, potential, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]

/-- A direct estimate on the real part keeps the entire closed disc
inside the domain of the principal power. -/
theorem real_part_lower {r v : ℝ} {w : ℂ}
    (hw : w ∈ closedBall (v:ℂ) (PV.radius (r,v) / 4)) :
    (PV.radius (r,v) / 2)^2 ≤ ((r:ℂ)^2 + w^2).re := by
  have hw' := mem_closedBall_iff_norm.mp hw
  have hre := (Complex.abs_re_le_norm (w-v)).trans hw'
  have him := (Complex.abs_im_le_norm (w-v)).trans hw'
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hre him
  have hre₂ : (w.re - v)^2 ≤ (PV.radius (r,v) / 4)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hre 2
  have him₂ : w.im^2 ≤ (PV.radius (r,v) / 4)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) him 2
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith [sq_nonneg (2 * w.re - v), radius_sq r v, sq_nonneg r, sq_nonneg v]

/-- An open complex neighbourhood of the closed disc on which the
extension is holomorphic. -/
theorem holomorphic {r v : ℝ} (α c : ℝ) (hne : (r,v) ≠ (0,0)) :
    ∃ U : Set ℂ, IsOpen U ∧ closedBall (v:ℂ) (PV.radius (r,v) / 4) ⊆ U ∧
      DifferentiableOn ℂ (extension α c r) U := by
  have hr := radius_pos hne
  refine ⟨{w | 0 < ((r:ℂ)^2 + w^2).re}, isOpen_lt continuous_const (by fun_prop), ?_, ?_⟩
  · intro w hw
    exact lt_of_lt_of_le (by positivity) (real_part_lower hw)
  · intro w hw
    have hp : DifferentiableAt ℂ (fun z : ℂ => (r:ℂ)^2 + z^2) w := by fun_prop
    exact ((hp.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).const_mul _).differentiableWithinAt

lemma quarter_power {α R : ℝ} (hα : α ≤ 2) (hR : 0 < R) :
    ((R / 2)^2) ^ (-α / 2) ≤ 4 * R ^ (-α) := by
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num
  rw [show 2 * (-α/2) = -α by ring, Real.div_rpow hR.le (by norm_num),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hα).trans_eq (by norm_num)

theorem extension_norm {r v α c : ℝ} (h₀ : 0 < α) (h₁ : α < 2)
    (hc : 0 ≤ c) (hne : (r,v) ≠ (0,0)) {w : ℂ}
    (hw : w ∈ closedBall (v:ℂ) (PV.radius (r,v) / 4)) :
    ‖extension α c r w‖ ≤ 4 * c * PV.radius (r,v) ^ (-α) := by
  have hr := radius_pos hne
  have hpow := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < (PV.radius (r,v) / 2)^2)
    ((real_part_lower hw).trans (Complex.re_le_norm _))
    (by linarith : -α/2 ≤ 0)
  rw [extension, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Complex.norm_cpow_real]
  exact (mul_le_mul_of_nonneg_left (hpow.trans (quarter_power h₁.le hr)) hc).trans_eq (by ring)

/-- For a holomorphic function, real vertical differentiation of its real
part agrees to every order with the real part of complex differentiation. -/
theorem iteratedDeriv_re {f : ℂ → ℂ} (n : ℕ) {x : ℝ} (hf : AnalyticAt ℂ f (x:ℂ)) :
    iteratedDeriv n (fun t : ℝ => (f t).re) x = (iteratedDeriv n f x).re := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hder : AnalyticAt ℂ (iteratedDeriv n f) (x:ℂ) := by
      clear ih
      induction n with
      | zero => simpa
      | succ n h => rw [iteratedDeriv_succ]; exact h.deriv
    have he : iteratedDeriv n (fun t : ℝ => (f t).re) =ᶠ[𝓝 x]
        fun t : ℝ => (iteratedDeriv n f t).re := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hf.eventually_analyticAt]
        with t ht using ih ht
    rw [he.deriv_eq]
    exact hder.differentiableAt.hasDerivAt.real_of_complex.deriv

/-- Cauchy estimate for the graph nonlinearity, including the zeroth derivative. -/
theorem vertical_bound {r v α c : ℝ} (n : ℕ) (h₀ : 0 < α) (h₁ : α < 2)
    (hc : 0 ≤ c) (hne : (r,v) ≠ (0,0)) :
    |iteratedDeriv n (potential α c r) v| ≤
      4 * c * n.factorial * 4^n * PV.radius (r,v) ^ (-α - (n:ℝ)) := by
  obtain ⟨U,hop,hmem,hdiff⟩ := holomorphic α c hne
  have hr := radius_pos hne
  have hR : 0 < PV.radius (r,v) / 4 := by positivity
  have ha := hdiff.analyticAt (hop.mem_nhds (hmem (mem_closedBall_self hR.le)))
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (hdiff.diffContOnCl_ball hmem)
    (fun _ hw => extension_norm h₀ h₁ hc hne (sphere_subset_closedBall hw))
  have he : potential α c r = fun t : ℝ => (extension α c r t).re := by
    funext t; rw [extension_restrict, Complex.ofReal_re]
  rw [he, iteratedDeriv_re n ha]
  refine ((Complex.abs_re_le_norm _).trans h).trans_eq ?_
  rw [Real.rpow_sub hr, Real.rpow_natCast, div_pow]
  field_simp

lemma abs_first_le_radius (r v : ℝ) : |r| ≤ PV.radius (r,v) :=
  Real.abs_le_sqrt (show r^2 ≤ r^2 + v^2 from le_add_of_nonneg_right (sq_nonneg _))

lemma abs_second_le_radius (r v : ℝ) : |v| ≤ PV.radius (r,v) :=
  Real.abs_le_sqrt (show v^2 ≤ r^2 + v^2 from le_add_of_nonneg_left (sq_nonneg _))

lemma rpow_radius (r v β : ℝ) :
    (r^2 + v^2) ^ (β / 2) = PV.radius (r,v) ^ β := by
  rw [← radius_sq, ← Real.rpow_natCast_mul (PV.radius_nonneg _)]
  norm_num
  rw [show 2 * (β / 2) = β by ring]

/-- The first derivative has two extra powers of radial decay on a
bounded vertical slab. The order-one Cauchy estimate alone loses one. -/
theorem potential_hasDerivAt {r v : ℝ} (α c : ℝ) (hne : (r,v) ≠ (0,0)) :
    HasDerivAt (potential α c r) (-α * c * v * PV.radius (r,v) ^ (-α-2)) v := by
  have hpos : 0 < r^2 + v^2 := by rw [← radius_sq]; exact sq_pos_of_pos (radius_pos hne)
  have ht := ((hasDerivAt_id' v).pow 2).const_add (r^2)
  have hd := (ht.rpow_const (p := -α/2) (Or.inl hpos.ne')).const_mul c
  convert! hd using 1
  rw [← rpow_radius]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  rw [show (-α - 2)/2 = -α/2 - 1 by ring]
  ring

/-- The product cutoff in the two physical coordinates. -/
def cutoff (ρ : ℝ → ℝ) (d α c r v : ℝ) : ℝ :=
  ρ (r/d) * ρ (v/d) * potential α c r v

variable {ρ : ℝ → ℝ} {r v d : ℝ}

/-- Reduction of the cutoff to the horizontal coordinate. -/
theorem cutoff_eq (α c r : ℝ) (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hd : 8 ≤ d) (hv : |v| ≤ 4) :
    cutoff ρ d α c r v = ρ (r/d) * potential α c r v := by
  have hd' : 0 < d := by linarith
  have h : |v / d| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']; linarith
  rw [cutoff, hρ _ h, mul_one]

/-- All differentiated cutoff coefficients on the interior slab. -/
theorem cutoff_deriv_eq (n : ℕ) (α c r : ℝ) (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hd : 8 ≤ d) (hv : |v| < 4) :
    iteratedDeriv n (cutoff ρ d α c r) v =
      ρ (r/d) * iteratedDeriv n (potential α c r) v := by
  have he : cutoff ρ d α c r =ᶠ[𝓝 v] fun t => ρ (r/d) * potential α c r t := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)]
      with t ht using cutoff_eq α c r hρ hd (le_of_lt ht)
  rw [he.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]

theorem potential_measurable (α c : ℝ) : Measurable (Function.uncurry (potential α c)) := by
  unfold Function.uncurry potential
  fun_prop

theorem cutoff_measurable (hρ : Measurable ρ) (d α c : ℝ) :
    Measurable (Function.uncurry (cutoff ρ d α c)) :=
  ((hρ.comp (measurable_fst.div_const d)).mul (hρ.comp (measurable_snd.div_const d))).mul
    (potential_measurable α c)

theorem off_axis {r : ℝ} (hr : r ≠ 0) (v : ℝ) : (r,v) ≠ (0,0) :=
  fun h => hr (congrArg Prod.fst h)

theorem potential_continuous (α c : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Continuous (potential α c r) :=
  continuous_iff_continuousAt.mpr fun v =>
    (potential_hasDerivAt α c (off_axis hr v)).continuousAt

theorem cutoff_continuous (hρ : Continuous ρ) (d α c : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Continuous (cutoff ρ d α c r) :=
  (continuous_const.mul (hρ.comp (continuous_id.div_const d))).mul (potential_continuous α c hr)

theorem potential_integrable (α c : ℝ) (hr : r ≠ 0) (a b : ℝ) :
    IntervalIntegrable (potential α c r) volume a b :=
  (potential_continuous α c hr).intervalIntegrable _ _

/-- Factorization is valid in either orientation. The excluded axis
has zero horizontal measure. -/
theorem cutoff_primitive (α c : ℝ) (hr : r ≠ 0)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hd : 8 ≤ d) (hv : |v| ≤ 4) :
    IntervalIntegrable (cutoff ρ d α c r) volume 0 v ∧
      primitive (cutoff ρ d α c) r v = ρ (r/d) * primitive (potential α c) r v := by
  have he : EqOn (cutoff ρ d α c r) (fun t => ρ (r/d) * potential α c r t) (uIcc 0 v) :=
    fun _ ht => cutoff_eq α c r hρ hd (abs_le.mpr
      (uIcc_subset_Icc (by norm_num : (0 : ℝ) ∈ Icc (-4 : ℝ) 4) (abs_le.mp hv) ht))
  refine ⟨((potential_integrable α c hr 0 v).const_mul (ρ (r/d))).congr
    (he.symm.mono uIoc_subset_uIcc), ?_⟩
  unfold primitive
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul]

/-- Every vertical derivative is differentiable off the singularity. -/
theorem potential_iterated_differentiable (α c : ℝ) (n : ℕ) (hne : (r,v) ≠ (0,0)) :
    DifferentiableAt ℝ (iteratedDeriv n (potential α c r)) v := by
  obtain ⟨U,hop,hmem,hdiff⟩ := holomorphic α c hne
  have hr := radius_pos hne
  have ha := hdiff.analyticAt (hop.mem_nhds (hmem (mem_closedBall_self (by positivity))))
  have hd : AnalyticAt ℂ (iteratedDeriv n (extension α c r)) (v:ℂ) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have he : potential α c r = fun t : ℝ => (extension α c r t).re := by
    funext t; rw [extension_restrict, Complex.ofReal_re]
  rw [he]
  apply hd.differentiableAt.hasDerivAt.real_of_complex.differentiableAt.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually ha.eventually_analyticAt]
    with t ht using iteratedDeriv_re n ht

/-- Joint measurability of the vertical derivatives. Take limits of
measurable difference quotients off the origin and preserve the chosen
point value there. -/
theorem derivative_measurable (α c : ℝ) (n : ℕ) :
    Measurable (fun z : Point => iteratedDeriv n (potential α c z.1) z.2) := by
  classical
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero, potential]
    fun_prop
  | succ n ih =>
    let F (h : ℝ) (z : Point) :=
      if z = 0 then iteratedDeriv (n+1) (potential α c 0) 0
      else h⁻¹ • (iteratedDeriv n (potential α c z.1) (z.2 + h) -
        iteratedDeriv n (potential α c z.1) z.2)
    refine measurable_of_tendsto_metrizable' (f := F) (𝓝[≠] (0 : ℝ)) ?_ ?_
    · intro h
      have ht := ih.comp (f := fun z : Point => (z.1, z.2 + h)) (by fun_prop)
      exact Measurable.ite (measurableSet_singleton _) measurable_const
        ((measurable_const (a := h⁻¹)).smul (ht.sub ih))
    · apply tendsto_pi_nhds.mpr
      intro z
      by_cases hz : z = 0
      · subst z
        simpa only [F, ite_true, Prod.fst_zero, Prod.snd_zero] using
          (tendsto_const_nhds (x := iteratedDeriv (n+1) (potential α c 0) 0)
            (f := 𝓝[≠] (0 : ℝ)))
      · simpa only [F, ite_eq_right hz, iteratedDeriv_succ] using
          (potential_iterated_differentiable α c n (r := z.1) (v := z.2) hz).hasDerivAt.tendsto_slope_zero

/-- In the Taylor coefficient use `χ r = ρ (r/d)` for the finite cutoff, or `χ r = 1`
for the full kernel. The derivative index is `m = n-1`. -/
def coefficient (m : ℕ) (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ)
    (y : ℝ) (z : Point) : ℂ :=
  if z = 0 then 0 else
    -(q (y-z.2) * (↑(χ z.1 * iteratedDeriv m (potential α c z.1) z.2) : ℂ)) /
      ((m+1).factorial : ℂ)

theorem coefficient_continuous {q : ℝ → ℂ} (m : ℕ) (α c : ℝ) (χ : ℝ → ℝ)
    (hq : Continuous q) (z : Point) :
    Continuous (fun y => coefficient m α c χ q y z) := by
  by_cases hz : z = 0
  · simp only [coefficient, ite_eq_left hz]; exact continuous_const
  · simp only [coefficient, ite_eq_right hz]
    fun_prop

theorem coefficient_measurable {q : ℝ → ℂ} (m : ℕ) (α c y : ℝ) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hq : Continuous q) :
    Measurable (coefficient m α c χ q y) := by
  have hd := derivative_measurable α c m
  have hm : Measurable (fun z : Point =>
      χ z.1 * iteratedDeriv m (potential α c z.1) z.2) :=
    (hχ.comp measurable_fst).mul hd
  unfold coefficient
  apply Measurable.ite (measurableSet_singleton _) measurable_const
  exact ((hq.measurable.comp (f := fun z : Point => y-z.2) (by fun_prop)).mul
    (Complex.measurable_ofReal.comp hm)).neg.div_const _

theorem norm_le_radius (z : Point) : ‖z‖ ≤ PV.radius z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_first_le_radius ..) (abs_second_le_radius ..)

/-- On the slab of integration the finite version of the normalized
coefficient really uses the vertical derivative of the product cutoff. -/
theorem coefficient_cutoff_eq (m : ℕ) (α c y : ℝ) (q : ℝ → ℂ)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hd : 8 ≤ d) {z : Point}
    (hv : |z.2| ≤ 3) (hz : z ≠ 0) :
    coefficient m α c (fun r => ρ (r/d)) q y z =
      -(q (y-z.2) * (↑(iteratedDeriv m (cutoff ρ d α c z.1) z.2) : ℂ)) /
        ((m+1).factorial : ℂ) := by
  rw [coefficient, ite_eq_right hz, cutoff_deriv_eq m α c z.1 hρ hd (by linarith : |z.2| < 4)]

/-- The height derivative hits only the profile coefficient after the
change to `v=y-y'`. -/
theorem coefficient_hasDerivAt {q q' : ℝ → ℂ} (m : ℕ) (α c y : ℝ) (χ : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (q' t) t) (z : Point) :
    HasDerivAt (fun u => coefficient m α c χ q u z) (coefficient m α c χ q' y z) y := by
  by_cases hz : z = 0
  · simp only [coefficient, ite_eq_left hz]
    exact hasDerivAt_const _ _
  · simp only [coefficient, ite_eq_right hz]
    have h := (hq (y-z.2)).scomp y ((hasDerivAt_id' y).sub_const z.2)
    simp only [Function.comp_def,one_smul] at h
    exact (h.mul_const _).neg.div_const _

/-- There are enough radial powers to cancel one difference at every input
except the chosen free input. -/
theorem coefficient_bound (m : ℕ) {α c : ℝ} {χ : ℝ → ℝ} (q : ℝ → ℂ)
    (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c) (hχ : ∀ r, |χ r| ≤ 1)
    (y : ℝ) (z : Point) :
    ‖coefficient m α c χ q y z‖ * PV.radius z ^ m ≤
      ‖q (y-z.2)‖ * (4 * c * 4^m * PV.radius z ^ (-α)) := by
  have hr := PV.radius_nonneg z
  by_cases hz : z = 0
  · rw [coefficient, ite_eq_left hz, norm_zero, zero_mul]
    positivity
  have hp : 0 < PV.radius z := radius_pos (r := z.1) (v := z.2) hz
  have h := vertical_bound m (zero_lt_one.trans ha) hb hc (r := z.1) (v := z.2) hz
  rw [Real.rpow_sub hp, Real.rpow_natCast] at h
  rw [coefficient, ite_eq_right hz, norm_div, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, Complex.norm_natCast]
  apply le_trans (b := ‖q (y-z.2)‖ *
    (1 * (4 * c * m.factorial * 4^m * (PV.radius z ^ (-α) / PV.radius z ^ m))) /
      (m.factorial : ℝ) * PV.radius z ^ m)
  · have hfac : (m.factorial : ℝ) ≤ (↑(m+1).factorial : ℝ) :=
      by exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hpos : 0 < (m.factorial : ℝ) := by positivity
    gcongr
    exact hχ _
  · exact le_of_eq (by field_simp)

end GsqgSingular.GraphKernel
