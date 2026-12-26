/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/KernelTaylor.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   Only nonzero horizontal sections are used for the primitive.
   The physical majorant now has a single free input. -/
module

public import GsqgSingular.GraphKernelStrip
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Taylor expansion of the level-set potential

The vertical primitive is expanded at positive and negative displacements,
away from the null set of vertical sections through the singularity.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology

namespace GsqgSingular.GraphKernel
variable {α c r v t : ℝ}

/-- The term of order n in the potential expansion. -/
def differentialTerm (α c r v : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv n (potential α c r) v * t^n / (n.factorial : ℝ)

/-- A primitive of the term, normalized to vanish at displacement zero. -/
def primitiveTerm (α c r v : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv n (potential α c r) v * t^(n+1) / ((n+1).factorial : ℝ)

theorem potential_series (α c : ℝ) (hne : (r,v) ≠ (0,0))
    (ht : |t| < PV.radius (r,v) / 4) :
    ∑' n, differentialTerm α c r v n t = potential α c r (v+t) := by
  obtain ⟨U, hop, hmem, hdiff⟩ := holomorphic α c hne
  have hr := radius_pos hne
  have ha := hdiff.analyticAt (hop.mem_nhds (hmem (mem_closedBall_self (by positivity))))
  have ht' : ((v+t : ℝ) : ℂ) ∈ ball (v:ℂ) (PV.radius (r,v) / 4) := by
    simpa only [mem_ball_iff_norm, Complex.ofReal_add, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs] using ht
  have h := Complex.hasSum_taylorSeries_on_ball
    (hdiff.mono (ball_subset_closedBall.trans hmem)) ht'
  have he : potential α c r = fun x : ℝ => (extension α c r x).re := by
    funext x
    rw [extension_restrict, Complex.ofReal_re]
  have hsum := congrArg Complex.re h.tsum_eq
  rw [Complex.re_tsum h.summable, extension_restrict, Complex.ofReal_re] at hsum
  refine Eq.trans (tsum_congr fun n => ?_) hsum
  rw [differentialTerm, he, iteratedDeriv_re n ha, Complex.ofReal_add,
    add_sub_cancel_left, smul_eq_mul, smul_eq_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Cauchy control makes differentiation of the primitive series uniform
on the smaller ball, independently of the Taylor order. -/
theorem differential_bound (h₀ : 0 < α) (h₁ : α < 2) (hc : 0 ≤ c)
    (hne : (r,v) ≠ (0,0)) (n : ℕ) (ht : |t| ≤ PV.radius (r,v) / 8) :
    ‖differentialTerm α c r v n t‖ ≤
      (4*c*PV.radius (r,v) ^ (-α)) * (1/2 : ℝ)^n := by
  have hr := radius_pos hne
  rw [differentialTerm, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ ↑n.factorial)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (vertical_bound n h₀ h₁ hc hne) (pow_le_pow_left₀ (abs_nonneg _) ht n)
    (by positivity) (by positivity)) (by positivity : 0 ≤ (n.factorial : ℝ))).trans ?_
  rw [Real.rpow_sub hr, Real.rpow_natCast, div_pow, div_pow]
  have hn : 0 < (n.factorial : ℝ) := by positivity
  rw [show (8:ℝ)^n = 4^n * 2^n by rw [← mul_pow]; norm_num]
  field_simp
  simp

theorem primitiveTerm_derivative (α c r v : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (primitiveTerm α c r v n) (differentialTerm α c r v n t) t := by
  unfold primitiveTerm differentialTerm
  convert (((hasDerivAt_pow (n+1) t).const_mul
    (iteratedDeriv n (potential α c r) v)).div_const ((n+1).factorial : ℝ)) using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  field_simp

theorem primitiveSeries_derivative (h₀ : 0 < α) (h₁ : α < 2) (hc : 0 ≤ c)
    (hne : (r,v) ≠ (0,0)) (ht : |t| < PV.radius (r,v) / 8) :
    HasDerivAt (fun u => ∑' n, primitiveTerm α c r v n u) (potential α c r (v+t)) t := by
  have hr := radius_pos hne
  rw [← potential_series α c hne (by linarith : |t| < PV.radius (r,v) / 4)]
  apply hasDerivAt_tsum_of_isPreconnected (g := primitiveTerm α c r v)
    (g' := differentialTerm α c r v) (y₀ := 0)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left
      (4*c*PV.radius (r,v) ^ (-α))) isOpen_ball (convex_ball (0:ℝ) (PV.radius (r,v) / 8)).isPreconnected
  · exact fun n u _ => primitiveTerm_derivative α c r v n u
  · intro n u hu
    exact differential_bound h₀ h₁ hc hne n (le_of_lt (by simpa [Real.norm_eq_abs] using hu))
  · exact mem_ball_self (by positivity)
  · simp [primitiveTerm]
  · simpa [Real.norm_eq_abs] using ht

theorem primitive_series (h₀ : 0 < α) (h₁ : α < 2) (hc : 0 ≤ c)
    (hr₀ : r ≠ 0) (ht : |t| ≤ PV.radius (r,v) / 16) :
    primitive (potential α c) r (v+t) = primitive (potential α c) r v + ∑' n, primitiveTerm α c r v n t := by
  have hne := off_axis hr₀ v
  have hr := radius_pos hne
  have hI := potential_integrable α c hr₀ v (v+t)
  have hi : IntervalIntegrable (fun u => potential α c r (v+u)) volume 0 t := by
    simpa using hI.comp_add_left v
  have hn (u : ℝ) (hu : u ∈ uIcc 0 t) : |u| < PV.radius (r,v) / 8 := by
    have hmem : u ∈ Icc (-(PV.radius (r,v) / 16)) (PV.radius (r,v) / 16) :=
      uIcc_subset_Icc (by constructor <;> linarith) (abs_le.mp ht) hu
    exact lt_of_le_of_lt (abs_le.mpr hmem) (by linarith)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => primitiveSeries_derivative h₀ h₁ hc hne (hn u hu)) hi
  rw [intervalIntegral.integral_comp_add_left, add_zero,
    show (∑' n, primitiveTerm α c r v n 0) = 0 by simp [primitiveTerm], sub_zero] at h
  rw [primitive, primitive, ← h, intervalIntegral.integral_add_adjacent_intervals
    (potential_integrable α c hr₀ 0 v) hI]

theorem primitiveTerm_summable (h₀ : 0 < α) (h₁ : α < 2) (hc : 0 ≤ c)
    (hne : (r,v) ≠ (0,0)) (ht : |t| ≤ PV.radius (r,v) / 16) :
    Summable (fun n => primitiveTerm α c r v n t) := by
  have hr := radius_pos hne
  apply summable_of_summable_hasDerivAt_of_isPreconnected (g := primitiveTerm α c r v)
    (g' := differentialTerm α c r v) (y₀ := 0)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left
      (4*c*PV.radius (r,v) ^ (-α))) isOpen_ball (convex_ball (0:ℝ) (PV.radius (r,v) / 8)).isPreconnected
  · exact fun n u _ => primitiveTerm_derivative α c r v n u
  · intro n u hu
    exact differential_bound h₀ h₁ hc hne n (le_of_lt (by simpa [Real.norm_eq_abs] using hu))
  · exact mem_ball_self (by positivity)
  · simp [primitiveTerm]
  · simpa [Real.norm_eq_abs] using (by linarith : |t| < PV.radius (r,v) / 8)

/-- The part of the primitive after subtracting orders zero and one. -/
def remainder (α c r v t : ℝ) :=
  primitive (potential α c) r (v+t) - primitive (potential α c) r v - potential α c r v * t

theorem remainder_hasSum (h₀ : 0 < α) (h₁ : α < 2) (hc : 0 ≤ c)
    (hr₀ : r ≠ 0) (ht : |t| ≤ PV.radius (r,v) / 16) :
    HasSum (fun j : ℕ => primitiveTerm α c r v (j+1) t) (remainder α c r v t) := by
  have hs := (primitiveTerm_summable h₀ h₁ hc (off_axis hr₀ v) ht).hasSum
  have htail := (hasSum_nat_add_iff' 1).mpr hs
  rw [remainder, primitive_series h₀ h₁ hc hr₀ ht, add_sub_cancel_left]
  simpa [primitiveTerm] using htail

/-- Finite-cutoff version of the Taylor identity on the actual slab. -/
theorem cutoff_series {d : ℝ} {ρ : ℝ → ℝ} (h₀ : 0 < α) (h₁ : α < 2) (hc : 0 ≤ c)
    (hρ : ∀ u, |u| ≤ 1/2 → ρ u = 1) (hd : 8 ≤ d)
    (hr₀ : r ≠ 0) (ht : |t| ≤ PV.radius (r,v) / 16) (hv : |v+t| ≤ 3) :
    primitive (cutoff ρ d α c) r (v+t) =
      ρ (r/d) * (primitive (potential α c) r v + potential α c r v * t +
        ∑' j : ℕ, primitiveTerm α c r v (j+1) t) := by
  rw [(cutoff_primitive α c hr₀ hρ hd (hv.trans (by norm_num : (3:ℝ) ≤ 4))).2,
    (remainder_hasSum h₀ h₁ hc hr₀ ht).tsum_eq]
  rw [remainder]
  ring


variable {y Q B L : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ} {E : Set ℝ} {Δ : Point → ℝ}

/-- Displacement is small only on the source support. Its amplitude B
and Lipschitz constant L are recorded separately. -/
structure Small (E : Set ℝ) (y B L : ℝ) (Δ : Point → ℝ) : Prop where
  nonneg : 0 ≤ B
  lip_nonneg : 0 ≤ L
  small : L ≤ 1/16
  bound : ∀ z, y-z.2 ∈ E → |Δ z| ≤ B
  linear : ∀ z, y-z.2 ∈ E → |Δ z| ≤ L * PV.radius z

/-- Term of degree m+1, with precisely the sign and normalization of M. -/
def term (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (y : ℝ) (Δ : Point → ℝ)
    (m : ℕ) (z : Point) : ℂ :=
  coefficient m α c χ q y z * (Δ z : ℂ) ^ (m+1)

/-- Increment of the primitive after horizontal cutoff. -/
def increment (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (y : ℝ) (Δ : Point → ℝ)
    (z : Point) : ℂ :=
  -(q (y-z.2) * (χ z.1 : ℂ)) * (↑(primitive (potential α c) z.1 (z.2+Δ z) -
    primitive (potential α c) z.1 z.2) : ℂ)

theorem term_measurable (α c y : ℝ) (hχ : Measurable χ)
    (hq : Continuous q) (hΔ : Measurable Δ) (m : ℕ) :
    Measurable (term α c χ q y Δ m) :=
  (coefficient_measurable m α c y hχ hq).mul
    ((Complex.measurable_ofReal.comp hΔ).pow_const (m+1))

theorem term_hasSum (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hs : ∀ t ∉ E, q t = 0) (h : Small E y B L Δ) (χ : ℝ → ℝ) {z : Point}
    (hr : z.1 ≠ 0) :
    HasSum (fun m => term α c χ q y Δ m z) (increment α c χ q y Δ z) := by
  by_cases he : y-z.2 ∈ E
  · have hz : z ≠ 0 := off_axis hr z.2
    have ht : |Δ z| ≤ PV.radius (z.1,z.2) / 16 :=
      (h.linear z he).trans ((mul_le_mul_of_nonneg_right h.small (PV.radius_nonneg z)).trans_eq
        (by change 1 / 16 * PV.radius z = PV.radius z / 16; ring))
    have hsum := (primitiveTerm_summable (zero_lt_one.trans ha) hb hc (off_axis hr z.2) ht).hasSum
    rw [increment, primitive_series (zero_lt_one.trans ha) hb hc hr ht, add_sub_cancel_left]
    refine ((Complex.ofRealCLM.hasSum hsum).mul_left (-(q (y-z.2) * (χ z.1 : ℂ)))).congr_fun ?_
    intro m
    simp only [term, coefficient, ite_eq_right hz, primitiveTerm,
      Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    ring
  · simp [term, increment, coefficient, hs _ he]

theorem term_bound (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : ∀ r, |χ r| ≤ 1) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (h : Small E y B L Δ) (m : ℕ) (z : Point) :
    ‖term α c χ q y Δ m z‖ ≤ 4*c*Q*B*(4*L)^m * majorant α z := by
  have hB := h.nonneg
  have hL := h.lip_nonneg
  have hQ := (norm_nonneg _).trans (hqb 0)
  have hm := majorant_nonneg α z
  by_cases he : y-z.2 ∈ E
  · have hΔ := pow_le_pow_left₀ (abs_nonneg _) (h.linear z he) m
    rw [mul_pow] at hΔ
    rw [term, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ]
    calc
      _ ≤ ‖coefficient m α c χ q y z‖ * (L^m * PV.radius z^m * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hΔ (h.bound z he) (abs_nonneg _)
          ((pow_nonneg (abs_nonneg _) _).trans hΔ)) (norm_nonneg _)
      _ = (‖coefficient m α c χ q y z‖ * PV.radius z^m) * (L^m*B) := by ring
      _ ≤ (Q * (4*c*4^m*majorant α z)) * (L^m*B) :=
        mul_le_mul_of_nonneg_right ((coefficient_bound m q ha hb hc hχ y z).trans
          (mul_le_mul_of_nonneg_right (hqb _) (by change 0 ≤ 4*c*4^m*majorant α z; positivity)))
          (by positivity)
      _ = _ := by ring
  · simp only [term, coefficient, hs _ he, zero_mul, neg_zero, zero_div, ite_self, norm_zero]
    positivity

/-- The full potential increment, including the linear term, is an
absolutely convergent series of genuine two-dimensional integrals. -/
theorem integrated_series (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hΔ : Measurable Δ) (h : Small E y B L Δ) :
    (∀ m, Integrable (term α c χ q y Δ m) strip) ∧
    Summable (fun m => ∫ z, ‖term α c χ q y Δ m z‖ ∂strip) ∧
    Integrable (increment α c χ q y Δ) strip ∧
    HasSum (fun m => ∫ z, term α c χ q y Δ m z ∂strip)
      (∫ z, increment α c χ q y Δ z ∂strip) := by
  have hbound := term_bound ha hb hc hχb hqb hs h
  have hm := majorant_integrable ha hb 3
  have hg := (hasSum_geometric_of_lt_one (by linarith [h.lip_nonneg] : 0 ≤ 4*L)
    (by linarith [h.small])).mul_left (4*c*Q*B)
  have ht := term_measurable α c y hχ hq hΔ
  have hi (m : ℕ) : Integrable (term α c χ q y Δ m) strip :=
    (hm.const_mul (4*c*Q*B*(4*L)^m)).mono' (ht m).aestronglyMeasurable
      (ae_of_all _ (hbound m))
  have hsum : Summable (fun m => ∫ z, ‖term α c χ q y Δ m z‖ ∂strip) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) ?_
      (hg.summable.mul_right (∫ z, majorant α z ∂strip))
    intro m
    rw [← integral_const_mul]
    exact integral_mono (hi m).norm (hm.const_mul _) (hbound m)
  have he : (fun z => ∑' m, term α c χ q y Δ m z) =ᵐ[strip] increment α c χ q y Δ := by
    filter_upwards [ae_axis 3] with z hz using (term_hasSum ha hb hc hs h χ hz).tsum_eq
  refine ⟨hi, hsum, ?_, ?_⟩
  · refine (hm.const_mul (4*c*Q*B*(1-4*L)⁻¹)).mono'
      ((Measurable.tsum ht).aestronglyMeasurable.congr he) ?_
    filter_upwards [ae_axis 3] with z hz
    exact (term_hasSum ha hb hc hs h χ hz).norm_le_of_bounded
      (hg.mul_right (majorant α z)) (fun m => hbound m z)
  · rw [← integral_congr_ae he]
    exact hasSum_integral_of_summable_integral_norm hi hsum

/-- The nonlinear part is quadratic in the two distinct controls B and L.
All higher degrees are summed without reducing a horizontal radius. -/
theorem nonlinear_estimate (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hΔ : Measurable Δ) (h : Small E y B L Δ) :
    let a := fun m => ∫ z, term α c χ q y Δ m z ∂strip
    let value := ∫ z, increment α c χ q y Δ z ∂strip
    HasSum (fun m => a (m+1)) (value - a 0) ∧
    ‖value - a 0‖ ≤ 16*c*Q*B*L*(1-4*L)⁻¹ * ∫ z, majorant α z ∂strip := by
  intro a value
  obtain ⟨hi, _, _, hsum⟩ := integrated_series ha hb hc hχ hχb hq hqb hs hΔ h
  have htail : HasSum (fun m => a (m+1)) (value - a 0) := by
    simpa [a, value] using (hasSum_nat_add_iff' 1).mpr hsum
  have hg := (hasSum_geometric_of_lt_one (by linarith [h.lip_nonneg] : 0 ≤ 4*L)
    (by linarith [h.small])).mul_left (16*c*Q*B*L)
  refine ⟨htail, htail.norm_le_of_bounded (hg.mul_right (∫ z, majorant α z ∂strip)) ?_⟩
  intro m
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (hi (m+1)).norm ((majorant_integrable ha hb 3).const_mul _) ?_)
  intro z
  exact (term_bound ha hb hc hχb hqb hs h (m+1) z).trans_eq (by ring)

end GsqgSingular.GraphKernel
