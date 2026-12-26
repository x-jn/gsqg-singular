/- Jianuo Xu, CC BY 4.0.
   The scalar integrating factor argument adapts Gsqg/Lifetime.lean in
   x-jn/gsqg-blowup at 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.WeightedDrift
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# A moving cutoff and an approximate solution

The comparison trajectory W may have nonzero residual. The transport of
the cutoff by the actual velocity is retained in the defect. In particular
a cutoff stationary in space incurs a term involving the full velocity.
No bound on this term is inferred from unweighted scalar energy.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Real Topology

namespace GsqgSingular.LocalComparison
open UniformDecay EnergyUnique

variable {α S t : ℝ} {f : Field} {θ W χ : Path} {u : Velocity}

/-- Squared physical L² norm on one period cell. -/
def mass (a : Field) : ℝ := ∫ x in cell, a x ^ 2

/-- The error localized by χ, without assumptions on its sign. -/
def masked (χ θ W : Path) : Path := fun t x => χ t x * (θ t x - W t x)

/-- The defect of the comparison trajectory for the actual multiplier. -/
def residual (α S : ℝ) (W : Path) : Path := fun t x =>
  time S W t x + fderiv ℝ (W t) x (Synthesis.velocity α (W t) x)

/-- The material derivative of the cutoff, using the actual velocity. -/
def material (S : ℝ) (χ : Path) (u : Velocity) : Path := fun t x =>
  time S χ t x + fderiv ℝ (χ t) x (u t x)

/-- The two errors unrelated to the linearized drift are kept together. -/
def defect (α S : ℝ) (χ θ W : Path) (u : Velocity) : Path := fun t x =>
  material S χ u t x * (θ t x - W t x) - χ t x * residual α S W t x

theorem mass_nonneg (a : Field) : 0 ≤ mass a := integral_nonneg fun _ => sq_nonneg _

theorem masked_regular (h : Solves α f S θ u) (hW : Regular S W) (hχ : Regular S χ) :
    Regular S (masked χ θ W) where
  positive := h.positive
  smooth := hχ.smooth.mul (h.smooth.sub hW.smooth)
  periodic s hs x k := by
    simp only [masked, hχ.periodic s hs x k, h.periodic s hs x k, hW.periodic s hs x k]

theorem mass_continuous {a : Path} (ha : Regular S a) :
    ContinuousOn (fun s => mass (a s)) (Icc 0 S) :=
  continuous_integral (F := fun t x => a t x ^ 2)
    ((ha.smooth.continuousOn.pow 2).mono (prod_mono_right (subset_univ _)))

private theorem mass_deriv {a : Path} (ha : Regular S a) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => mass (a s)) (∫ x in cell, 2 * a t x * time S a t x) t := by
  refine deriv_integral (F := fun t x => a t x ^ 2)
    (D := fun t x => 2 * a t x * time S a t x)
    ((ha.smooth.continuousOn.pow 2).mono (prod_mono_right (subset_univ _)))
    (((continuousOn_const.mul ha.smooth.continuousOn).mul ha.time_reg.smooth.continuousOn).mono
      (prod_mono_right (subset_univ _))) ?_ ht
  intro s hs x _
  have h := (ha.time_deriv (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact (h.pow 2).congr_deriv (by simp)

private theorem defect_continuous (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) (hχ : Regular S χ) (ht : t ∈ Icc 0 S) :
    Continuous (defect α S χ θ W u t) := by
  have hc := (hχ.slice ht).1
  have hw := hW.slice ht
  have hv := (Synthesis.velocity_smooth hu hw).continuous
  exact (((hχ.time_reg.slice ht).1.continuous.add
    ((hc.continuous_fderiv (by simp)).clm_apply (velocity_slice h ht).continuous)).mul
    ((Lifetime.slice h ht).1.continuous.sub hw.1.continuous)).sub
      (hc.continuous.mul ((hW.time_reg.slice ht).1.continuous.add
        ((hw.1.continuous_fderiv (by simp)).clm_apply hv)))

/-- Cauchy--Schwarz with the same unnormalized area as the energy. -/
theorem integral_product {a b : Field} (ha : Continuous a) (hb : Continuous b) :
    |∫ x in cell, a x * b x| ≤ √(mass a) * √(mass b) := by
  let A := mass a
  let B := mass b
  let J := ∫ x in cell, a x * b x
  have hA := mass_nonneg a
  have hB := mass_nonneg b
  by_cases hz : A = 0
  · have h := (integral_eq_zero_iff_of_nonneg
      (f := fun x => a x ^ 2) (μ := volume.restrict cell) (fun _ => sq_nonneg _)
      ((ha.pow 2).continuousOn.integrableOn_compact Gradient.cell_compact)).mp hz
    have hJ : J = 0 := by
      unfold J
      rw [show (0:ℝ) = ∫ _ : Point in cell, (0:ℝ) by simp]
      apply integral_congr_ae
      filter_upwards [h] with x hx
      have he : a x = 0 := sq_eq_zero_iff.mp hx
      exact mul_eq_zero_of_left he _
    exact (show |J| ≤ _ from by rw [hJ, abs_zero]; positivity)
  have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
  have hi : IntegrableOn (fun x => J ^ 2 * a x ^ 2) cell :=
    (continuous_const.mul (ha.pow 2)).continuousOn.integrableOn_compact Gradient.cell_compact
  have hj : IntegrableOn (fun x => 2 * J * A * (a x * b x)) cell :=
    (continuous_const.mul (ha.mul hb)).continuousOn.integrableOn_compact Gradient.cell_compact
  have hk : IntegrableOn (fun x => A ^ 2 * b x ^ 2) cell :=
    (continuous_const.mul (hb.pow 2)).continuousOn.integrableOn_compact Gradient.cell_compact
  have ht : 0 ≤ ∫ x in cell, J ^ 2 * a x ^ 2 - 2 * J * A * (a x * b x) + A ^ 2 * b x ^ 2 := by
    apply integral_nonneg
    intro x
    change 0 ≤ J ^ 2 * a x ^ 2 - 2 * J * A * (a x * b x) + A ^ 2 * b x ^ 2
    nlinarith only [sq_nonneg (J * a x - A * b x)]
  have hm : IntegrableOn (fun x => J ^ 2 * a x ^ 2 - 2 * J * A * (a x * b x)) cell :=
    hi.sub hj
  rw [integral_add hm hk, integral_sub hi hj, integral_const_mul, integral_const_mul,
    integral_const_mul] at ht
  change 0 ≤ J ^ 2 * A - 2 * J * A * J + A ^ 2 * B at ht
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  change J ^ 2 ≤ A * B
  apply le_of_mul_le_mul_left _ hpos
  linarith only [ht]

/-- Algebraic separation of the material derivative into the masked model
defect and the velocity difference acting on the model. -/
theorem masked_transport (h : Solves α f S θ u) (hW : Regular S W) (hχ : Regular S χ)
    (ht : t ∈ Ioo 0 S) (x : Point) :
    time S (masked χ θ W) t x + fderiv ℝ (masked χ θ W t) x (u t x) =
      defect α S χ θ W u t x - χ t x *
        fderiv ℝ (W t) x (u t x - Synthesis.velocity α (W t) x) := by
  have ht' := Ioo_subset_Icc_self ht
  have hi := Icc_mem_nhds ht.1 ht.2
  have hd := ((hχ.time_deriv ht' x).hasDerivAt hi).mul
    (((h.transport t ht' x).hasDerivAt hi).sub ((hW.time_deriv ht' x).hasDerivAt hi))
  have he := (((masked_regular h hW hχ).time_deriv ht' x).hasDerivAt hi).unique hd
  have hc := (hχ.slice ht').1.differentiable (by simp) x
  have hw := (hW.slice ht').1.differentiable (by simp) x
  have hh := (Lifetime.slice h ht').1.differentiable (by simp) x
  change _ + fderiv ℝ (χ t * (θ t - W t)) x (u t x) = _
  rw [he, fderiv_mul hc (hh.sub hw), fderiv_sub hh hw]
  change time S χ t x * (θ t x - W t x) + χ t x *
      (-(fderiv ℝ (θ t) x (u t x)) - time S W t x) +
    (χ t x * (fderiv ℝ (θ t) x (u t x) - fderiv ℝ (W t) x (u t x)) +
      (θ t x - W t x) * fderiv ℝ (χ t) x (u t x)) = _
  simp only [defect, material, residual, map_sub]
  ring

/-- Exact identity including the flux through the moving cutoff. -/
theorem moving_identity (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) (hχ : Regular S χ) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => mass (masked χ θ W s))
      ((∫ x in cell, 2 * χ t x ^ 2 * (θ t x - W t x) *
        -(fderiv ℝ (W t) x (u t x - Synthesis.velocity α (W t) x))) +
        2 * ∫ x in cell, masked χ θ W t x * defect α S χ θ W u t x) t := by
  have ht' := Ioo_subset_Icc_self ht
  let a := masked χ θ W t
  let V := Synthesis.velocity α (W t)
  have ha := masked_regular h hW hχ
  have hat := ha.slice ht'
  have hU := velocity_slice h ht'
  have hV : Continuous V := (Synthesis.velocity_smooth hu (hW.slice ht')).continuous
  have hz := transport_cancellation (hat.1.of_le (by simp)) hat.2 hU (h.velocityPeriodic t ht')
    (FourierDeriv.solution_divergence_free h ht')
  have hi : IntegrableOn (fun x => 2 * a x * time S (masked χ θ W) t x) cell :=
    ((continuous_const.mul hat.1.continuous).mul
      (ha.time_reg.slice ht').1.continuous).continuousOn.integrableOn_compact Gradient.cell_compact
  have hj : IntegrableOn (fun x => 2 * a x * fderiv ℝ a x (u t x)) cell :=
    ((continuous_const.mul hat.1.continuous).mul
      ((hat.1.continuous_fderiv (by simp)).clm_apply hU.continuous)).continuousOn.integrableOn_compact
        Gradient.cell_compact
  have hk : IntegrableOn (fun x => 2 * χ t x ^ 2 * (θ t x - W t x) *
        -(fderiv ℝ (W t) x (u t x - V x))) cell :=
    (((continuous_const.mul ((hχ.slice ht').1.continuous.pow 2)).mul
      ((Lifetime.slice h ht').1.continuous.sub (hW.slice ht').1.continuous)).mul
      (((hW.slice ht').1.continuous_fderiv (by simp)).clm_apply
        (hU.continuous.sub hV)).neg).continuousOn.integrableOn_compact Gradient.cell_compact
  have hl : IntegrableOn (fun x => 2 * (a x * defect α S χ θ W u t x)) cell :=
    (continuous_const.mul (hat.1.continuous.mul (defect_continuous hu h hW hχ ht'))).continuousOn
      |>.integrableOn_compact Gradient.cell_compact
  apply (mass_deriv ha ht).congr_deriv
  rw [← add_zero (∫ x in cell, 2 * a x * time S (masked χ θ W) t x), ← hz,
    ← integral_add hi hj, ← integral_const_mul, ← integral_add hk hl]
  apply integral_congr_ae
  filter_upwards with x
  have hm := masked_transport h hW hχ ht x
  rw [← mul_add, hm]
  change 2 * (χ t x * (θ t x - W t x)) * _ = _ +
    2 * (χ t x * (θ t x - W t x) * defect α S χ θ W u t x)
  unfold V
  ring

/-- Integrated coefficient on the initial interval. This definition is used
below only for coefficients continuous on the closed slab. -/
def primitive (g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, g t

private theorem primitive_rules {g : ℝ → ℝ} (hS : 0 ≤ S) (hg : ContinuousOn g (Icc 0 S)) :
    ContinuousOn (primitive g) (Icc 0 S) ∧
    ∀ t ∈ Ioo 0 S, HasDerivAt (primitive g) (g t) t := by
  constructor
  · have hi : IntegrableOn g (uIcc 0 S) := by
      rw [uIcc_of_le hS]
      exact hg.integrableOn_Icc
    have hh := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le hS] at hh
    exact hh
  · intro t ht
    have h' := hg.mono (Ioo_subset_Icc_self (a := 0) (b := S))
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (h'.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact hg.mono (Icc_subset_Icc_right ht.2.le)

private theorem regularized_slope {D E c b ε : ℝ} (hE : 0 ≤ E)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hε : 0 < ε)
    (hd : D ≤ 2 * c * E + 2 * b * √E) :
    D / (2 * √(E + ε ^ 2)) ≤ c * √(E + ε ^ 2) + b := by
  have hp : 0 < E + ε ^ 2 := add_pos_of_nonneg_of_pos hE (sq_pos_of_pos hε)
  apply (div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.2 hp))).mpr
  have h₁ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := E) (sq_nonneg ε)) hc
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := E) (sq_nonneg ε))) hb
  have h₃ := congrArg (c * ·) (Real.sq_sqrt hp.le)
  linarith only [h₁, h₂, h₃, hd]

/-- Inhomogeneous estimate for the square root of a nonnegative energy.
Regularization by ε² handles interior zeros and the case of identical
initial data. No differentiability of the square root at zero is assumed. -/
theorem sqrt_gronwall {E c b : ℝ → ℝ} (hS : 0 ≤ S)
    (hE : ContinuousOn E (Icc 0 S)) (hc : ContinuousOn c (Icc 0 S))
    (hb : ContinuousOn b (Icc 0 S)) (hn : ∀ x ∈ Icc 0 S, 0 ≤ E x)
    (hcn : ∀ x ∈ Ioo 0 S, 0 ≤ c x) (hbn : ∀ x ∈ Ioo 0 S, 0 ≤ b x)
    (hd : ∀ x ∈ Ioo 0 S, ∃ D, HasDerivAt E D x ∧
      D ≤ 2 * c x * E x + 2 * b x * √(E x)) :
    √(E S) ≤ (√(E 0) + ∫ t in (0 : ℝ)..S, b t * Real.exp (-(primitive c t))) *
      Real.exp (primitive c S) := by
  let H (x : ℝ) := Real.exp (-(primitive c x))
  let J := primitive (fun x => b x * H x)
  obtain ⟨hC, hC'⟩ := primitive_rules hS hc
  have hH : ContinuousOn H (Icc 0 S) := Real.continuous_exp.comp_continuousOn hC.neg
  obtain ⟨hJ, hJ'⟩ := primitive_rules hS (hb.mul hH)
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  change √(E S) * H S ≤ √(E 0) + J S
  apply le_of_forall_pos_le_add
  intro ε hε
  let F (x : ℝ) := √(E x + ε ^ 2) * H x - J x
  have hF (x : ℝ) (hx : x ∈ interior (Icc 0 S)) :
      ∃ D, HasDerivAt F D x ∧ D ≤ 0 := by
    rw [interior_Icc] at hx
    have hx' := hn x (Ioo_subset_Icc_self hx)
    have hp := add_pos_of_nonneg_of_pos hx' (sq_pos_of_pos hε)
    obtain ⟨d, hd', hle⟩ := hd x hx
    have hdH : HasDerivAt H (-c x * H x) x := by
      convert (hC' x hx).neg.exp using 1
      simp only [H, Pi.neg_apply, mul_comm]
    refine ⟨_, ((((hd'.add_const (ε ^ 2)).sqrt hp.ne').mul hdH).sub (hJ' x hx)), ?_⟩
    have h := regularized_slope hx' (hcn x hx) (hbn x hx) hε hle
    simp only [Pi.mul_apply]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ H x from (Real.exp_pos _).le)]
  have hmono : AntitoneOn F (Icc 0 S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
      ((((hE.add continuousOn_const).sqrt).mul hH).sub hJ) ?_ ?_
    · intro x hx
      obtain ⟨d, hd', _⟩ := hF x hx
      exact hd'.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd', hle⟩ := hF x hx
      exact hd'.deriv.trans_le hle
  have hv := hmono (left_mem_Icc.mpr hS) (right_mem_Icc.mpr hS) hS
  have hH₀ : H 0 = 1 := by simp [H, primitive]
  have hJ₀ : J 0 = 0 := by simp [J, primitive]
  simp only [F, hH₀, hJ₀, mul_one, sub_zero] at hv
  have h0 : √(E 0 + ε ^ 2) ≤ √(E 0) + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt (hn 0 (left_mem_Icc.mpr hS)),
      mul_nonneg (Real.sqrt_nonneg (E 0)) hε.le]
  have hs := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := E S) (sq_nonneg ε)))
    (show 0 ≤ H S from (Real.exp_pos _).le)
  linarith only [hv, h0, hs]

/-- Half the growth coefficient for the squared norm. -/
def rate (α : ℝ) (W : Path) (t : ℝ) : ℝ := (2 - α) * (wiener α (W t)).toReal / 2

/-- Additive cost in the L² comparison. The derivative bound K is needed
only where the cutoff is nonzero. -/
def loss (α S : ℝ) (χ θ W : Path) (u : Velocity) (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  4 * (wiener (α - 1) (χ t)).toReal * K t * √(mass (θ t - W t)) +
    √(mass (defect α S χ θ W u t))

/-- Rate of change of the local squared distance from any regular model. -/
theorem differential_inequality (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) (hχ : Regular S χ) (ht : t ∈ Ioo 0 S)
    {K : ℝ → ℝ} (hK : 0 ≤ K t)
    (hbd : ∀ x ∈ cell, χ t x ≠ 0 →
      |fderiv ℝ (W t) x (1,0)| ≤ K t ∧ |fderiv ℝ (W t) x (0,1)| ≤ K t) :
    ∃ D, HasDerivAt (fun s => mass (masked χ θ W s)) D t ∧
      D ≤ 2 * rate α W t * mass (masked χ θ W t) +
        2 * loss α S χ θ W u K t * √(mass (masked χ θ W t)) := by
  have ht' := Ioo_subset_Icc_self ht
  have hθ := Lifetime.slice h ht'
  have hw := hW.slice ht'
  have he : SmoothPeriodic (fun x => θ t x - W t x) :=
    ⟨hθ.1.sub hw.1, fun x k => congrArg₂ (· - ·) (hθ.2 x k) (hw.2 x k)⟩
  have hu' := (velocity_slice h ht').continuous
  have hv := (Synthesis.velocity_smooth hu hw).continuous
  have hl := Parseval.velocityLaw_sub hθ.1.continuous hw.1.continuous hu' hv
    (h.law t ht') (Synthesis.velocity_law hu hw)
  have h₁ := WeightedDrift.localized_bound hα hu (hχ.slice ht') he hw
    (hu'.sub hv) hl hK hbd
  have h₂ := integral_product (((masked_regular h hW hχ).slice ht').1.continuous)
    (defect_continuous hu h hW hχ ht')
  refine ⟨_, moving_identity hu h hW hχ ht, ?_⟩
  apply (add_le_add ((le_abs_self _).trans h₁)
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) zero_le_two)).trans_eq
  simp only [rate, loss, mass, masked, Pi.sub_apply]
  ring

theorem cutoff_finite (hα : 1 < α) (hu : α ≤ 2) {a : Field} (ha : SmoothPeriodic a) :
    wiener (α - 1) a ≠ ⊤ := by
  have hm := (WeightedDrift.cutoff_hasSum hα hu ha).summable
  have hn (k : Mode) := mul_nonneg (Wiener.power_nonneg (α - 1) k)
    (norm_nonneg (fourier a k))
  have h : wiener (α - 1) a =
      ENNReal.ofReal (∑' k, freq k ^ (α - 1) * ‖fourier a k‖) := by
    rw [wiener, ENNReal.ofReal_tsum_of_nonneg hn hm]
    apply tsum_congr
    intro k
    by_cases hk : k = 0
    · simp [hk, Real.zero_rpow (sub_pos.mpr hα).ne']
    rw [ite_eq_right hk, freq_rpow]
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem cutoff_continuous (hα : 1 < α) (hu : α ≤ 2) (hχ : Regular S χ) :
    ContinuousOn (fun t => (wiener (α - 1) (χ t)).toReal) (Icc 0 S) := by
  obtain ⟨B, hB, hm⟩ := hχ.bound 2
  refine (continuousOn_tsum (s := Icc 0 S)
    (f := fun k t => freq k ^ (α - 1) * ‖fourier (χ t) k‖)
    (fun k => continuousOn_const.mul (hχ.coeff_smooth k).continuousOn.norm) hB ?_).congr
    (fun _ ht => (WeightedDrift.cutoff_hasSum hα hu (hχ.slice ht)).tsum_eq.symm)
  intro k t ht
  have hle : freq k ^ (α - 1) ≤ freq k ^ α := by
    by_cases hk : k = 0
    · simp [hk, Real.zero_rpow (sub_pos.mpr hα).ne', Real.zero_rpow (zero_lt_one.trans hα).ne']
    exact Real.rpow_le_rpow_of_exponent_le (one_le_freq hk) (sub_le_self _ zero_le_one)
  rw [Real.norm_of_nonneg (mul_nonneg (Wiener.power_nonneg _ _) (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (hle.trans (Wiener.power_le hα hu k))
    (norm_nonneg _)).trans (hm k t ht)

theorem defect_joint (hu : α ≤ 2) (h : Solves α f S θ u) (hW : Regular S W)
    (hχ : Regular S χ) :
    ContinuousOn (Function.uncurry (defect α S χ θ W u)) (Icc 0 S ×ˢ (univ : Set Point)) := by
  have hmat := hχ.time_reg.smooth.continuousOn.add
    ((Gradient.continuousOn_spatial _ hχ.smooth).clm_apply h.velocitySmooth.continuousOn)
  have hres := hW.time_reg.smooth.continuousOn.add
    ((Gradient.continuousOn_spatial _ hW.smooth).clm_apply
      (Interaction.velocity_smooth hu hW).continuousOn)
  exact (hmat.mul (h.smooth.continuousOn.sub hW.smooth.continuousOn)).sub
    (hχ.smooth.continuousOn.mul hres)

theorem loss_continuous (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) (hχ : Regular S χ) {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 S)) :
    ContinuousOn (loss α S χ θ W u K) (Icc 0 S) := by
  have herr : ContinuousOn (fun t => mass (θ t - W t)) (Icc 0 S) :=
    continuous_integral (F := fun t x => (θ t x - W t x) ^ 2)
      (((h.smooth.continuousOn.sub hW.smooth.continuousOn).pow 2).mono
        (prod_mono_right (subset_univ _)))
  have hd : ContinuousOn (fun t => mass (defect α S χ θ W u t)) (Icc 0 S) :=
    continuous_integral (F := fun t x => (defect α S χ θ W u t x) ^ 2)
      (((defect_joint hu h hW hχ).pow 2).mono (prod_mono_right (subset_univ _)))
  exact (((continuousOn_const.mul (cutoff_continuous hα hu hχ)).mul hK).mul herr.sqrt).add hd.sqrt

/-- Every regular comparison trajectory admits a common bound on the
two coordinate derivatives throughout the closed time slab. -/
theorem exists_K (hW : Regular S W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 S, ∀ x ∈ cell,
      |fderiv ℝ (W t) x (1,0)| ≤ K ∧ |fderiv ℝ (W t) x (0,1)| ≤ K := by
  obtain ⟨A,hA⟩ := (hW.spatial_reg (1,0)).bounded
  obtain ⟨B,hB⟩ := (hW.spatial_reg (0,1)).bounded
  refine ⟨max 0 (max A B), le_max_left _ _, ?_⟩
  intro t ht x hx
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact ⟨(hA t ht x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hB t ht x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Physical L² comparison against any smooth periodic trajectory, for
every time in a closed slab. The loss contains both the global unmasked
error times a cutoff seminorm and the exact flux and residual defect. -/
theorem comparison (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) (hχ : Regular S χ) {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 S))
    (hKn : ∀ t ∈ Ioo 0 S, 0 ≤ K t)
    (hbd : ∀ t ∈ Ioo 0 S, ∀ x ∈ cell, χ t x ≠ 0 →
      |fderiv ℝ (W t) x (1,0)| ≤ K t ∧ |fderiv ℝ (W t) x (0,1)| ≤ K t)
    (ht : t ∈ Icc 0 S) :
    √(mass (masked χ θ W t)) ≤
      (√(mass (masked χ θ W 0)) + ∫ r in (0 : ℝ)..t,
        loss α S χ θ W u K r * Real.exp (-(primitive (rate α W) r))) *
      Real.exp (primitive (rate α W) t) := by
  have hc : ContinuousOn (rate α W) (Icc 0 S) :=
    (continuousOn_const.mul (Wiener.continuousOn hα hu hW)).div_const 2
  have hi : Icc 0 t ⊆ Icc 0 S := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  have ho : Ioo 0 t ⊆ Ioo 0 S := fun _ hx => ⟨hx.1, hx.2.trans_le ht.2⟩
  refine sqrt_gronwall ht.1 ((mass_continuous (masked_regular h hW hχ)).mono hi)
    (hc.mono hi) ((loss_continuous hα hu h hW hχ hK).mono hi)
    (fun _ _ => mass_nonneg _) ?_ ?_ (fun r hr =>
      differential_inequality hα hu h hW hχ (ho hr) (hKn r (ho hr)) (hbd r (ho hr)))
  · intro r _
    unfold rate
    have := sub_nonneg.mpr hu
    positivity
  · intro r hr
    unfold loss
    have := hKn r (ho hr)
    positivity


/-! ## Comparison between nested cutoffs

The exterior velocity is left inside the residual of the model. In
particular the commutator term below uses only the larger localized
error. The flux is signed and may be estimated after time integration.
-/

variable {η : Path}

/-- The signed flux for the density χ²(θ−W)². -/
def flux (S : ℝ) (χ θ W : Path) (u : Velocity) (t : ℝ) : ℝ :=
  ∫ x in cell, 2 * masked χ θ W t x *
    (material S χ u t x * (θ t x - W t x))

/-- Masked residual in which the nonlocal exterior contribution to the
velocity is retained. If e = θ−W, the velocity here is DW + D((1−η)e). -/
def forcing (α S : ℝ) (χ η θ W : Path) (u : Velocity) : Path := fun t x =>
  χ t x * (time S W t x + fderiv ℝ (W t) x
    (u t x - Synthesis.velocity α (masked η θ W t) x))

/-- Coefficient on the larger localized error. -/
def cost (α : ℝ) (χ W : Path) (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 - α) * (wiener α (W t)).toReal +
    8 * (wiener (α - 1) (χ t)).toReal * K t + 1

theorem forcing_joint (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) (hχ : Regular S χ) (hη : Regular S η) :
    ContinuousOn (Function.uncurry (forcing α S χ η θ W u))
      (Icc 0 S ×ˢ (univ : Set Point)) := by
  have hv := Interaction.velocity_smooth hu (masked_regular h hW hη)
  exact hχ.smooth.continuousOn.mul (hW.time_reg.smooth.continuousOn.add
    ((Gradient.continuousOn_spatial _ hW.smooth).clm_apply
      (h.velocitySmooth.continuousOn.sub hv.continuousOn)))

theorem flux_continuous (h : Solves α f S θ u) (hW : Regular S W) (hχ : Regular S χ) :
    ContinuousOn (flux S χ θ W u) (Icc 0 S) := by
  have hmat := hχ.time_reg.smooth.continuousOn.add
    ((Gradient.continuousOn_spatial _ hχ.smooth).clm_apply h.velocitySmooth.continuousOn)
  refine continuous_integral (F := fun t x => 2 * masked χ θ W t x *
    (material S χ u t x * (θ t x - W t x))) ?_
  exact (((continuousOn_const.mul (masked_regular h hW hχ).smooth.continuousOn).mul
    (hmat.mul (h.smooth.continuousOn.sub hW.smooth.continuousOn))).mono
      (prod_mono_right (subset_univ _)))

private theorem forcing_continuous (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) (hχ : Regular S χ) (hη : Regular S η) (ht : t ∈ Icc 0 S) :
    Continuous (forcing α S χ η θ W u t) := by
  have hc := (hχ.slice ht).1.continuous
  have hw := hW.slice ht
  have hv := (Synthesis.velocity_smooth hu ((masked_regular h hW hη).slice ht)).continuous
  exact hc.mul ((hW.time_reg.slice ht).1.continuous.add
    ((hw.1.continuous_fderiv (by simp)).clm_apply
      ((velocity_slice h ht).continuous.sub hv)))

private theorem nested_eq (hn : ∀ x, χ t x * η t x = χ t x) (x : Point) :
    χ t x * masked η θ W t x = masked χ θ W t x := by
  simp only [masked, ← mul_assoc, hn]

/-- Exact separation of the near linearized drift and the signed flux. -/
theorem nested_identity (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) (hχ : Regular S χ) (hη : Regular S η) (ht : t ∈ Ioo 0 S)
    (hn : ∀ x, χ t x * η t x = χ t x) :
    HasDerivAt (fun s => mass (masked χ θ W s))
      ((∫ x in cell, 2 * χ t x ^ 2 * masked η θ W t x *
        -(fderiv ℝ (W t) x (Synthesis.velocity α (masked η θ W t) x))) +
      flux S χ θ W u t -
        2 * ∫ x in cell, masked χ θ W t x * forcing α S χ η θ W u t x) t := by
  have ht' := Ioo_subset_Icc_self ht
  let a := masked χ θ W t
  let b := masked η θ W t
  let U := Synthesis.velocity α (W t)
  let V := Synthesis.velocity α b
  have ha : Continuous a := ((masked_regular h hW hχ).slice ht').1.continuous
  have hb := (masked_regular h hW hη).slice ht'
  have hc := (hχ.slice ht').1.continuous
  have he := (Lifetime.slice h ht').1.continuous.sub (hW.slice ht').1.continuous
  have hw := (hW.slice ht').1.continuous_fderiv (by simp)
  have hu' := (velocity_slice h ht').continuous
  have hU : Continuous U := (Synthesis.velocity_smooth hu (hW.slice ht')).continuous
  have hV : Continuous V := (Synthesis.velocity_smooth hu hb).continuous
  have hm : Continuous (material S χ u t) :=
    (hχ.time_reg.slice ht').1.continuous.add
      (((hχ.slice ht').1.continuous_fderiv (by simp)).clm_apply hu')
  have h₁ : IntegrableOn (fun x => 2 * χ t x ^ 2 * (θ t x - W t x) *
      -(fderiv ℝ (W t) x (u t x - U x))) cell :=
    (((continuous_const.mul (hc.pow 2)).mul he).mul
      (hw.clm_apply (hu'.sub hU)).neg).continuousOn.integrableOn_compact Gradient.cell_compact
  have h₂ : IntegrableOn (fun x => 2 * (a x * defect α S χ θ W u t x)) cell :=
    (continuous_const.mul (ha.mul (defect_continuous hu h hW hχ ht'))).continuousOn
      |>.integrableOn_compact Gradient.cell_compact
  have h₃ : IntegrableOn (fun x => 2 * χ t x ^ 2 * b x *
      -(fderiv ℝ (W t) x (V x))) cell :=
    (((continuous_const.mul (hc.pow 2)).mul hb.1.continuous).mul
      (hw.clm_apply hV).neg).continuousOn.integrableOn_compact Gradient.cell_compact
  have h₄ : IntegrableOn (fun x => 2 * a x *
      (material S χ u t x * (θ t x - W t x))) cell :=
    ((continuous_const.mul ha).mul (hm.mul he)).continuousOn.integrableOn_compact
      Gradient.cell_compact
  have h₃₄ : IntegrableOn (fun x => 2 * χ t x ^ 2 * b x *
      -(fderiv ℝ (W t) x (V x)) +
      2 * a x * (material S χ u t x * (θ t x - W t x))) cell :=
    h₃.add h₄
  have h₅ : IntegrableOn (fun x => 2 * (a x * forcing α S χ η θ W u t x)) cell :=
    (continuous_const.mul (ha.mul (forcing_continuous hu h hW hχ hη ht'))).continuousOn
      |>.integrableOn_compact Gradient.cell_compact
  apply (moving_identity hu h hW hχ ht).congr_deriv
  unfold flux
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂,
    ← integral_add h₃ h₄, ← integral_sub h₃₄ h₅]
  apply integral_congr_ae
  filter_upwards with x
  have hx : 2 * χ t x ^ 2 * b x = 2 * χ t x ^ 2 * (θ t x - W t x) := by
    rw [mul_assoc, sq, mul_assoc, nested_eq hn]
    simp only [masked]
    ring
  rw [hx]
  simp only [a, V, U, b, masked, defect, residual, forcing, map_sub]
  ring

private theorem mass_nested (h : Solves α f S θ u) (hW : Regular S W)
    (hχ : Regular S χ) (hη : Regular S η) (ht : t ∈ Icc 0 S)
    (hn : ∀ x, χ t x * η t x = χ t x) (hb : ∀ x ∈ cell, |χ t x| ≤ 1) :
    mass (masked χ θ W t) ≤ mass (masked η θ W t) := by
  have ha := ((masked_regular h hW hχ).slice ht).1.continuous
  have hc := ((masked_regular h hW hη).slice ht).1.continuous
  refine setIntegral_mono_on
    ((ha.pow 2).continuousOn.integrableOn_compact Gradient.cell_compact)
    ((hc.pow 2).continuousOn.integrableOn_compact Gradient.cell_compact)
    measurableSet_Icc ?_
  intro x hx
  rw [← nested_eq hn, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (hb x hx))

private theorem paired_bound {A B C E F G : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hle : E ≤ F) (hC : |C| ≤ √E * √G) :
    A * E + B * √E * √F - 2 * C ≤ (A + B + 1) * F + G := by
  have h₁ := mul_le_mul_of_nonneg_left hle hA
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg F)) hB
  rw [← sq, Real.sq_sqrt hF] at h₂
  have h₃ := sq_nonneg (√E - √G)
  rw [sub_sq, Real.sq_sqrt hE, Real.sq_sqrt hG] at h₃
  linarith only [h₁, h₂, h₃, hle, (neg_le_abs _).trans hC]

/-- Differential estimate between nested cutoffs. The velocity in the
flux has not been truncated or estimated. -/
theorem nested_inequality (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) (hχ : Regular S χ) (hη : Regular S η) (ht : t ∈ Ioo 0 S)
    (hn : ∀ x, χ t x * η t x = χ t x) (hb : ∀ x ∈ cell, |χ t x| ≤ 1)
    {K : ℝ → ℝ} (hK : 0 ≤ K t)
    (hbd : ∀ x ∈ cell, χ t x ≠ 0 →
      |fderiv ℝ (W t) x (1,0)| ≤ K t ∧ |fderiv ℝ (W t) x (0,1)| ≤ K t) :
    ∃ D, HasDerivAt (fun s => mass (masked χ θ W s)) D t ∧
      D ≤ flux S χ θ W u t + cost α χ W K t * mass (masked η θ W t) +
        mass (forcing α S χ η θ W u t) := by
  have ht' := Ioo_subset_Icc_self ht
  have he := (masked_regular h hW hη).slice ht'
  have hw := hW.slice ht'
  have hz := (Synthesis.velocity_smooth hu he).continuous
  have hl := Synthesis.velocity_law hu he
  have h₁ := WeightedDrift.localized_bound hα hu (hχ.slice ht') he hw hz hl hK hbd
  simp only [nested_eq hn] at h₁
  have h₂ := integral_product (((masked_regular h hW hχ).slice ht').1.continuous)
    (forcing_continuous hu h hW hχ hη ht')
  have hle := mass_nested h hW hχ hη ht' hn hb
  have h₃ := paired_bound (A := (2 - α) * (wiener α (W t)).toReal)
    (B := 8 * (wiener (α - 1) (χ t)).toReal * K t)
    (mul_nonneg (sub_nonneg.mpr hu) ENNReal.toReal_nonneg)
    (by positivity) (mass_nonneg _) (mass_nonneg _) (mass_nonneg _) hle h₂
  refine ⟨_, nested_identity hu h hW hχ hη ht hn, ?_⟩
  unfold cost
  unfold mass at h₃ ⊢
  linarith only [(le_abs_self _).trans h₁, h₃]

private theorem integrate_slope {F G : ℝ → ℝ} (hS : 0 ≤ S)
    (hF : ContinuousOn F (Icc 0 S)) (hG : ContinuousOn G (Icc 0 S))
    (hd : ∀ x ∈ Ioo 0 S, ∃ D, HasDerivAt F D x ∧ D ≤ G x) :
    F S ≤ F 0 + ∫ t in (0 : ℝ)..S, G t := by
  obtain ⟨hP,hP'⟩ := primitive_rules hS hG
  have hmono : AntitoneOn (fun t => F t - primitive G t) (Icc 0 S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..) (hF.sub hP) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨_, hd', _⟩ := hd x hx
      exact (hd'.sub (hP' x hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨_, hd', hle⟩ := hd x hx
      exact (hd'.sub (hP' x hx)).deriv.trans_le (sub_nonpos.mpr hle)
  have hv := hmono (left_mem_Icc.mpr hS) (right_mem_Icc.mpr hS) hS
  simp only [primitive, intervalIntegral.integral_same, sub_zero] at hv
  exact sub_le_iff_le_add.mp hv

theorem cost_continuous (hα : 1 < α) (hu : α ≤ 2) (hW : Regular S W)
    (hχ : Regular S χ) {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 S)) :
    ContinuousOn (cost α χ W K) (Icc 0 S) :=
  ((continuousOn_const.mul (Wiener.continuousOn hα hu hW)).add
    ((continuousOn_const.mul (cutoff_continuous hα hu hχ)).mul hK)).add continuousOn_const

/-- One transition in a chain of cutoffs. The last two integrals are,
respectively, the signed transport through the moving cutoff and the
squared residual tested on the smaller region. -/
theorem nested_step (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) (hχ : Regular S χ) (hη : Regular S η)
    (hn : ∀ t ∈ Ioo 0 S, ∀ x, χ t x * η t x = χ t x)
    (hb : ∀ t ∈ Ioo 0 S, ∀ x ∈ cell, |χ t x| ≤ 1)
    {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 S)) (hKn : ∀ t ∈ Ioo 0 S, 0 ≤ K t)
    (hbd : ∀ t ∈ Ioo 0 S, ∀ x ∈ cell, χ t x ≠ 0 →
      |fderiv ℝ (W t) x (1,0)| ≤ K t ∧ |fderiv ℝ (W t) x (0,1)| ≤ K t)
    (ht : t ∈ Icc 0 S) :
    mass (masked χ θ W t) ≤ mass (masked χ θ W 0) +
      (∫ r in (0 : ℝ)..t, cost α χ W K r * mass (masked η θ W r)) +
      (∫ r in (0 : ℝ)..t, flux S χ θ W u r) +
      ∫ r in (0 : ℝ)..t, mass (forcing α S χ η θ W u r) := by
  have hi : Icc 0 t ⊆ Icc 0 S := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  have ho : Ioo 0 t ⊆ Ioo 0 S := fun _ hx => ⟨hx.1, hx.2.trans_le ht.2⟩
  have hf := flux_continuous h hW hχ
  have hc := (cost_continuous hα hu hW hχ hK).mul (mass_continuous (masked_regular h hW hη))
  have hd : ContinuousOn (fun r => mass (forcing α S χ η θ W u r)) (Icc 0 S) :=
    continuous_integral (F := fun r x => (forcing α S χ η θ W u r x) ^ 2)
      (((forcing_joint hu h hW hχ hη).pow 2).mono (prod_mono_right (subset_univ _)))
  have hstep := integrate_slope ht.1 ((mass_continuous (masked_regular h hW hχ)).mono hi)
    (((hf.add hc).add hd).mono hi) (fun r hr =>
      nested_inequality hα hu h hW hχ hη (ho hr) (hn r (ho hr)) (hb r (ho hr))
        (hKn r (ho hr)) (hbd r (ho hr)))
  have hi' {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 S)) :
      IntervalIntegrable a volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact ha.mono hi
  have hadd {a d : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 S)) (hd : ContinuousOn d (Icc 0 S)) :
      (∫ r in (0 : ℝ)..t, (a + d) r) =
        (∫ r in (0 : ℝ)..t, a r) + ∫ r in (0 : ℝ)..t, d r :=
    intervalIntegral.integral_add (hi' ha) (hi' hd)
  rw [hadd (hf.add hc) hd, hadd hf hc] at hstep
  simp only [Pi.mul_apply] at hstep
  exact hstep.trans_eq (by ring)

/-! ## Iterating the transitions -/

private theorem two_integrals {C q E b : ℝ → ℝ} {M ρ : ℝ} {i : ℕ}
    (hρ : 0 < ρ) (ht : t ∈ Icc 0 S) (hC : ContinuousOn C (Icc 0 S))
    (hq : ContinuousOn q (Icc 0 S)) (hE : ContinuousOn E (Icc 0 S))
    (hb : ContinuousOn b (Icc 0 S)) (hbn : ∀ r ∈ Icc 0 S, 0 ≤ b r)
    (hle : ∀ r ∈ Ioo 0 S, C r + q r ≤ b r)
    (hn : ∀ r ∈ Icc 0 S, 0 ≤ E r)
    (he : ∀ r ∈ Icc 0 S, E r ≤ M * ρ ^ i * Real.exp (primitive b r / ρ)) :
    (∫ r in (0 : ℝ)..t, C r * E r) + (∫ r in (0 : ℝ)..t, q r * E r) ≤
      M * ρ ^ (i+1) * Real.exp (primitive b t / ρ) - M * ρ ^ (i+1) := by
  have hS := ht.1.trans ht.2
  have hi : Icc 0 t ⊆ Icc 0 S := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  obtain ⟨hP,hP'⟩ := primitive_rules hS (hC.mul hE)
  obtain ⟨hQ,hQ'⟩ := primitive_rules hS (hq.mul hE)
  obtain ⟨hB,hB'⟩ := primitive_rules hS hb
  let W' (r : ℝ) := M * ρ ^ (i+1) * Real.exp (primitive b r / ρ)
  have hw : ContinuousOn W' (Icc 0 S) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (hB.div_const ρ))
  have hw' (r : ℝ) (hr : r ∈ Ioo 0 S) :
      HasDerivAt W' (b r * (M * ρ ^ i * Real.exp (primitive b r / ρ))) r := by
    apply ((((hB' r hr).div_const ρ).exp).const_mul (M * ρ ^ (i+1))).congr_deriv
    rw [pow_succ]
    field_simp
  have hf := ((hP.add hQ).sub hw).mono hi
  have h := integrate_slope ht.1 hf (G := fun _ => 0) continuousOn_const (by
    intro r hr
    have hm : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans_le ht.2⟩
    have hm' := Ioo_subset_Icc_self hm
    refine ⟨_, ((hP' r hm).add (hQ' r hm)).sub (hw' r hm), ?_⟩
    apply sub_nonpos.mpr
    simp only [Pi.mul_apply, ← add_mul]
    exact (mul_le_mul_of_nonneg_right (hle r hm) (hn r hm')).trans
      (mul_le_mul_of_nonneg_left (he r hm') (hbn r hm')))
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, W', primitive,
    intervalIntegral.integral_same, intervalIntegral.integral_zero,
    add_zero, zero_div, Real.exp_zero, mul_one] at h
  unfold primitive
  linarith only [h]

/-- A chain of N cutoffs, with common continuous growth majorant b.
The term q times the larger local mass is an allowed contribution to
the integrated flux and residual. Only its sum with the comparison
coefficient is charged to b. No uniform flux estimate is assumed to
follow from the ordinary solution hypotheses. -/
theorem nested_iterate (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (hW : Regular S W) {N : ℕ} {ψ : ℕ → Path} (hψ : ∀ i ≤ N, Regular S (ψ i))
    (hn : ∀ i < N, ∀ r ∈ Ioo 0 S, ∀ x, ψ (i+1) r x * ψ i r x = ψ (i+1) r x)
    (hf : ∀ i < N, ∀ r ∈ Ioo 0 S, ∀ x ∈ cell, |ψ (i+1) r x| ≤ 1)
    {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 S)) (hKn : ∀ r ∈ Ioo 0 S, 0 ≤ K r)
    (hbd : ∀ i < N, ∀ r ∈ Ioo 0 S, ∀ x ∈ cell, ψ (i+1) r x ≠ 0 →
      |fderiv ℝ (W r) x (1,0)| ≤ K r ∧ |fderiv ℝ (W r) x (0,1)| ≤ K r)
    {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    {b q : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 S)) (hbn : ∀ r ∈ Icc 0 S, 0 ≤ b r)
    (hq : ContinuousOn q (Icc 0 S))
    (hc : ∀ i < N, ∀ r ∈ Ioo 0 S, cost α (ψ (i+1)) W K r + q r ≤ b r)
    (h₀ : ∀ r ∈ Icc 0 S, mass (masked (ψ 0) θ W r) ≤ M)
    (hbudget : ∀ i < N, ∀ r ∈ Icc 0 S,
      mass (masked (ψ (i+1)) θ W 0) +
        (∫ s in (0 : ℝ)..r, flux S (ψ (i+1)) θ W u s) +
        (∫ s in (0 : ℝ)..r, mass (forcing α S (ψ (i+1)) (ψ i) θ W u s)) ≤
      M * ρ ^ (i+1) + ∫ s in (0 : ℝ)..r, q s * mass (masked (ψ i) θ W s))
    (ht : t ∈ Icc 0 S) :
    mass (masked (ψ N) θ W t) ≤ M * ρ ^ N * Real.exp (primitive b t / ρ) := by
  suffices hi : ∀ i ≤ N, ∀ r ∈ Icc 0 S, mass (masked (ψ i) θ W r) ≤
      M * ρ ^ i * Real.exp (primitive b r / ρ) from hi N le_rfl t ht
  intro i
  induction i with
  | zero =>
    intro _ r hr
    have hp : 0 ≤ primitive b r :=
      intervalIntegral.integral_nonneg hr.1 (fun x hx =>
        hbn x ⟨hx.1, hx.2.trans hr.2⟩)
    rw [pow_zero, mul_one]
    exact (h₀ r hr).trans (le_mul_of_one_le_right hM
      (Real.one_le_exp_iff.mpr (div_nonneg hp hρ.le)))
  | succ i ih =>
    intro hi r hr
    have hlt : i < N := hi
    have hp := hψ i hlt.le
    have hx := hψ (i+1) hi
    have hstep := nested_step hα hu h hW hx hp (hn i hlt) (hf i hlt)
      hK hKn (hbd i hlt) hr
    have hs := two_integrals hρ hr (cost_continuous hα hu hW hx hK) hq
      (mass_continuous (masked_regular h hW hp)) hb hbn (hc i hlt)
      (fun _ _ => mass_nonneg _) (ih hlt.le)
    linarith only [hstep, hbudget i hlt r hr, hs]

/-- A sufficient one-sided speed bound for controlling the signed flux. -/
theorem flux_le_of_pointwise (h : Solves α f S θ u) (hW : Regular S W)
    (hχ : Regular S χ) (hη : Regular S η) (ht : t ∈ Icc 0 S) {q : ℝ}
    (hq : ∀ x ∈ cell, 2 * χ t x * material S χ u t x ≤ q * η t x ^ 2) :
    flux S χ θ W u t ≤ q * mass (masked η θ W t) := by
  have ha := ((masked_regular h hW hχ).slice ht).1.continuous
  have hb := ((masked_regular h hW hη).slice ht).1.continuous
  have he := (Lifetime.slice h ht).1.continuous.sub (hW.slice ht).1.continuous
  have hm : Continuous (material S χ u t) :=
    (hχ.time_reg.slice ht).1.continuous.add
      (((hχ.slice ht).1.continuous_fderiv (by simp)).clm_apply (velocity_slice h ht).continuous)
  unfold flux mass
  rw [← integral_const_mul]
  refine setIntegral_mono_on
    (((continuous_const.mul ha).mul (hm.mul he)).continuousOn.integrableOn_compact
      Gradient.cell_compact)
    ((continuous_const.mul (hb.pow 2)).continuousOn.integrableOn_compact Gradient.cell_compact)
    measurableSet_Icc ?_
  intro x hx
  change 2 * (χ t x * (θ t x - W t x)) *
    (material S χ u t x * (θ t x - W t x)) ≤ q * (η t x * (θ t x - W t x)) ^ 2
  linarith only [mul_le_mul_of_nonneg_right (hq x hx) (sq_nonneg (θ t x - W t x))]

/-- Each smooth closed solution and pair of nested cutoffs admit some
finite flux coefficient. This bound depends on the solution and gives
no uniform control along a putative cascade. -/
theorem exists_flux_coefficient (h : Solves α f S θ u) (hW : Regular S W)
    (hχ : Regular S χ) (hη : Regular S η)
    (hn : ∀ r ∈ Ioo 0 S, ∀ x, χ r x * η r x = χ r x) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ r ∈ Ioo 0 S, flux S χ θ W u r ≤ q * mass (masked η θ W r) := by
  have hmat := hχ.time_reg.smooth.continuousOn.add
    ((Gradient.continuousOn_spatial _ hχ.smooth).clm_apply h.velocitySmooth.continuousOn)
  have hc : ContinuousOn (fun p : ℝ × Point => 2 * χ p.1 p.2 * material S χ u p.1 p.2)
      (Icc 0 S ×ˢ cell) :=
    (((continuousOn_const.mul hχ.smooth.continuousOn).mul hmat).mono
      (prod_mono_right (subset_univ _)))
  obtain ⟨q,hq⟩ := (isCompact_Icc.prod Gradient.cell_compact).exists_bound_of_continuousOn hc
  refine ⟨max q 0, le_max_right _ _, fun r hr =>
    flux_le_of_pointwise h hW hχ hη (Ioo_subset_Icc_self hr) ?_⟩
  intro x hx
  by_cases hzero : χ r x = 0
  · rw [hzero, mul_zero, zero_mul]
    exact mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have he : η r x = 1 := (mul_eq_left₀ hzero).mp (hn r hr x)
  rw [he, one_pow, mul_one]
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact (hq (r,x) ⟨Ioo_subset_Icc_self hr, hx⟩).trans (le_max_left _ _))

end GsqgSingular.LocalComparison
