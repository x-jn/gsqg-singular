/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/Wiener.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Horizontal.Mixed
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Horizontal convolution and analytic weights

Section 3.1. We first convolve positive measures. This keeps
all four pairings of the discrete and continuous parts and does not assume
translation invariance of the mixed measure. Densities are taken only after
proving absolute continuity under frequency addition.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace GsqgSingular.Horizontal.Wiener

open GsqgSingular.Horizontal.Mixed

/-- Convolution of the counting measure on any additive grid stays on the grid. -/
theorem atoms_conv_ac (g : ℤ ↪ ℝ) (hg : ∀ n m, g (n + m) = g n + g m) :
    (atoms g ∗ atoms g) ≪ atoms g := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
  have hz : ∀ n : ℤ, g n ∉ s :=
    ae_atoms_iff.mp (measure_eq_zero_iff_ae_notMem.mp h)
  have hi : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) :=
    (measurable_indicator_const_iff 1).mpr hs
  rw [← lintegral_indicator_one hs, Measure.lintegral_conv hi]
  simp only [atoms, lintegral_sum_measure, lintegral_dirac, ← hg, Set.indicator_of_notMem (hz _),
    tsum_zero]

/-- The mixed measure is closed under addition in the sense of null sets. -/
theorem mixed_conv_ac : (mixed ∗ mixed) ≪ mixed := by
  unfold mixed
  rw [Measure.conv_add, Measure.add_conv _ _ (atoms integers)]
  apply Measure.AbsolutelyContinuous.add_left
  · exact (Measure.conv_absolutelyContinuous .rfl).add_right _
  apply Measure.AbsolutelyContinuous.add_left
  · rw [Measure.conv_comm]
    exact (Measure.conv_absolutelyContinuous .rfl).add_right _
  exact (atoms_conv_ac integers (by simp)).add_right' _

/-- The first strip uses only the grid of step 1/N. -/
theorem first_conv_ac (N : ℕ) (hN : 0 < N) :
    (first N hN ∗ first N hN) ≪ first N hN :=
  atoms_conv_ac (firstGrid N hN) (by simp [add_div])

/-- Closure for all frequency measures dominated by a common reference measure. -/
theorem conv_ac {m μ ν : Measure ℝ} [SFinite m] (hm : (m ∗ m) ≪ m)
    (hμ : μ ≪ m) (hν : ν ≪ m) : (μ ∗ ν) ≪ m :=
  ((hμ.prod hν).map measurable_add).trans hm

/-- Density of the convolution of nonnegative input densities (`nl:star`). -/
def star (m : Measure ℝ) (g h : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  (m.withDensity g ∗ m.withDensity h).rnDeriv m

theorem measurable_star (m : Measure ℝ) (g h : ℝ → ℝ≥0∞) : Measurable (star m g h) :=
  Measure.measurable_rnDeriv _ _

theorem star_spec {m : Measure ℝ} [SigmaFinite m] (hm : (m ∗ m) ≪ m) (g h : ℝ → ℝ≥0∞) :
    m.withDensity (star m g h) = m.withDensity g ∗ m.withDensity h :=
  Measure.withDensity_rnDeriv_eq _ _
    (conv_ac hm (withDensity_absolutelyContinuous m g) (withDensity_absolutelyContinuous m h))

/-- Analytic radius weight in `nl:weight`, in extended nonnegative reals. -/
def analytic (ρ k : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ρ * |k|))

theorem measurable_analytic (ρ : ℝ) : Measurable (analytic ρ) :=
  (show Continuous (fun k : ℝ => Real.exp (ρ * |k|)) by fun_prop).measurable.ennreal_ofReal

theorem analytic_add {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : ℝ) :
    analytic ρ (x + y) ≤ analytic ρ x * analytic ρ y := by
  unfold analytic
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (abs_add_le x y) hρ))

private theorem conv_integral {μ ν : Measure ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(μ ∗ ν) = ∫⁻ z, f (z.1 + z.2) ∂(μ.prod ν) := by
  rw [Measure.conv, lintegral_map hf measurable_add]

/-- The measure version of `nl:weight`, including on the integer atoms. -/
theorem weighted_conv_le (μ ν : Measure ℝ) [SFinite ν] {w u v : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hu : Measurable u) (hv : Measurable v)
    (h : ∀ x y, w (x+y) ≤ u x * v y) :
    (μ ∗ ν).withDensity w ≤ μ.withDensity u ∗ ν.withDensity v := by
  apply Measure.le_iff.mpr
  intro s hs
  have hi : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) :=
    (measurable_indicator_const_iff 1).mpr hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_withDensity_eq_lintegral_mul _ hw hi,
    conv_integral (hw.mul hi),
    conv_integral hi, prod_withDensity hu hv,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  exact lintegral_mono fun z => mul_le_mul_left (h z.1 z.2) _

/-- Pointwise density estimate in `nl:weight`. The statement is a.e. with
respect to the full reference measure and hence controls every atom. -/
theorem weighted_star_le {m : Measure ℝ} [SigmaFinite m] (hm : (m ∗ m) ≪ m)
    {g h w u v : ℝ → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h)
    (hw : Measurable w) (hu : Measurable u) (hv : Measurable v)
    (hwuv : ∀ x y, w (x+y) ≤ u x * v y) :
    w * star m g h ≤ᵐ[m] star m (u * g) (v * h) := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hw.mul (measurable_star m g h))
  intro s hs _
  rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, mul_comm w, mul_comm u, mul_comm v,
    withDensity_mul _ (measurable_star _ _ _) hw, star_spec hm, star_spec hm,
    withDensity_mul _ hg hu, withDensity_mul _ hh hv]
  exact weighted_conv_le _ _ hw hu hv hwuv s

/-- Weighted total mass of a positive frequency measure. -/
def mass (ρ : ℝ) (μ : Measure ℝ) : ℝ≥0∞ := ∫⁻ k, analytic ρ k ∂μ

theorem mass_conv_le {ρ : ℝ} (hρ : 0 ≤ ρ) (μ ν : Measure ℝ) [SFinite ν] :
    mass ρ (μ ∗ ν) ≤ mass ρ μ * mass ρ ν := by
  unfold mass
  rw [conv_integral (measurable_analytic ρ),
    ← lintegral_prod_mul (measurable_analytic ρ).aemeasurable (measurable_analytic ρ).aemeasurable]
  exact lintegral_mono fun z => analytic_add hρ _ _

/-- Section 3.1. The Wiener norm of a nonnegative majorant. The value can
be infinite, so no integrability assumption can be silently lost. -/
def bracket (m : Measure ℝ) (ρ : ℝ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  mass ρ (m.withDensity g)

theorem bracket_eq {m : Measure ℝ} {ρ : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    bracket m ρ g = ∫⁻ k, g k * analytic ρ k ∂m :=
  lintegral_withDensity_eq_lintegral_mul m hg (measurable_analytic ρ)

theorem bracket_star {m : Measure ℝ} [SigmaFinite m] (hm : (m ∗ m) ≪ m)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (g h : ℝ → ℝ≥0∞) :
    bracket m ρ (star m g h) ≤ bracket m ρ g * bracket m ρ h := by
  unfold bracket
  rw [star_spec hm]
  exact mass_conv_le hρ _ _

/-- Convolution powers. The zeroth term is a unit point mass at frequency 0. -/
def starPow (m : Measure ℝ) (g : ℝ → ℝ≥0∞) : ℕ → ℝ → ℝ≥0∞
  | 0 => (Measure.dirac (0 : ℝ)).rnDeriv m
  | n+1 => star m (starPow m g n) g

theorem measurable_starPow (m : Measure ℝ) (g : ℝ → ℝ≥0∞) (n : ℕ) :
    Measurable (starPow m g n) := by
  cases n with
  | zero => exact Measure.measurable_rnDeriv _ _
  | succ n => exact measurable_star _ _ _

theorem bracket_starPow {m : Measure ℝ} [SigmaFinite m] (hm : (m ∗ m) ≪ m)
    (hm0 : m {0} ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (g : ℝ → ℝ≥0∞) (n : ℕ) :
    bracket m ρ (starPow m g n) ≤ bracket m ρ g ^ n := by
  induction n with
  | zero =>
    have hac : Measure.dirac (0 : ℝ) ≪ m := by
      intro s hs
      have h : (0 : ℝ) ∉ s := fun h => hm0 (measure_mono_null (Set.singleton_subset_iff.mpr h) hs)
      simp [h]
    rw [bracket, starPow, Measure.withDensity_rnDeriv_eq _ _ hac, mass, lintegral_dirac]
    simp [analytic]
  | succ n ih =>
    rw [starPow, pow_succ]
    exact (bracket_star hm hρ _ _).trans (mul_le_mul_left ih _)

/-- The nonlinear majorant 𝔈(g) of `nl:EE`. -/
def envelope (m : Measure ℝ) (g : ℝ → ℝ≥0∞) (k : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, 16 ^ n * starPow m g n k

theorem measurable_envelope (m : Measure ℝ) (g : ℝ → ℝ≥0∞) :
    Measurable (envelope m g) := by
  unfold envelope
  exact Measurable.tsum (f := fun n k => 16 ^ n * starPow m g n k) fun n =>
    measurable_const.fun_mul (measurable_starPow m g n)

/-- The majorant `nl:EE` with the constants in `nl:N0` and `nl:N1`. -/
theorem bracket_envelope {m : Measure ℝ} [SigmaFinite m] (hm : (m ∗ m) ≪ m)
    (hm0 : m {0} ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {g : ℝ → ℝ≥0∞} (hg : bracket m ρ g ≤ 1 / 32) :
    bracket m ρ (envelope m g) ≤ 2 := by
  have hsmall : (16 : ℝ≥0∞) * bracket m ρ g ≤ 2⁻¹ := by
    refine (mul_le_mul_right hg 16).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  rw [bracket_eq (measurable_envelope _ _), ← ENNReal.tsum_geometric_two]
  unfold envelope
  simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
  rw [lintegral_tsum (f := fun n k => 16 ^ n * (starPow m g n k * analytic ρ k))
    (fun n => (measurable_const.fun_mul
    ((measurable_starPow m g n).fun_mul (measurable_analytic ρ))).aemeasurable)]
  refine tsum_le_tsum fun n => ?_
  rw [lintegral_const_mul _ ((measurable_starPow m g n).fun_mul (measurable_analytic ρ)),
    ← bracket_eq (measurable_starPow _ _ _)]
  refine (mul_le_mul_right (bracket_starPow hm hm0 hρ g n) _).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le hsmall n

/-- In `nl:N1`, apply this to σ₀(Z₀) or σ₁(Z₀) for the two coefficient kernels. -/
theorem bracket_background {m : Measure ℝ} [SigmaFinite m] (hm : (m ∗ m) ≪ m)
    (hm0 : m {0} ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {g : ℝ → ℝ≥0∞} (hg : bracket m ρ g ≤ 1 / 32)
    (σ : ℝ → ℝ≥0∞) :
    bracket m ρ (star m σ (envelope m g)) ≤ 2 * bracket m ρ σ := by
  rw [mul_comm]
  exact (bracket_star hm hρ _ _).trans (mul_le_mul_right (bracket_envelope hm hm0 hρ hg) _)
/-- A polynomial loss of any fixed integer degree in the coefficient of the
nth term can be absorbed into the factor 16^(n-2) of `nl:sum`. -/
theorem coefficient_bound (a : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ q : ℕ, ((q : ℝ≥0∞)+2)^a * 8^(q+2) ≤ C * 16^q := by
  let f : ℕ → ℝ := fun n => (n : ℝ)^a * (1/2 : ℝ)^n
  have hsum : Summable f :=
    summable_pow_mul_geometric_of_norm_lt_one a (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hpos (n) : 0 ≤ f n := by unfold f; positivity
  refine ⟨ENNReal.ofReal (256 * ∑' n, f n), ENNReal.ofReal_lt_top, fun q => ?_⟩
  have hx : ((q : ℝ)+2)^a * 8^(q+2) ≤ (256 * ∑' n, f n) * 16^q := by
    calc
      _ = 256 * f (q+2) * 16^q := by
        unfold f
        push_cast
        rw [pow_add, pow_add, mul_assoc, mul_assoc, mul_right_comm ((1/2 : ℝ)^q), ← mul_pow]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsum.le_tsum (q+2) (fun n _ => hpos n)) (by norm_num))
        (by positivity)
  have h := ENNReal.ofReal_le_ofReal hx
  have hC : 0 ≤ 256 * ∑' n, f n := mul_nonneg (by norm_num) (tsum_nonneg hpos)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num)] at h
  simpa using h

/-- The pointwise majorization in `nl:sum`. -/
theorem series_le_envelope (a : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (m : Measure ℝ) (g : ℝ → ℝ≥0∞) (k : ℝ),
      (∑' q : ℕ, ((q : ℝ≥0∞)+2)^a * 8^(q+2) * starPow m g q k) ≤ C * envelope m g k := by
  obtain ⟨C, hC, h⟩ := coefficient_bound a
  refine ⟨C, hC, fun m g k => ?_⟩
  rw [envelope, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q => ?_
  rw [← mul_assoc C]
  exact mul_le_mul_left (h q) _

/-- Place a derivative of the output on either of the two input factors.
This estimate does not require a product of two differentiated factors. -/
theorem split_conv_le (μ ν : Measure ℝ) [SFinite ν] {w u v : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hu : Measurable u) (hv : Measurable v)
    (h : ∀ x y, w (x+y) ≤ u x + v y) :
    (μ ∗ ν).withDensity w ≤ μ.withDensity u ∗ ν + μ ∗ ν.withDensity v := by
  apply Measure.le_iff.mpr
  intro s hs
  have hi : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) :=
    (measurable_indicator_const_iff 1).mpr hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_withDensity_eq_lintegral_mul _ hw hi, conv_integral (hw.mul hi),
    lintegral_add_measure, conv_integral hi, conv_integral hi,
    prod_withDensity_left hu, prod_withDensity_right hv,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun z => ?_
  simp only [Pi.mul_apply, ← add_mul]
  exact mul_le_mul_left (h z.1 z.2) _

/-- Pointwise allocation of the horizontal derivative in `nl:leibf`. -/
theorem split_star_le {m : Measure ℝ} [SigmaFinite m] (hm : (m ∗ m) ≪ m)
    {g h w u v : ℝ → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h)
    (hw : Measurable w) (hu : Measurable u) (hv : Measurable v)
    (hwuv : ∀ x y, w (x+y) ≤ u x + v y) :
    w * star m g h ≤ᵐ[m] star m (u * g) h + star m g (v * h) := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hw.mul (measurable_star m g h))
  intro s hs _
  rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, mul_comm w, mul_comm u, mul_comm v,
    withDensity_mul _ (measurable_star _ _ _) hw, withDensity_add_left (measurable_star _ _ _),
    star_spec hm, star_spec hm, star_spec hm, withDensity_mul _ hg hu, withDensity_mul _ hh hv]
  exact split_conv_le _ _ hw hu hv hwuv s

/-- Symbol of the absolute horizontal derivative at scale λ. -/
def horizontal (L k : ℝ) : ℝ≥0∞ := ENNReal.ofReal (L * |k|)

theorem measurable_horizontal (L : ℝ) : Measurable (horizontal L) :=
  (show Continuous (fun k : ℝ => L * |k|) by fun_prop).measurable.ennreal_ofReal

theorem horizontal_add {L : ℝ} (hL : 0 ≤ L) (x y : ℝ) :
    horizontal L (x + y) ≤ horizontal L x + horizontal L y := by
  unfold horizontal
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_add_le x y) hL)

theorem horizontal_star {m : Measure ℝ} [SigmaFinite m] (hm : (m ∗ m) ≪ m)
    {g h : ℝ → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h)
    {L : ℝ} (hL : 0 ≤ L) :
    horizontal L * star m g h ≤ᵐ[m]
      star m (horizontal L * g) h + star m g (horizontal L * h) :=
  split_star_le hm hg hh (measurable_horizontal _) (measurable_horizontal _)
    (measurable_horizontal _) (horizontal_add hL)

/-- Joint analytic and horizontal weight in the norms of §3.1. -/
def joint (a : ℕ) (ρ L k : ℝ) : ℝ≥0∞ :=
  analytic ρ k * (1 + horizontal L k)^a

theorem measurable_joint (a : ℕ) (ρ L : ℝ) : Measurable (joint a ρ L) := by
  unfold joint
  have hm := measurable_analytic ρ
  have hn := measurable_horizontal L
  fun_prop

theorem joint_add (a : ℕ) {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (x y : ℝ) :
    joint a ρ L (x + y) ≤ joint a ρ L x * joint a ρ L y := by
  have h : 1 + horizontal L (x+y) ≤ (1 + horizontal L x) * (1 + horizontal L y) := by
    rw [add_mul, one_mul, mul_add, mul_one]
    refine (add_le_add_right (horizontal_add hL x y) _).trans ?_
    rw [add_comm (horizontal L x) (horizontal L y), ← add_assoc, ← add_assoc]
    exact le_add_right le_rfl
  unfold joint
  rw [mul_mul_mul_comm (analytic ρ x), ← mul_pow]
  exact (mul_le_mul_left (analytic_add hρ x y) _).trans (mul_le_mul_right (pow_le_pow_left₀ zero_le h a) _)

theorem joint_star_le {m : Measure ℝ} [SigmaFinite m] (hm : (m ∗ m) ≪ m)
    {g h : ℝ → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h)
    (a : ℕ) {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    joint a ρ L * star m g h ≤ᵐ[m] star m (joint a ρ L * g) (joint a ρ L * h) :=
  weighted_star_le hm hg hh (measurable_joint _ _ _) (measurable_joint _ _ _)
    (measurable_joint _ _ _) (joint_add a hρ hL)

end GsqgSingular.Horizontal.Wiener
