/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/StripMollify.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Spec
public import GsqgSingular.BareTangentBump
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Initial strip mollification and parameter dependence

The initial spatial slice is cut off horizontally, mollified at scale ε in
strip coordinates and then evaluated at z/w. We estimate derivatives in two
ways. Up to the available order the derivatives fall on the truncated slice.
At arbitrary order they fall only on the mollifier.
-/

noncomputable section
open MeasureTheory Function Metric Real Set ContinuousLinearMap
open scoped Convolution ContDiff
namespace GsqgSingular.StripMollify

variable {w R ε : ℝ} {W : Field}

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- The convolution estimate with derivatives on the right factor. -/
theorem derivative_conv (f : Field) (hf : Continuous f) (k : ℕ) (x : Point)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Point → E} (hc : HasCompactSupport g) (hg : ContDiff ℝ k g) :
    ‖iteratedFDeriv ℝ k (f ⋆[lsmul ℝ ℝ, volume] g) x‖ ≤
      ∫ y, ‖f y‖ * ‖iteratedFDeriv ℝ k g (x - y)‖ := by
  induction k generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, convolution_def, lsmul_apply]
    simpa only [norm_smul] using norm_integral_le_integral_norm
      (μ := volume) (fun y => f y • g (x - y))
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    have h1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_pos k)
    have hd : fderiv ℝ (f ⋆[lsmul ℝ ℝ, volume] g) =
        f ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ g) := by
      funext z
      rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf.locallyIntegrable h1 z).fderiv]
      rfl
    rw [hd]
    have h' : ContDiff ℝ k (fderiv ℝ g) := hg.fderiv_right (by simp)
    simpa only [norm_iteratedFDeriv_fderiv] using ih (hc.fderiv ℝ) h'

/-- A fixed even probability density. The radius 1/2 in the maximum norm
puts its support strictly inside the Euclidean unit disk. -/
def base : ContDiffBump (0 : Point) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

def omega : Field := base.normed volume

def kernel (ε : ℝ) : Field := (ε ^ 2)⁻¹ • (fun x => omega (ε⁻¹ • x))

theorem omega_smooth : ContDiff ℝ ∞ omega := base.contDiff_normed

theorem omega_compact : HasCompactSupport omega := base.hasCompactSupport_normed

theorem kernel_nonneg (ε : ℝ) (x : Point) : 0 ≤ kernel ε x :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (base.nonneg_normed _)

theorem kernel_even (ε : ℝ) (x : Point) : kernel ε (-x) = kernel ε x := by
  simp only [kernel, Pi.smul_apply, smul_neg, omega, base.normed_neg]

theorem kernel_smooth (ε : ℝ) : ContDiff ℝ ∞ (kernel ε) :=
  (omega_smooth.comp (contDiff_id.const_smul ε⁻¹)).const_smul ((ε ^ 2)⁻¹)

theorem kernel_support_half (hε : 0 < ε) : support (kernel ε) ⊆ ball 0 (ε / 2) := by
  intro x hx
  have hm : ε⁻¹ • x ∈ support (base.normed volume) := by
    intro he
    exact hx (by simp only [kernel, Pi.smul_apply, omega, he, smul_zero])
  rw [base.support_normed_eq, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hε)] at hm
  rw [mem_ball_zero_iff]
  apply ((inv_mul_lt_iff₀ hε).mp hm).trans_eq
  change ε * ((1:ℝ)/2) = ε / 2
  ring

theorem kernel_support (hε : 0 < ε) : support (kernel ε) ⊆ ball 0 ε :=
  (kernel_support_half hε).trans (ball_subset_ball (half_le_self hε.le))

theorem omega_disc {x : Point} (hx : x ∈ support omega) :
    x.1^2 + x.2^2 < 1 := by
  unfold omega at hx
  rw [base.support_normed_eq, mem_ball_zero_iff, Prod.norm_def, max_lt_iff,
    Real.norm_eq_abs, Real.norm_eq_abs] at hx
  change |x.1| < 1/2 ∧ |x.2| < 1/2 at hx
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hx.1.le 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hx.2.le 2
  rw [sq_abs] at h1 h2
  linarith

theorem kernel_compact (hε : 0 < ε) : HasCompactSupport (kernel ε) := by
  exact exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall 0 ε, isCompact_closedBall _ _, fun _ hx =>
      notMem_support.mp (mt (fun hm => ball_subset_closedBall (kernel_support hε hm)) hx)⟩

private theorem scale_integral (hε : 0 < ε) (g : Field) :
    (∫ x, (ε ^ 2)⁻¹ * g (ε⁻¹ • x)) = ∫ x, g x := by
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g hε.le,
    smul_eq_mul, ← mul_assoc]
  have hd : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
  rw [hd, inv_mul_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul]

theorem kernel_mass (hε : 0 < ε) : (∫ x, kernel ε x) = 1 := by
  exact (scale_integral hε omega).trans base.integral_normed

/-- The constant at order k for fixed scale, with its exact width dependence. -/
def fixedBound (k : ℕ) (ε : ℝ) : ℝ :=
  (ε⁻¹) ^ k * ∫ y, ‖iteratedFDeriv ℝ k omega y‖

theorem kernel_norm_integral (hε : 0 < ε) (k : ℕ) :
    (∫ x, ‖iteratedFDeriv ℝ k (kernel ε) x‖) = fixedBound k ε := by
  have hc : ContDiff ℝ k omega := omega_smooth.of_le (by simp)
  have hd : ContDiff ℝ k (fun x : Point => omega (ε⁻¹ • x)) :=
    hc.comp (contDiff_id.const_smul _)
  simp only [kernel, iteratedFDeriv_const_smul_apply hd.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hc, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (ε ^ 2)⁻¹),
    abs_of_pos (by positivity : 0 < (ε⁻¹) ^ k)]
  exact (scale_integral hε (fun y => (ε⁻¹)^k * ‖iteratedFDeriv ℝ k omega y‖)).trans
    (integral_const_mul _ _)

/-- The hypotheses on the initial slice from the early interval. The
vertical margins are stronger than (S1) alone. -/
structure Slice (W : Field) : Prop where
  regular : ContDiff ℝ 1 W
  even : ∀ x, W (-x) = W x
  range : ∀ x, W x ∈ Icc (0 : ℝ) 1
  plateau : ∀ x, |x.2| ≤ 17/20 → W x = 1
  vanish : ∀ x, 23/20 ≤ |x.2| → W x = 0

/-- The Gevrey cutoff used in the transported unmodulated profile. -/
abbrev profile := BareTangent.cutoff

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  contDiffOn_univ.mp BareTangent.cutoff_gevrey.1

theorem profile_compact : HasCompactSupport profile := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall (0:ℝ) 1, isCompact_closedBall _ _,fun z hz => ?_⟩
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hz
  exact BareTangent.cutoff_zero (by linarith)

def window (R : ℝ) (x : Point) : ℝ := profile (R⁻¹ * x.1)

def truncate (R : ℝ) (W : Field) (x : Point) : ℝ := window R x * W x

def average (R ε : ℝ) (W : Field) : Field :=
  kernel ε ⋆[lsmul ℝ ℝ, volume] truncate R W

/-- The function in equation st:q0 before periodization. -/
def initial (R ε w : ℝ) (W : Field) (z : Point) : ℝ :=
  average R ε W (w⁻¹ • z)

theorem window_one (hR : 1 ≤ R) {x : Point} (hx : |x.1| ≤ 3/5 * R) : window R x = 1 := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  unfold window
  apply BareTangent.cutoff_one
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp, mul_comm]
  exact hx

theorem window_zero (hR : 1 ≤ R) {x : Point} (hx : 9/10 * R ≤ |x.1|) : window R x = 0 := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  unfold window
  apply BareTangent.cutoff_zero
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp),
    le_inv_mul_iff₀ hp, mul_comm]
  exact hx

theorem window_smooth (R : ℝ) : ContDiff ℝ ∞ (window R) :=
  profile_smooth.comp (contDiff_const.mul contDiff_fst)

theorem truncate_smooth {n : ℕ} (h : ContDiff ℝ n W) (R : ℝ) :
    ContDiff ℝ n (truncate R W) :=
  ((window_smooth R).of_le (by simp)).mul h

theorem truncate_continuous (h : Continuous W) (R : ℝ) : Continuous (truncate R W) :=
  (window_smooth R).continuous.mul h

theorem truncate_range (h : Slice W) (R : ℝ) (x : Point) :
    truncate R W x ∈ Icc (0 : ℝ) 1 := by
  have hw : window R x ∈ Icc (0 : ℝ) 1 := BareTangent.cutoff_range _
  exact ⟨mul_nonneg hw.1 (h.range x).1,
    (mul_le_of_le_one_left (h.range x).1 hw.2).trans (h.range x).2⟩

theorem truncate_even (h : Slice W) (R : ℝ) (x : Point) :
    truncate R W (-x) = truncate R W x := by
  simp only [truncate, window, Prod.fst_neg, mul_neg, profile, BareTangent.cutoff_even _, h.even]

theorem truncate_compact (h : Slice W) (hR : 1 ≤ R) : HasCompactSupport (truncate R W) := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall 0 (R + 2), isCompact_closedBall _ _, fun x hx => ?_⟩
  by_cases h₁ : 9/10 * R ≤ |x.1|
  · rw [truncate, window_zero hR h₁, zero_mul]
  by_cases h₂ : 23/20 ≤ |x.2|
  · rw [truncate, h.vanish x h₂, mul_zero]
  exfalso
  apply hx
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (by linarith) (by linarith)

theorem average_smooth (h : Continuous W) (R : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (average R ε W) :=
  (kernel_compact hε).contDiff_convolution_left _ (kernel_smooth ε)
    (truncate_continuous h R).locallyIntegrable

theorem initial_smooth (h : Continuous W) (R w : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (initial R ε w W) :=
  (average_smooth h R hε).comp (contDiff_id.const_smul w⁻¹)

theorem initial_even (h : Slice W) (R ε w : ℝ) (z : Point) :
    initial R ε w W (-z) = initial R ε w W z := by
  simp only [initial, average, convolution_def, smul_neg]
  conv_lhs => rw [← integral_neg_eq_self]
  simp only [kernel_even, ← neg_sub', truncate_even h]

private theorem average_near (h : Slice W) (hε : 0 < ε) {x : Point} {d c : ℝ}
    (hd : 0 ≤ d) (hne : ∀ y ∈ ball x ε, |truncate R W y - c| ≤ d) :
    |average R ε W x - c| ≤ d := by
  simp only [← Real.dist_eq] at hne ⊢
  exact dist_convolution_le hd (kernel_support hε) (kernel_nonneg ε) (kernel_mass hε)
    (truncate_continuous h.regular.continuous R).aestronglyMeasurable hne

theorem initial_range (h : Slice W) (R w : ℝ) (hε : 0 < ε) (z : Point) :
    initial R ε w W z ∈ Icc (0 : ℝ) 1 := by
  have hdist : |average R ε W (w⁻¹ • z) - 1/2| ≤ 1/2 := by
    apply average_near h hε (by norm_num)
    intro y _
    obtain ⟨ha, hb⟩ := truncate_range h R y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨ha, hb⟩ := abs_le.mp hdist
  unfold initial
  exact ⟨by linarith, by linarith⟩

private theorem perturb {x y : Point} (hy : y ∈ ball x ε) :
    (|y.1| < |x.1| + ε ∧ |x.1| < |y.1| + ε) ∧
    (|y.2| < |x.2| + ε ∧ |x.2| < |y.2| + ε) := by
  rw [mem_ball_iff_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hy
  have h1 := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub y.1 x.1).trans_lt hy.1)
  have h2 := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub y.2 x.2).trans_lt hy.2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem scale_fst (hw : 0 < w) (z : Point) :
    |(w⁻¹ • z).1| = |z.1| / w := by
  change |w⁻¹ * z.1| = _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hw), div_eq_inv_mul]

private theorem scale_snd (hw : 0 < w) (z : Point) :
    |(w⁻¹ • z).2| = |z.2| / w := by
  change |w⁻¹ * z.2| = _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hw), div_eq_inv_mul]

theorem initial_plateau (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) {z : Point}
    (hz : |z.1| ≤ 1/2 * R * w) (hz' : |z.2| ≤ 3/4 * w) : initial R ε w W z = 1 := by
  have hx : |(w⁻¹ • z).1| ≤ 1/2 * R := by rw [scale_fst hw, div_le_iff₀ hw]; exact hz
  have hx' : |(w⁻¹ • z).2| ≤ 3/4 := by rw [scale_snd hw, div_le_iff₀ hw]; exact hz'
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply average_near h hε le_rfl
  intro y hy
  obtain ⟨⟨h1,_⟩, ⟨h2,_⟩⟩ := perturb hy
  rw [truncate, window_one hR (x := y) (by linarith), h.plateau y (by linarith),
    one_mul, sub_self, abs_zero]

theorem initial_vanish (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) {z : Point}
    (hz : R * w ≤ |z.1| ∨ 5/4 * w ≤ |z.2|) : initial R ε w W z = 0 := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply average_near h hε le_rfl
  intro y hy
  obtain ⟨⟨_,h1⟩, ⟨_,h2⟩⟩ := perturb hy
  rcases hz with hz | hz
  · have hx : R ≤ |(w⁻¹ • z).1| := by rw [scale_fst hw, le_div_iff₀ hw]; exact hz
    rw [truncate, window_zero hR (x := y) (by linarith), zero_mul, sub_self, abs_zero]
  · have hx : 5/4 ≤ |(w⁻¹ • z).2| := by rw [scale_snd hw, le_div_iff₀ hw]; exact hz
    rw [truncate, h.vanish y (by linarith), mul_zero, sub_self, abs_zero]

theorem initial_compact (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) : HasCompactSupport (initial R ε w W) := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall 0 (max (R*w) (5/4*w)), isCompact_closedBall _ _, fun z hz =>
      initial_vanish h hR hw hε hs ?_⟩
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz
  by_contra! hc
  exact hz (max_le (hc.1.le.trans (le_max_left _ _)) (hc.2.le.trans (le_max_right _ _)))

theorem initial_error (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) {z : Point} (hz : |z.1| ≤ 1/2 * R * w)
    {K : ℝ} (hK : ∀ x, ‖fderiv ℝ W x‖ ≤ K) :
    |initial R ε w W z - W (w⁻¹ • z)| ≤ K * ε := by
  have hx : |(w⁻¹ • z).1| ≤ 1/2 * R := by rw [scale_fst hw, div_le_iff₀ hw]; exact hz
  have hK' := (norm_nonneg _).trans (hK 0)
  apply average_near h hε (mul_nonneg hK' hε.le)
  intro y hy
  have h1 := (perturb hy).1.1
  rw [truncate, window_one hR (x := y) (by linarith), one_mul, ← Real.norm_eq_abs]
  have hb := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.regular.differentiable one_ne_zero x) (fun x _ => hK x)
    (mem_univ (w⁻¹ • z)) (mem_univ y)
  exact hb.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hy).le hK')

/-- Scaling a spatial slice. This equality explains the factor w^i in (S3). -/
theorem initial_derivative_norm (h : Continuous W) (R : ℝ) (hw : 0 < w)
    (hε : 0 < ε) (k : ℕ) (z : Point) :
    w^k * ‖iteratedFDeriv ℝ k (initial R ε w W) z‖ =
      ‖iteratedFDeriv ℝ k (average R ε W) (w⁻¹ • z)‖ := by
  have hc : ContDiff ℝ k (average R ε W) := (average_smooth h R hε).of_le (by simp)
  unfold initial
  rw [iteratedFDeriv_comp_const_smul _ hc, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (w⁻¹)^k), ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hw.ne', one_pow, one_mul]

theorem fixedBound_nonneg (k : ℕ) (hε : 0 < ε) : 0 ≤ fixedBound k ε :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)

/-- Derivatives fall on the kernel. The constant contains no norm of any
derivative of the input function, even for arbitrarily high orders. -/
theorem fixed_bound_of_truncated (hc : Continuous W) (R : ℝ) (hw : 0 < w)
    (hε : 0 < ε) {B : ℝ} (hb : ∀ x, ‖truncate R W x‖ ≤ B) (k : ℕ) (z : Point) :
    w^k * ‖iteratedFDeriv ℝ k (initial R ε w W) z‖ ≤ B * fixedBound k ε := by
  rw [initial_derivative_norm hc R hw hε]
  let x := w⁻¹ • z
  have he : average R ε W = truncate R W ⋆[lsmul ℝ ℝ, volume] kernel ε := by
    funext p
    rw [average, convolution_eq_swap, convolution_def]
    simp_rw [lsmul_apply, smul_eq_mul, mul_comm]
  rw [he]
  have hk : ContDiff ℝ k (kernel ε) := (kernel_smooth ε).of_le (by simp)
  apply (derivative_conv _ (truncate_continuous hc R) k x (kernel_compact hε) hk).trans
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_self]
  have hi := (hk.continuous_iteratedFDeriv').integrable_of_hasCompactSupport
    ((kernel_compact hε).iteratedFDeriv k) (μ := volume)
  refine (integral_mono_of_nonneg
    (ae_of_all _ (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (hi.norm.const_mul B) (ae_of_all _ (fun t => mul_le_mul_of_nonneg_right
      (hb (x-t)) (norm_nonneg _)))).trans ?_
  rw [integral_const_mul, kernel_norm_integral hε]

theorem initial_fixed_bound (h : Slice W) (R : ℝ) (hw : 0 < w) (hε : 0 < ε)
    (k : ℕ) (z : Point) :
    w^k * ‖iteratedFDeriv ℝ k (initial R ε w W) z‖ ≤ fixedBound k ε := by
  have hb (x : Point) : ‖truncate R W x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (truncate_range h R x).1]
    exact (truncate_range h R x).2
  simpa only [one_mul] using fixed_bound_of_truncated h.regular.continuous R hw hε hb k z

theorem fixedBound_exp (k : ℕ) (M : ℝ) :
    fixedBound k (exp (-200*M)) =
      (∫ y, ‖iteratedFDeriv ℝ k omega y‖) * exp (200 * k * M) := by
  rw [fixedBound, ← Real.exp_neg, ← Real.exp_natCast_mul, mul_comm]
  congr 2
  ring

/-- A derivative bound for the unscaled horizontal cut-off, chosen once per order. -/
public theorem profile_bounds (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i profile y‖ ≤ C :=
  profile_compact.exists_bound_iteratedFDeriv profile_smooth k

def windowBound (k : ℕ) := (profile_bounds k).choose

theorem windowBound_nonneg (k : ℕ) : 0 ≤ windowBound k :=
  (profile_bounds k).choose_spec.1

theorem window_derivative (hR : 1 ≤ R) (k : ℕ) (z : Point) :
    ‖iteratedFDeriv ℝ k (window R) z‖ ≤ windowBound k := by
  let P : Point →L[ℝ] ℝ := R⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hP : ‖P‖ ≤ 1 := by
    unfold P
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hR))]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (zero_le_one.trans hR))
      (ContinuousLinearMap.norm_fst_le ..)).trans (inv_le_one_of_one_le₀ hR)
  change ‖iteratedFDeriv ℝ k (profile ∘ P) z‖ ≤ _
  rw [P.iteratedFDeriv_comp_right (n := ∞) profile_smooth z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
    ((profile_bounds k).choose_spec.2 k le_rfl (P z))
  simpa using (show ‖P‖ ^ k ≤ 1 from pow_le_one₀ (norm_nonneg P) hP)

/-- Only the supplied bounds for the first k derivatives enter this constant. -/
def uniformBound (C : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * windowBound i * C (k-i)

theorem truncate_derivative {k : ℕ} (hs : ContDiff ℝ k W) (hR : 1 ≤ R)
    {C : ℕ → ℝ} (hC : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i W x‖ ≤ C i) (z : Point) :
    ‖iteratedFDeriv ℝ k (truncate R W) z‖ ≤ uniformBound C k := by
  have hw : ContDiff ℝ k (window R) := (window_smooth R).of_le (by simp)
  apply (norm_iteratedFDeriv_mul_le hw hs z (n := k) le_rfl).trans
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (window_derivative hR i z) (by positivity))
    (hC (k-i) (Nat.sub_le _ _) z) (norm_nonneg _)
    (mul_nonneg (by positivity) (windowBound_nonneg _))

/-- Differentiate the truncated slice at orders paid for by the early
bounds. There is no dependence on the support radius or on the mollifier scale. -/
theorem initial_uniform_bound {m : ℕ} (h : Slice W) (hs : ContDiff ℝ m W) (hR : 1 ≤ R)
    (hw : 0 < w) (hε : 0 < ε) {C : ℕ → ℝ}
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i W x‖ ≤ C i)
    (k : ℕ) (hk : k ≤ m) (z : Point) :
    w^k * ‖iteratedFDeriv ℝ k (initial R ε w W) z‖ ≤ uniformBound C k := by
  have hc : ContDiff ℝ k W := hs.of_le (by exact_mod_cast hk)
  have hb := truncate_derivative hc hR (C := C) (fun i hi => hC i (hi.trans hk))
  have hvan := truncate_compact h hR
  rw [initial_derivative_norm hs.continuous R hw hε]
  apply (derivative_conv _ (kernel_smooth ε).continuous k (w⁻¹ • z) hvan
    (truncate_smooth hc R)).trans
  have hi := integrable_of_integral_eq_one (kernel_mass hε)
  refine (integral_mono_of_nonneg
    (ae_of_all _ (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (hi.norm.mul_const (uniformBound C k)) (ae_of_all _ (fun t =>
      mul_le_mul_of_nonneg_left (hb (w⁻¹ • z - t)) (norm_nonneg _)))).trans ?_
  simp only [integral_mul_const, Real.norm_of_nonneg (kernel_nonneg ε _), kernel_mass hε, one_mul]
  exact le_rfl

/-! ## Continuous dependence in (S5) at fixed scale -/

theorem initial_sub {V : Field} (hW : Continuous W) (hV : Continuous V)
    (R w : ℝ) (hε : 0 < ε) :
    initial R ε w W - initial R ε w V = initial R ε w (W - V) := by
  funext z
  have hi {F : Field} (hf : Continuous F) : Integrable
      (fun t => kernel ε t * truncate R F (w⁻¹ • z - t)) volume :=
    (kernel_compact hε).convolutionExists_left (lsmul ℝ ℝ) (kernel_smooth ε).continuous
      (truncate_continuous hf R).locallyIntegrable (w⁻¹ • z)
  simp only [Pi.sub_apply, initial, average, convolution_def, lsmul_apply, smul_eq_mul]
  rw [← integral_sub (hi hW) (hi hV)]
  simp only [truncate, Pi.sub_apply, mul_sub]

theorem derivative_difference {V : Field} (h : Slice W) (hv : Slice V)
    (hR : 1 ≤ R) (hw : 0 < w) (hε : 0 < ε)
    {d : ℝ} (hd : 0 ≤ d) (he : ∀ x ∈ closedBall (0 : Point) (R+2), dist (W x) (V x) ≤ d)
    (k : ℕ) (z : Point) :
    dist (iteratedFDeriv ℝ k (initial R ε w W) z)
      (iteratedFDeriv ℝ k (initial R ε w V) z) ≤ d * (fixedBound k ε / w ^ k) := by
  have hs {U : Field} (hu : Slice U) : ContDiffAt ℝ k (initial R ε w U) z :=
    ((initial_smooth hu.regular.continuous R w hε).of_le (by simp)).contDiffAt
  rw [dist_eq_norm_sub, ← iteratedFDeriv_sub_apply (hs h) (hs hv),
    initial_sub h.regular.continuous hv.regular.continuous R w hε,
    ← mul_div_assoc, le_div_iff₀ (pow_pos hw k), mul_comm _ (w^k)]
  refine fixed_bound_of_truncated (h.regular.continuous.sub hv.regular.continuous) R hw hε ?_ k z
  intro x
  by_cases hx : x ∈ closedBall (0 : Point) (R+2)
  · have hm : ‖window R x‖ ≤ 1 :=
      (Real.norm_of_nonneg (show 0 ≤ window R x from (BareTangent.cutoff_range _).1)).trans_le
        (BareTangent.cutoff_range _).2
    rw [truncate, Pi.sub_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans (by simpa [dist_eq_norm_sub] using he x hx)
  · have ha : 9/10 * R ≤ |x.1| ∨ 23/20 ≤ |x.2| := by
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
      by_contra! hc
      exact hx (max_le (by linarith) (by linarith))
    rcases ha with ha | ha
    · simpa only [truncate, window_zero hR ha, zero_mul, norm_zero] using hd
    · simpa only [truncate, Pi.sub_apply, h.vanish x ha, hv.vanish x ha,
        sub_self, mul_zero, norm_zero] using hd

/-- Local uniform convergence suffices because only one compact set is
sampled at fixed scale. Every derivative converges uniformly on the plane. -/
theorem initial_continuous_dependence {ι : Type*} {l : Filter ι} {V : ι → Field}
    (h : Slice W) (hv : ∀ n, Slice (V n)) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hc : TendstoLocallyUniformly V W l) (k : ℕ) :
    TendstoUniformly (fun n => iteratedFDeriv ℝ k (initial R ε w (V n)))
      (iteratedFDeriv ℝ k (initial R ε w W)) l := by
  have hh := tendstoLocallyUniformly_iff_forall_isCompact.mp hc _ (isCompact_closedBall 0 (R+2))
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro δ hδ
  let A := fixedBound k ε / w ^ k
  have hA : 0 ≤ A := div_nonneg (fixedBound_nonneg _ hε) (pow_nonneg hw.le _)
  have ha : 0 < δ / (A + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh _ ha] with n hn z
  exact (derivative_difference h (hv n) hR hw hε ha.le (fun x hx => (hn x hx).le) k z).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one A) ha).trans_eq (div_mul_cancel₀ δ (by positivity)))

end GsqgSingular.StripMollify
