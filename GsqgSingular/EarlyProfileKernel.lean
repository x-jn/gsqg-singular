/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileParametric
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# Regularization by a compact smooth kernel

Every spatial derivative falls on the kernel. A bounded continuous
input may have infinite integral on the plane. The parameter topology
requires joint continuity only, with a uniform bound on the input.
-/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal Convolution

namespace GsqgSingular.EarlyProfile

local instance : Measure.IsAddHaarMeasure (volume : Measure Point) := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]

def smear (k : Point → E) (f : Field) (x : Point) : E := ∫ y, f (x-y) • k y

def mass (k : Point → E) : ℝ≥0 := ⟨∫ y, ‖k y‖, integral_nonneg fun _ => norm_nonneg _⟩

variable {f g : Field} {u : P → Field} {k : Point → E} {M : ℝ}

theorem smear_integrable (hk : Continuous k) (hkc : HasCompactSupport k) (hf : Continuous f)
    (x : Point) : Integrable (fun y => f (x - y) • k y) := by
  refine ((hf.comp (continuous_const.sub continuous_id)).smul hk).integrable_of_hasCompactSupport ?_
  exact hkc.smul_left

theorem smear_eq (k : Point → E) (f : Field) :
    smear k f = f ⋆[lsmul ℝ ℝ, volume] k :=
  funext fun _ => convolution_lsmul_swap.symm

theorem smear_bound (hk : Continuous k) (hkc : HasCompactSupport k)
    (hf : ∀ x, ‖f x‖ ≤ M) (x : Point) : ‖smear k f x‖ ≤ (mass k : ℝ) * M := by
  have hi := (hk.integrable_of_hasCompactSupport hkc (μ := volume)).norm.mul_const M
  calc
    _ ≤ ∫ y, ‖k y‖ * M := by
      refine norm_integral_le_of_norm_le hi ?_
      filter_upwards with y
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
    _ = _ := integral_mul_const M _

theorem smear_dist (hk : Continuous k) (hkc : HasCompactSupport k)
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ y, dist (f y) (g y) ≤ M)
    (x : Point) : dist (smear k f x) (smear k g x) ≤ (mass k : ℝ) * M := by
  have he : smear k f x - smear k g x = smear k (f - g) x := by
    unfold smear
    rw [← integral_sub (smear_integrable hk hkc hf x) (smear_integrable hk hkc hg x)]
    simp only [Pi.sub_apply, sub_smul]
  rw [dist_eq_norm, he]
  exact smear_bound hk hkc (fun y => by rw [Pi.sub_apply, ← dist_eq_norm]; exact hfg y) x

theorem smear_odd (hk : ∀ x, k (-x) = -k x) (hf : ∀ x, f (-x) = f x) (x : Point) :
    smear k f (-x) = -smear k f x := by
  unfold smear
  rw [← integral_neg_eq_self, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change f (-x - -y) • k (-y) = -(f (x-y) • k y)
  rw [show -x - -y = -(x-y) by abel, hf, hk, smul_neg]

theorem smear_continuous (hk : Continuous k) (hkc : HasCompactSupport k)
    (hu : Continuous u.uncurry) (hM : ∀ p x, ‖u p x‖ ≤ M) :
    Continuous (fun z : P × Point => smear k (u z.1) z.2) := by
  let A (z : P × Point) (y : Point) := u z.1 (z.2-y) • k y
  have hi := (hk.integrable_of_hasCompactSupport hkc (μ := volume)).norm.const_mul M
  refine continuous_of_dominated (F := A) ?_ ?_ hi ?_
  · intro z
    exact (smear_integrable hk hkc (f := u z.1)
      (hu.comp (continuous_const.prodMk continuous_id)) z.2).aestronglyMeasurable
  · intro z
    filter_upwards with y
    unfold A
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM _ _) (norm_nonneg _)
  · filter_upwards with y
    exact (hu.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).smul continuous_const

theorem smear_deriv (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hf : Continuous f) (x : Point) :
    HasFDerivAt (smear k f) (smear (fderiv ℝ k) f x) x := by
  rw [smear_eq, smear_eq]
  exact hkc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf.locallyIntegrable
    (hk.of_le (by simp)) x

theorem smear_jets (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hu : Continuous u.uncurry) (hM : ∀ p x, ‖u p x‖ ≤ M) (n : ℕ) :
    CJets n (fun p => smear k (u p)) := by
  induction n generalizing E with
  | zero => exact CJets.of_continuous (smear_continuous hk.continuous hkc hu hM)
  | succ n ih =>
    have hd (p : P) (x : Point) := smear_deriv hk hkc (f := u p)
      (hu.comp (continuous_const.prodMk continuous_id)) x
    refine CJets.up (smear_continuous hk.continuous hkc hu hM)
      (fun p x => (hd p x).differentiableAt) ?_
    have he : (fun p => fderiv ℝ (smear k (u p))) =
        (fun p => smear (fderiv ℝ k) (u p)) := funext fun p => funext fun x => (hd p x).fderiv
    rw [he]
    exact ih (hk.fderiv_right (by simp)) (hkc.fderiv ℝ)

theorem smear_lipschitz (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hf : Continuous f) (hM : ∀ x, ‖f x‖ ≤ 1) :
    LipschitzWith (mass (fderiv ℝ k)) (smear k f) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun x => (smear_deriv hk hkc hf x).differentiableAt) ?_
  intro x
  rw [(smear_deriv hk hkc hf x).fderiv]
  change ‖smear (fderiv ℝ k) f x‖ ≤ (mass (fderiv ℝ k) : ℝ)
  exact (smear_bound (hk.continuous_fderiv (by simp)) (hkc.fderiv ℝ) hM x).trans (mul_one _).le

end GsqgSingular.EarlyProfile

