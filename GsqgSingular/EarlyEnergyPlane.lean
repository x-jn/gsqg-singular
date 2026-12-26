/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.PVCommutator
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-!
# Square integrals on the scaled plane

The perturbation and its derivatives have a common compact support on each
fixed time interval. Multipliers such as the horizontal exponential weight
need not be bounded on the plane. We only move them through an integral
after verifying integrability of the product.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Convolution
namespace GsqgSingular.EarlyEnergy

theorem planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

attribute [local instance] planeHaar

structure Test (f : Field) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f

def area (f : Field) : ℝ := ∫ x, (f x)^2
def norm₂ (f : Field) : ℝ := √(area f)
def pair (f g : Field) : ℝ := ∫ x, f x * g x

variable {f g a b k : Field} {A : ℝ}

theorem area_nonneg (f : Field) : 0 ≤ area f :=
  integral_nonneg fun _ => sq_nonneg _

theorem norm₂_nonneg (f : Field) : 0 ≤ norm₂ f := Real.sqrt_nonneg _

theorem norm₂_sq (f : Field) : norm₂ f ^ 2 = area f :=
  Real.sq_sqrt (area_nonneg f)

theorem norm₂_self (f : Field) : norm₂ f * norm₂ f = area f :=
  Real.mul_self_sqrt (area_nonneg f)

theorem pair_self (f : Field) : pair f f = area f := by simp only [area, pair, sq]

theorem Test.integrable (hf : Test f) : Integrable f :=
  hf.cont.integrable_of_hasCompactSupport hf.compact

theorem Test.mul (hf : Test f) (hg : Continuous g) : Test (f*g) :=
  ⟨hf.cont.mul hg, hf.compact.mul_right⟩

theorem Test.left (hf : Test f) (hg : Continuous g) : Test (g*f) :=
  ⟨hg.mul hf.cont, hf.compact.mul_left⟩

theorem Test.sq (hf : Test f) : Test (fun x => (f x)^2) := by
  simp only [pow_two]
  exact hf.mul hf.cont

theorem Test.abs (hf : Test f) : Test (fun x => |f x|) :=
  ⟨hf.cont.abs, hf.compact.abs⟩

theorem Test.add (hf : Test f) (hg : Test g) : Test (f+g) :=
  ⟨hf.cont.add hg.cont, hf.compact.add hg.compact⟩

theorem Test.sub (hf : Test f) (hg : Test g) : Test (f-g) :=
  ⟨hf.cont.sub hg.cont, hf.compact.sub hg.compact⟩

theorem Test.smul (hf : Test f) (c : ℝ) : Test (c • f) :=
  ⟨continuous_const.mul hf.cont, hf.compact.comp_left (g := fun y => c * y) (mul_zero c)⟩

theorem Test.int_mul (hf : Test f) (hg : Continuous g) :
    Integrable (fun x => f x * g x) := (hf.mul hg).integrable

theorem Test.int_sq (hf : Test f) : Integrable (fun x => (f x)^2) := hf.sq.integrable

theorem pair_add (hf : Test f) (ha : Continuous a) (hb : Continuous b) :
    pair f (a+b) = pair f a + pair f b := by
  simp only [pair, Pi.add_apply, mul_add]
  exact integral_add (hf.int_mul ha) (hf.int_mul hb)

theorem pair_sub (hf : Test f) (ha : Continuous a) (hb : Continuous b) :
    pair f (a-b) = pair f a - pair f b := by
  simp only [pair, Pi.sub_apply, mul_sub]
  exact integral_sub (hf.int_mul ha) (hf.int_mul hb)

theorem pair_smul (f g : Field) (c : ℝ) : pair f (c • g) = c * pair f g := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

theorem pair_symm (f g : Field) : pair f g = pair g f := by
  simp only [pair, mul_comm]

theorem area_smul (f : Field) (c : ℝ) : area (c • f) = c^2 * area f := by
  simp only [area, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]

theorem norm₂_smul (f : Field) (c : ℝ) : norm₂ (c • f) = |c| * norm₂ f := by
  rw [norm₂, area_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, norm₂]

theorem area_translate (g : Field) (z : Point) :
    area (fun x => g (x-z)) = area g :=
  integral_sub_right_eq_self (fun y => (g y)^2) z


theorem translated_cauchy (hf : Test f) (hg : Test g) (z : Point) :
    (∫ x, |f x| * |g (x-z)|) ≤ norm₂ f * norm₂ g := by
  have hm {v : Field} (hv : Test v) :
      MemLp (fun x => |v x|) (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    refine (memLp_two_iff_integrable_sq_norm hv.cont.abs.aestronglyMeasurable).mpr ?_
    simpa only [Real.norm_eq_abs, abs_abs, sq_abs] using hv.int_sq
  have hz : MemLp (fun x => |g (x-z)|) (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    refine (memLp_two_iff_integrable_sq_norm
      (hg.cont.comp (continuous_id.sub (continuous_const (y := z)))).abs.aestronglyMeasurable).mpr ?_
    simp only [Function.comp_apply, id_eq, Pi.sub_apply, Real.norm_eq_abs, abs_abs, sq_abs]
    exact hg.int_sq.comp_sub_right z
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _)
    (hm hf) hz
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  rw [integral_sub_right_eq_self (fun x => g x ^ 2)] at h
  exact h

theorem pair_abs_le (hf : Test f) (hg : Test g) :
    |pair f g| ≤ norm₂ f * norm₂ g := by
  rw [pair, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [Real.norm_eq_abs, abs_mul, sub_zero] using translated_cauchy hf hg 0

theorem norm₂_mono (hf : Test f) (hg : Test g)
    (h : ∀ x, |f x| ≤ |g x|) : norm₂ f ≤ norm₂ g :=
  Real.sqrt_le_sqrt (integral_mono hf.int_sq hg.int_sq fun x => sq_le_sq.mpr (h x))

theorem norm₂_le_mul (hf : Test f) (hg : Test g) (hA : 0 ≤ A)
    (h : ∀ x, |f x| ≤ A * |g x|) : norm₂ f ≤ A * norm₂ g := by
  have ht := norm₂_mono hf (hg.smul A) (by
    intro x
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hA] using h x)
  rwa [norm₂_smul, abs_of_nonneg hA] at ht

theorem norm₂_of_dual (hf : Test f) (hA : 0 ≤ A)
    (h : ∀ g : Field, Test g → |pair g f| ≤ norm₂ g * A) :
    norm₂ f ≤ A := by
  rcases (norm₂_nonneg f).eq_or_lt with hz|hp
  · rwa [← hz]
  have hh := h f hf
  rw [pair_self, abs_of_nonneg (area_nonneg _), ← norm₂_self] at hh
  exact le_of_mul_le_mul_left hh hp

theorem norm₂_add_le (hf : Test f) (hg : Test g) :
    norm₂ (f+g) ≤ norm₂ f + norm₂ g := by
  refine norm₂_of_dual (hf.add hg) (add_nonneg (norm₂_nonneg _) (norm₂_nonneg _)) ?_
  intro v hv
  rw [pair_add hv hf.cont hg.cont, mul_add]
  exact (abs_add_le _ _).trans (add_le_add (pair_abs_le hv hf) (pair_abs_le hv hg))

theorem norm₂_sub_le (hf : Test f) (hg : Test g) :
    norm₂ (f-g) ≤ norm₂ f + norm₂ g := by
  refine norm₂_of_dual (hf.sub hg) (add_nonneg (norm₂_nonneg _) (norm₂_nonneg _)) ?_
  intro v hv
  rw [pair_sub hv hf.cont hg.cont, mul_add]
  exact (abs_sub _ _).trans (add_le_add (pair_abs_le hv hf) (pair_abs_le hv hg))

/-- The multiplier need only be bounded on the support of the input. -/
theorem norm₂_product (hf : Test f) (ha : Continuous a) (hA : 0 ≤ A)
    (h : ∀ x, f x ≠ 0 → |a x| ≤ A) : norm₂ (a * f) ≤ A * norm₂ f := by
  refine norm₂_le_mul (hf.left ha) hf hA ?_
  intro x
  by_cases hz : f x = 0
  · simp [hz]
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul_of_nonneg_right (h x hz) (abs_nonneg _)

/-- A bounded smooth factor can accompany a translated test function. -/
theorem translated_test (hf : Test f) (hg : Test g) (z : Point)
    {F : Field} (hA : 0 ≤ A)
    (h : ∀ x, |F x| ≤ A * (|f x| * |g (x-z)|)) :
    |∫ x, F x| ≤ A * (norm₂ f * norm₂ g) := by
  have hi := hf.abs.int_mul (hg.cont.comp (continuous_id.sub (continuous_const (y := z)))).abs
  have hu : Integrable (fun x => A * (|f x| * |g (x-z)|)) := hi.const_mul A
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hu (Eventually.of_forall fun x => ?_)).trans ?_
  · simpa only [Real.norm_eq_abs] using h x
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (translated_cauchy hf hg z) hA

/-- One component of the regularized kernel acts by ordinary convolution.
No principal value appears in this definition. -/
def act (k f : Field) : Field := fun x => ∫ z, k z * f (x-z)

theorem Test.act (hk : Test k) (hf : Test f) : Test (act k f) :=
  ⟨hf.compact.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hk.integrable.locallyIntegrable hf.cont,
    hk.compact.convolution (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hf.compact⟩

theorem action_int (hk : Test k) (hf : Continuous f) (x : Point) :
    Integrable (fun z => k z * f (x-z)) :=
  hk.int_mul (hf.comp (continuous_const.sub continuous_id))

/-- Fubini with compact support in both independent variables. -/
theorem action_pair_swap (hk : Test k) (hf : Test f) (hg : Continuous g) :
    pair f (act k g) = ∫ z, k z * ∫ x, f x * g (x-z) := by
  let H := fun p : Point × Point => f p.1 * (k p.2 * g (p.1-p.2))
  have hc : Continuous H := (hf.cont.comp continuous_fst).mul
    ((hk.cont.comp continuous_snd).mul (hg.comp (continuous_fst.sub continuous_snd)))
  have hs : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hf.compact.isCompact.prod hk.compact.isCompact)
    intro p hp
    change f p.1 * (k p.2 * g (p.1 - p.2)) ≠ 0 at hp
    exact ⟨subset_tsupport f (left_ne_zero_of_mul hp),
      subset_tsupport k (left_ne_zero_of_mul (right_ne_zero_of_mul hp))⟩
  have hi : Integrable H ((volume : Measure Point).prod volume) :=
    hc.integrable_of_hasCompactSupport hs
  calc
    _ = ∫ x, ∫ z, H (x,z) := by simp only [pair, act, H, integral_const_mul]
    _ = ∫ z, ∫ x, H (x,z) := integral_integral_swap (f := fun x z => H (x,z)) hi
    _ = _ := by simp only [H, mul_left_comm _ (k _), integral_const_mul]

theorem action_pair_integrable (hk : Test k) (hf : Test f) (hg : Test g) :
    Integrable (fun z => k z * ∫ x, f x * g (x-z)) := by
  have he : (fun z => ∫ x, f x * g (x-z)) =
      act f (fun x => g (-x)) := by
    funext z
    simp only [act, neg_sub]
  have ht : Test (fun x => g (-x)) :=
    ⟨hg.cont.comp continuous_neg, hg.compact.comp_homeomorph (Homeomorph.neg Point)⟩
  have hc : Continuous (fun z => ∫ x, f x * g (x-z)) := by
    rw [he]
    exact (hf.act ht).cont
  exact hk.int_mul hc

end GsqgSingular.EarlyEnergy
