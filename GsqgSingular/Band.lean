/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Heat kernels of a frozen strip for 1 < α < 2

Here q = α - 1. We use the variable u = 1/(4t) in the heat integral.
The finite loss L is defined on the diagonal too. Only its off-diagonal
values are identified with a difference of the two singular kernels.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Band

/-- The coefficient after changing the heat parameter to its reciprocal. -/
def pref (q : ℝ) : ℝ :=
  2 ^ q / (2 * √π * Gamma ((1 - q) / 2))

def d (q : ℝ) : ℝ := pref q * Gamma (q / 2)

/-- Only positive radii are used with the singular kernel. -/
def base (q v : ℝ) : ℝ := if v = 0 then 0 else d q / v ^ q

def heat (q v u : ℝ) : ℝ := u ^ (q / 2 - 1) * exp (-(v ^ 2 * u))

def damp (k u : ℝ) : ℝ := exp (-(k ^ 2 / (4 * u)))

def lossDensity (q k v u : ℝ) : ℝ := heat q v u * (1 - damp k u)

def L (q k v : ℝ) : ℝ := pref q * ∫ u in Ioi 0, lossDensity q k v u

/-- The kernel at positive separation, assigned zero at coincidence. -/
def G (q k v : ℝ) : ℝ := if v = 0 then 0 else base q v - L q k v

variable {q k h v a r R : ℝ}

theorem pref_pos (hq : q ∈ Ioo (0 : ℝ) 1) : 0 < pref q := by
  have : 0 < 1 - q := sub_pos.mpr hq.2
  unfold pref
  positivity

theorem d_pos (hq : q ∈ Ioo (0 : ℝ) 1) : 0 < d q :=
  mul_pos (pref_pos hq) (Gamma_pos_of_pos (half_pos hq.1))

theorem base_eq (hv : 0 < v) : base q v = d q / v ^ q := ite_eq_right hv.ne'

theorem heat_pos {u : ℝ} (hu : 0 < u) : 0 < heat q v u := by
  unfold heat
  positivity

theorem heat_anti (q : ℝ) (ha : 0 ≤ a) (har : a ≤ r) {u : ℝ} (hu : 0 < u) :
    heat q r u ≤ heat q a u := by
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hu.le _)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha har _) hu.le))

theorem damp_pos (k u : ℝ) : 0 < damp k u := exp_pos _

@[simp] theorem damp_zero (u : ℝ) : damp 0 u = 1 := by simp [damp]

theorem damp_anti (hk : 0 ≤ k) (hkh : k ≤ h) {u : ℝ} (hu : 0 < u) :
    damp h u ≤ damp k u :=
  exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hk hkh _) (by positivity)))

theorem damp_le_one (k : ℝ) {u : ℝ} (hu : 0 < u) : damp k u ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem lossDensity_nonneg (q k v : ℝ) {u : ℝ} (hu : 0 < u) :
    0 ≤ lossDensity q k v u :=
  mul_nonneg (heat_pos hu).le (sub_nonneg.mpr (damp_le_one k hu))

theorem lossDensity_le (q k v : ℝ) {u : ℝ} (hu : 0 < u) :
    lossDensity q k v u ≤ u ^ (q / 2 - 1) := by
  refine (mul_le_of_le_one_right (heat_pos hu).le
    (sub_le_self 1 (damp_pos k u).le)).trans ?_
  exact mul_le_of_le_one_right (rpow_nonneg hu.le _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem lossDensity_decay (q k v : ℝ) {u : ℝ} (hu : 0 < u) :
    lossDensity q k v u ≤ u ^ (q / 2 - 2) * (k ^ 2 / 4) := by
  have hd : 1 - damp k u ≤ k ^ 2 / (4 * u) := by
    unfold damp
    linarith [add_one_le_exp (-(k ^ 2 / (4 * u)))]
  have he : heat q v u ≤ u ^ (q / 2 - 1) :=
    mul_le_of_le_one_right (rpow_nonneg hu.le _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  refine (mul_le_mul he hd (sub_nonneg.mpr (damp_le_one _ hu))
    (rpow_nonneg hu.le _)).trans_eq ?_
  rw [show q / 2 - 2 = q / 2 - 1 - 1 by ring, rpow_sub_one hu.ne' (q / 2 - 1)]
  ring

theorem lossDensity_integrable (hq : q ∈ Ioo (0 : ℝ) 1) (k v : ℝ) :
    IntegrableOn (lossDensity q k v) (Ioi 0) := by
  have hm : Measurable (lossDensity q k v) := by
    unfold lossDensity heat damp
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun u : ℝ => u ^ (q / 2 - 1)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff
        zero_lt_one]
      linarith [hq.1]
    refine hi.mono' hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc ?_)
    intro u hu
    rw [norm_of_nonneg (lossDensity_nonneg q k v hu.1)]
    exact lossDensity_le _ _ _ hu.1
  · have hi := (integrableOn_Ioi_rpow_of_lt
      (show q / 2 - 2 < -1 by linarith [hq.2]) zero_lt_one).mul_const (k ^ 2 / 4)
    refine hi.mono' hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    intro u hu
    have hu' := zero_lt_one.trans (mem_Ioi.mp hu)
    rw [norm_of_nonneg (lossDensity_nonneg q k v hu')]
    exact lossDensity_decay _ _ _ hu'

theorem heat_integrable (hq : q ∈ Ioo (0 : ℝ) 1) (hv : 0 < v) :
    IntegrableOn (heat q v) (Ioi 0) := by
  unfold heat
  simpa only [rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < q / 2 - 1 by linarith [hq.1]) zero_lt_one (sq_pos_of_pos hv)

theorem base_integral (hq : q ∈ Ioo (0 : ℝ) 1) (hv : 0 < v) :
    base q v = pref q * ∫ u in Ioi 0, heat q v u := by
  rw [base_eq hv]
  unfold heat d
  rw [integral_rpow_mul_exp_neg_mul_Ioi (half_pos hq.1) (sq_pos_of_pos hv),
    one_div, inv_rpow (sq_nonneg v), ← rpow_two, ← rpow_mul hv.le,
    show 2 * (q / 2) = q by ring]
  ring

theorem G_integral (hq : q ∈ Ioo (0 : ℝ) 1) (k : ℝ) (hv : 0 < v) :
    G q k v = pref q * ∫ u in Ioi 0, heat q v u * damp k u := by
  rw [G, ite_eq_right hv.ne', base_integral hq hv, L, ← mul_sub,
    ← integral_sub (heat_integrable hq hv) (lossDensity_integrable hq k v)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
    unfold lossDensity
    ring

theorem G_nonneg (hq : q ∈ Ioo (0 : ℝ) 1) (k : ℝ) (hv : 0 < v) : 0 ≤ G q k v := by
  rw [G_integral hq k hv]
  exact mul_nonneg (pref_pos hq).le (setIntegral_nonneg measurableSet_Ioi
    (fun u hu => (mul_pos (heat_pos hu) (damp_pos k u)).le))

theorem G_density_integrable (hq : q ∈ Ioo (0 : ℝ) 1) (k : ℝ) (hv : 0 < v) :
    IntegrableOn (fun u => heat q v u * damp k u) (Ioi 0) := by
  refine ((heat_integrable hq hv).sub (lossDensity_integrable hq k v)).congr_fun
    (fun u _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, lossDensity]
  ring

theorem G_anti (hq : q ∈ Ioo (0 : ℝ) 1) (k : ℝ) (ha : 0 < a) (har : a ≤ r) :
    G q k r ≤ G q k a := by
  rw [G_integral hq k (ha.trans_le har), G_integral hq k ha]
  apply mul_le_mul_of_nonneg_left _ (pref_pos hq).le
  exact setIntegral_mono_on (G_density_integrable hq k (ha.trans_le har))
    (G_density_integrable hq k ha) measurableSet_Ioi fun u hu =>
      mul_le_mul_of_nonneg_right (heat_anti _ ha.le har hu) (damp_pos k u).le

@[simp] theorem L_zero (q v : ℝ) : L q 0 v = 0 := by simp [L, lossDensity]

theorem L_nonneg (hq : q ∈ Ioo (0 : ℝ) 1) (k v : ℝ) : 0 ≤ L q k v :=
  mul_nonneg (pref_pos hq).le (setIntegral_nonneg measurableSet_Ioi
    fun _ hu => lossDensity_nonneg q k v hu)

theorem L_le_base (hq : q ∈ Ioo (0 : ℝ) 1) (k : ℝ) (hv : 0 < v) :
    L q k v ≤ base q v := by
  have hg := G_nonneg hq k hv
  rwa [G, ite_eq_right hv.ne', sub_nonneg] at hg

theorem G_le_base (hq : q ∈ Ioo (0 : ℝ) 1) (k : ℝ) (hv : 0 < v) :
    G q k v ≤ base q v := by
  rw [G, ite_eq_right hv.ne']
  exact sub_le_self _ (L_nonneg hq k v)

theorem L_anti (hq : q ∈ Ioo (0 : ℝ) 1) (k : ℝ) (ha : 0 ≤ a) (har : a ≤ r) :
    L q k r ≤ L q k a := by
  apply mul_le_mul_of_nonneg_left _ (pref_pos hq).le
  exact setIntegral_mono_on (lossDensity_integrable hq k r)
    (lossDensity_integrable hq k a) measurableSet_Ioi fun u hu =>
      mul_le_mul_of_nonneg_right (heat_anti _ ha har hu) (sub_nonneg.mpr (damp_le_one _ hu))

theorem L_continuous (hq : q ∈ Ioo (0 : ℝ) 1) (k : ℝ) : Continuous (L q k) := by
  unfold L
  refine continuous_const.mul (continuous_of_dominated
    (fun v => (lossDensity_integrable hq k v).aestronglyMeasurable) ?_
    (lossDensity_integrable hq k 0) ?_)
  · intro v
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    rw [norm_of_nonneg (lossDensity_nonneg q k v hu)]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (damp_le_one k hu))
    unfold heat
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero,
      exp_zero]
    exact mul_le_mul_of_nonneg_left
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (mem_Ioi.mp hu).le)))
      (rpow_nonneg (mem_Ioi.mp hu).le _)
  · exact Eventually.of_forall fun u => by unfold lossDensity heat; fun_prop

theorem L_diff (hq : q ∈ Ioo (0 : ℝ) 1) (k h v : ℝ) :
    L q h v - L q k v = pref q * ∫ u in Ioi 0, heat q v u * (damp k u - damp h u) := by
  rw [L, L, ← mul_sub,
    ← integral_sub (lossDensity_integrable hq h v) (lossDensity_integrable hq k v)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
    unfold lossDensity
    ring

theorem L_diff_integrable (hq : q ∈ Ioo (0 : ℝ) 1) (k h v : ℝ) :
    IntegrableOn (fun u => heat q v u * (damp k u - damp h u)) (Ioi 0) := by
  refine ((lossDensity_integrable hq h v).sub
    (lossDensity_integrable hq k v)).congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, lossDensity]
  ring

theorem L_diff_anti (hq : q ∈ Ioo (0 : ℝ) 1) (hk : 0 ≤ k) (hkh : k ≤ h)
    (ha : 0 ≤ a) (har : a ≤ r) :
    L q h r - L q k r ≤ L q h a - L q k a := by
  rw [L_diff hq, L_diff hq]
  apply mul_le_mul_of_nonneg_left _ (pref_pos hq).le
  exact setIntegral_mono_on (L_diff_integrable hq k h r)
    (L_diff_integrable hq k h a) measurableSet_Ioi fun u hu =>
      mul_le_mul_of_nonneg_right (heat_anti _ ha har hu) (sub_nonneg.mpr (damp_anti hk hkh hu))

private theorem heat_integral_pos {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hf : ∀ u : ℝ, 0 < u → 0 < f u) : 0 < ∫ u in Ioi 0, f u := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hf u hu).le) hi,
    inter_eq_right.mpr (show Ioi (0 : ℝ) ⊆ Function.support f from fun u hu => (hf u hu).ne'),
    volume_Ioi]
  exact ENNReal.zero_lt_top

theorem L_strict (hq : q ∈ Ioo (0 : ℝ) 1) (hk : 0 ≤ k) (hkh : k < h) (v : ℝ) :
    L q k v < L q h v := by
  rw [← sub_pos, L_diff hq]
  refine mul_pos (pref_pos hq) (heat_integral_pos (L_diff_integrable hq _ _ _) ?_)
  intro u hu
  apply mul_pos (heat_pos hu)
  exact sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right
    (pow_lt_pow_left₀ hkh hk (by decide : 2 ≠ 0)) (by positivity))))

theorem L_pos (hq : q ∈ Ioo (0 : ℝ) 1) (hk : 0 < k) (v : ℝ) : 0 < L q k v := by
  simpa only [L_zero] using L_strict hq le_rfl hk v

theorem L_strict_anti (hq : q ∈ Ioo (0 : ℝ) 1) (hk : 0 < k)
    (ha : 0 ≤ a) (har : a < r) : L q k r < L q k a := by
  rw [← sub_pos, L, L, ← mul_sub, ← integral_sub
    (lossDensity_integrable hq k a) (lossDensity_integrable hq k r)]
  refine mul_pos (pref_pos hq) (heat_integral_pos
    ((lossDensity_integrable hq k a).sub (lossDensity_integrable hq k r)) ?_)
  intro u hu
  apply sub_pos.mpr
  apply mul_lt_mul_of_pos_right _ (sub_pos.mpr
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))))
  apply mul_lt_mul_of_pos_left _ (rpow_pos_of_pos hu _)
  exact exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ har ha (by decide : 2 ≠ 0)) hu))

theorem L_scale (q : ℝ) (hh : 0 < h) (k v : ℝ) :
    L q (h * k) v = h ^ q * L q k (h * v) := by
  unfold L
  have hsub := integral_comp_mul_left_Ioi' (lossDensity q (h * k) v) 0 (sq_pos_of_pos hh)
  rw [mul_zero, smul_eq_mul] at hsub
  rw [← hsub, mul_left_comm (h ^ q) (pref q)]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : 0 < u := hu
  have hp : h ^ 2 * (h ^ 2) ^ (q / 2 - 1) = h ^ q := by
    rw [rpow_sub_one (sq_pos_of_pos hh).ne', mul_div_cancel₀ _ (sq_pos_of_pos hh).ne',
      ← rpow_two, ← rpow_mul hh.le, show 2 * (q / 2) = q by ring]
  unfold lossDensity heat damp
  rw [mul_rpow (sq_nonneg h) hu'.le,
    show v ^ 2 * (h ^ 2 * u) = (h * v) ^ 2 * u by ring,
    show (h * k) ^ 2 / (4 * (h ^ 2 * u)) = k ^ 2 / (4 * u) by field_simp]
  linear_combination (u ^ (q / 2 - 1) * exp (-((h * v) ^ 2 * u)) *
    (1 - exp (-(k ^ 2 / (4 * u))))) * hp

theorem L_at_zero (hq : q ∈ Ioo (0 : ℝ) 1) (hk : 0 ≤ k) :
    L q k 0 = k ^ q * L q 1 0 := by
  obtain rfl | hk := hk.eq_or_lt
  · rw [L_zero, zero_rpow hq.1.ne', zero_mul]
  simpa only [mul_one, mul_zero] using L_scale q hk 1 0

theorem L_diff_upper (hq : q ∈ Ioo (0 : ℝ) 1) (hk : 0 ≤ k) (hkh : k ≤ h)
    (hv : 0 ≤ v) : L q h v - L q k v ≤ (h ^ q - k ^ q) * L q 1 0 := by
  rw [sub_mul, ← L_at_zero hq (hk.trans hkh), ← L_at_zero hq hk]
  exact L_diff_anti hq hk hkh le_rfl hv

/-- A concrete positive constant for the frequency difference in the even kernel. -/
def slope (q R : ℝ) : ℝ := L q (√2) (3 * R) - L q 1 (3 * R)

theorem slope_pos (hq : q ∈ Ioo (0 : ℝ) 1) (R : ℝ) : 0 < slope q R :=
  sub_pos.mpr (L_strict hq zero_le_one Real.one_lt_sqrt_two _)

private theorem exp_lower {x t : ℝ} (hx : 0 ≤ x) :
    x * (exp (-t) - exp (-(2*t))) ≤ exp (-((1-x)*t)) - exp (-t) := by
  have he : exp (-(2*t)) = exp (-t) * exp (-t) := by rw [← exp_add]; ring_nf
  have hx' : exp (-((1-x)*t)) = exp (-t) * exp (x*t) := by rw [← exp_add]; ring_nf
  rw [he, hx']
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (mul_nonneg hx (exp_pos (-t)).le)
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (x*t)) (exp_pos (-t)).le
  linarith

private theorem damp_lower (hq : q ∈ Ioo (0 : ℝ) 1) (hk : 0 ≤ k) (h1 : k ≤ 1)
    {u : ℝ} (hu : 0 < u) :
    (1 - k ^ q) * (damp 1 u - damp (√2) u) ≤ damp k u - damp 1 u := by
  have hs : k ^ 2 ≤ k ^ q := by
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_ge' hk h1 hq.1.le (by linarith [hq.2])
  have hx : 0 ≤ 1 - k ^ q := sub_nonneg.mpr (rpow_le_one hk h1 hq.1.le)
  unfold damp
  rw [one_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    show 2 / (4 * u) = 2 * (1 / (4 * u)) by ring]
  refine (exp_lower (t := 1 / (4 * u)) hx).trans (sub_le_sub ?_ le_rfl)
  apply exp_le_exp.mpr
  rw [sub_sub_cancel]
  exact neg_le_neg (by simpa only [mul_one, mul_div_assoc'] using
    div_le_div_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 4 * u))

theorem L_diff_unit_lower (hq : q ∈ Ioo (0 : ℝ) 1) (hk : 0 ≤ k) (h1 : k ≤ 1)
    (R : ℝ) : (1 - k ^ q) * slope q R ≤ L q 1 (3 * R) - L q k (3 * R) := by
  rw [slope, L_diff hq, L_diff hq, mul_left_comm (1 - k ^ q) (pref q)]
  apply mul_le_mul_of_nonneg_left _ (pref_pos hq).le
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((L_diff_integrable hq 1 (√2) _).const_mul _)
    (L_diff_integrable hq k 1 _) measurableSet_Ioi fun u hu => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (damp_lower hq hk h1 hu) (heat_pos hu).le

/-- Uniform nondegeneracy including the singular endpoint in frequency. -/
theorem L_diff_lower (hq : q ∈ Ioo (0 : ℝ) 1) (hk : 0 ≤ k) (hkh : k ≤ h) (hR : h ≤ R)
    (hv : 0 ≤ v) (hv3 : v ≤ 3) :
    (h ^ q - k ^ q) * slope q R ≤ L q h v - L q k v := by
  obtain rfl | hkh := hkh.eq_or_lt
  · simp
  have hh := hk.trans_lt hkh
  have hx := div_nonneg hk hh.le
  have h1 := (div_le_one hh).mpr hkh.le
  have hvr : h * v ≤ 3 * R := (mul_le_mul_of_nonneg_left hv3 hh.le).trans
    (by linarith)
  have hs := (L_diff_unit_lower hq hx h1 R).trans
    (L_diff_anti hq hx h1 (mul_nonneg hh.le hv) hvr)
  have hs' := mul_le_mul_of_nonneg_left hs (rpow_pos_of_pos hh q).le
  rw [mul_sub (h ^ q) (L q _ _) _, ← L_scale q hh, ← L_scale q hh, mul_one,
    mul_div_cancel₀ _ hh.ne', ← mul_assoc, mul_sub, mul_one, div_rpow hk hh.le,
    mul_div_cancel₀ _ (rpow_pos_of_pos hh q).ne'] at hs'
  exact hs'

theorem L_mono (hq : q ∈ Ioo (0 : ℝ) 1) (hk : 0 ≤ k) (hkh : k ≤ h) (v : ℝ) :
    L q k v ≤ L q h v := by
  obtain rfl | hkh := hkh.eq_or_lt
  · exact le_rfl
  exact (L_strict hq hk hkh v).le

theorem base_anti (hq : q ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) (har : a ≤ r) :
    base q r ≤ base q a := by
  rw [base_eq ha, base_eq (ha.trans_le har)]
  exact div_le_div_of_nonneg_left (d_pos hq).le (rpow_pos_of_pos ha _)
    (rpow_le_rpow ha.le har hq.1.le)

theorem base_upper (hq : q ∈ Ioo (0 : ℝ) 1) (hr : 1 ≤ r) : base q r ≤ d q := by
  simpa only [base_eq zero_lt_one, one_rpow, div_one] using base_anti hq zero_lt_one hr

theorem base_lower (hq : q ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (hr3 : r ≤ 3) :
    d q / 3 ≤ base q r := by
  refine le_trans ?_ (base_anti hq hr hr3)
  rw [base_eq (by norm_num : (0:ℝ) < 3)]
  apply div_le_div_of_nonneg_left (d_pos hq).le (by positivity)
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 3 by norm_num) hq.2.le

/-- The absolute size of the gap. The second summand accounts for the
loss when estimating the frequency difference on a signed test function. -/
def gap (q R : ℝ) : ℝ := 3 * d q +
  2 * L q 1 0 * (7 * d q + 2 * L q R 0 + slope q R * R ^ q) / slope q R

theorem gap_large (hq : q ∈ Ioo (0 : ℝ) 1) (hR : 0 ≤ R) :
    3 * d q ≤ gap q R := by
  have hd := d_pos hq
  have hc := slope_pos hq R
  have hM := L_nonneg hq R 0
  have hC := L_nonneg hq 1 0
  exact le_add_of_nonneg_right (by positivity)

theorem gap_slope (hq : q ∈ Ioo (0 : ℝ) 1) (R : ℝ) :
    2 * L q 1 0 * (7 * d q + 2 * L q R 0 + slope q R * R ^ q) ≤ gap q R * slope q R := by
  have hc := slope_pos hq R
  unfold gap
  rw [add_mul, div_mul_cancel₀ _ hc.ne']
  exact le_add_of_nonneg_left (mul_nonneg (by have := d_pos hq; positivity) hc.le)

/-- Only scalar choices are imposed on the strip. -/
structure Scales (q R ε : ℝ) : Prop where
  exponent : q ∈ Ioo (0 : ℝ) 1
  large : 1 < R
  far : 5 * d q ≤ R ^ q * L q 1 1
  pos : 0 < ε
  thin : ε ≤ 1 / 10
  sep : R * (2 * ε) ≤ 1
  near : gap q R + d q + L q R 0 ≤ d q / (2 * ε) ^ q

variable {ε : ℝ}

theorem Scales.Rpos (s : Scales q R ε) : 0 < R := zero_lt_one.trans s.large

theorem Scales.gap_large (s : Scales q R ε) : 3 * d q ≤ gap q R :=
  Band.gap_large s.exponent s.Rpos.le

theorem Scales.gap_pos (s : Scales q R ε) : 0 < gap q R :=
  lt_of_lt_of_le (mul_pos (by norm_num) (d_pos s.exponent)) s.gap_large

/-- One fixed frequency cutoff works for *every* sufficiently thin strip. -/
theorem scales_exist (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ R ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → Scales q R ε := by
  have hd := d_pos hq
  have hl := L_pos hq zero_lt_one 1
  obtain ⟨R, hR, hL⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hq.1).eventually
      (eventually_ge_atTop (5 * d q / L q 1 1)))).exists
  have hR' := zero_lt_one.trans hR
  obtain ⟨X, hx, hxR, hg⟩ := ((eventually_ge_atTop (5:ℝ)).and
    ((eventually_ge_atTop R).and ((tendsto_rpow_atTop hq.1).eventually
      (eventually_ge_atTop ((gap q R + d q + L q R 0) / d q))))).exists
  have hx' : 0 < X := by linarith
  refine ⟨R, (1/X)/2, by positivity, ?_⟩
  intro ε he hε
  have he' : 2 * ε ≤ 1 / X := by linarith
  have hX : 2 * ε * X ≤ 1 := (le_div_iff₀ hx').mp he'
  refine ⟨hq, hR, (div_le_iff₀ hl).mp hL, he, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hg' := (div_le_iff₀ hd).mp hg
    refine hg'.trans ?_
    rw [div_eq_mul_inv, mul_comm (X ^ q), ← inv_rpow (by positivity : 0 ≤ 2 * ε)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hx'.le
      (by rw [← one_div, le_div_iff₀ (by positivity : 0 < 2 * ε)]; linarith) hq.1.le) hd.le

theorem Scales.close (s : Scales q R ε) (hk : k ∈ Icc 0 R) (ha : 0 < a)
    (haε : a ≤ 2 * ε) (hr : 1 ≤ r) : gap q R ≤ G q k a - G q k r := by
  have hq := s.exponent
  have h1 := base_anti hq ha haε
  rw [base_eq (ha.trans_le haε)] at h1
  have h2 := (L_anti hq k le_rfl ha.le).trans (L_mono hq hk.1 hk.2 0)
  have h3 := (G_le_base hq k (zero_lt_one.trans_le hr)).trans (base_upper hq hr)
  rw [G, ite_eq_right ha.ne']
  linarith [s.near]

theorem Scales.far_loss (s : Scales q R ε) (hR : R ≤ k) (ha : 0 ≤ a)
    (haε : a ≤ 2 * ε) (hr : 1 ≤ r) : 4 * d q ≤ L q k a - L q k r := by
  have hq := s.exponent
  have h1 := mul_le_mul_of_nonneg_left
    (L_anti hq 1 (mul_nonneg s.Rpos.le ha)
      ((mul_le_mul_of_nonneg_left haε s.Rpos.le).trans s.sep)) (rpow_pos_of_pos s.Rpos q).le
  rw [← L_scale q s.Rpos 1 a, mul_one] at h1
  have h2 := L_mono hq s.Rpos.le hR a
  have h3 := (L_le_base hq k (zero_lt_one.trans_le hr)).trans (base_upper hq hr)
  linarith [s.far]

end GsqgSingular.Band
