/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyKernel
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# Horizontal exponential weights

The smooth ramp is the integral of the standard transition function.
The sum of the ramps in opposite directions equals the ramp of the
absolute value for b ≥ 0. Keeping the sum avoids differentiating the
absolute value at the origin.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace GsqgSingular.EarlyEnergy
open PV (norm_le_radius)
open PV.Convolution (modulus)
open GlobalEnergy (axis step)

def ramp (x : ℝ) := ∫ t in (0:ℝ)..x, smoothTransition t

theorem ramp_deriv (x : ℝ) : HasDerivAt ramp (smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (smoothTransition.continuous.intervalIntegrable 0 x)
    (smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
    smoothTransition.continuousAt

theorem ramp_reg : ContDiff ℝ 1 ramp := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (ramp_deriv x).differentiableAt, ?_⟩
  rw [show deriv ramp = smoothTransition from funext fun x => (ramp_deriv x).deriv]
  exact smoothTransition.continuous

theorem ramp_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  have he : EqOn smoothTransition (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_ge hx]
    exact fun _ h => smoothTransition.zero_of_nonpos h.2
  rw [ramp, intervalIntegral.integral_congr he]
  simp

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := by
  rcases le_total 0 x with h|h
  · exact intervalIntegral.integral_nonneg_of_forall h smoothTransition.nonneg
  · exact (ramp_zero h).symm.le

theorem ramp_large (x : ℝ) : x - 1 ≤ ramp x := by
  rcases le_total x 1 with h|h
  · exact (sub_nonpos.mpr h).trans (ramp_nonneg _)
  have he : EqOn smoothTransition (fun _ => 1) (uIcc 1 x) := by
    rw [uIcc_of_le h]
    exact fun _ h => smoothTransition.one_of_one_le h.1
  rw [ramp, ← intervalIntegral.integral_add_adjacent_intervals
    (smoothTransition.continuous.intervalIntegrable 0 1)
    (smoothTransition.continuous.intervalIntegrable 1 x), intervalIntegral.integral_congr he]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  exact le_add_of_nonneg_left (ramp_nonneg 1)

def phase (b d x : ℝ) := ramp ((x-b)/d) + ramp ((-x-b)/d)
def slope (b d x : ℝ) :=
  (smoothTransition ((x-b)/d) - smoothTransition ((-x-b)/d))/d

def exponential (b d K : ℝ) : Field := fun z => exp (phase b d (z.1/K))

variable {b d K x y : ℝ}

theorem phase_deriv (b d x : ℝ) : HasDerivAt (phase b d) (slope b d x) x := by
  have h₁ := (ramp_deriv _).comp x (((hasDerivAt_id' x).sub_const b).div_const d)
  have h₂ := (ramp_deriv _).comp x (((hasDerivAt_id' x).neg.sub_const b).div_const d)
  refine (h₁.add h₂).congr_deriv ?_
  simp only [slope, Pi.neg_apply]
  ring

theorem slope_cont (b d : ℝ) : Continuous (slope b d) :=
  ((smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const d)).sub
    (smoothTransition.continuous.comp
      ((continuous_id.neg.sub continuous_const).div_const d))).div_const d

theorem phase_reg (b d : ℝ) : ContDiff ℝ 1 (phase b d) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (phase_deriv b d x).differentiableAt, ?_⟩
  rw [show deriv (phase b d) = slope b d from funext fun x => (phase_deriv b d x).deriv]
  exact slope_cont b d

theorem exponential_reg (b d K : ℝ) : ContDiff ℝ 1 (exponential b d K) :=
  ((phase_reg b d).comp (contDiff_fst.div_const K)).exp

theorem phase_nonneg (b d x : ℝ) : 0 ≤ phase b d x := add_nonneg (ramp_nonneg _) (ramp_nonneg _)

theorem phase_zero (hd : 0 < d) (hx : |x| ≤ b) : phase b d x = 0 := by
  have h := abs_le.mp hx
  rw [phase, ramp_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) hd.le),
    ramp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), add_zero]

theorem phase_large (b d x : ℝ) : (|x|-b)/d - 1 ≤ phase b d x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact (ramp_large _).trans (le_add_of_nonneg_right (ramp_nonneg _))
  · rw [abs_of_nonpos hx]
    exact (ramp_large _).trans (le_add_of_nonneg_left (ramp_nonneg _))

theorem slope_bound (hd : 0 < d) (b x : ℝ) : |slope b d x| ≤ 1/d := by
  rw [slope, abs_div, abs_of_pos hd]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) hd.le
  · linarith only [smoothTransition.nonneg ((x-b)/d), smoothTransition.le_one ((-x-b)/d)]
  · linarith only [smoothTransition.le_one ((x-b)/d), smoothTransition.nonneg ((-x-b)/d)]

theorem slope_sign (hd : 0 < d) (b x : ℝ) : 0 ≤ slope b d x * x := by
  unfold slope
  rcases le_total 0 x with hx|hx
  · exact mul_nonneg (div_nonneg (sub_nonneg.mpr
      (smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hd.le))) hd.le) hx
  · exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) hd.le))) hd.le) hx

theorem phase_lip (hd : 0 < d) (b x y : ℝ) :
    |phase b d y - phase b d x| ≤ 1/d * |y-x| := by
  have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (phase_deriv b d x).differentiableAt)
    (fun x _ => by rw [(phase_deriv b d x).deriv, Real.norm_eq_abs]; exact slope_bound hd b x)
    (mem_univ x) (mem_univ y)
  simpa only [Real.norm_eq_abs] using hh


theorem exponential_weight (hd : 1 ≤ d) (hK : 1 ≤ K) (b : ℝ) :
    Weight (exponential b d K) d 2 := by
  have hd' := zero_lt_one.trans_le hd
  have hK' := zero_lt_one.trans_le hK
  refine ⟨(exponential_reg _ _ _).continuous, fun z => Real.one_le_exp_iff.mpr
    (phase_nonneg _ _ _), hd, zero_le_two, ?_⟩
  intro a z hz
  let X := phase b d (a.1 / K)
  let Y := phase b d ((a-z).1 / K)
  have hh : |X-Y| ≤ modulus d z := by
    refine (phase_lip hd' b _ _).trans ?_
    rw [Prod.fst_sub, ← sub_div, sub_sub_cancel, abs_div, abs_of_pos hK']
    have hfst : |z.1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
    have hle : |z.1| / K ≤ ‖z‖ :=
      (div_le_self (abs_nonneg _) hK).trans hfst
    rw [one_div, inv_mul_eq_div]
    exact le_min (div_le_div_of_nonneg_right (hle.trans (norm_le_radius z)) hd'.le)
      (div_le_one_of_le₀ (hle.trans hz) hd'.le)
  have he := Real.abs_exp_sub_one_le (hh.trans (min_le_right _ _))
  change |exp X - exp Y| ≤ 2 * modulus d z * exp Y
  rw [show exp X - exp Y = (exp (X-Y)-1) * exp Y by
    rw [sub_mul, ← exp_add, sub_add_cancel, one_mul], abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_left hh zero_le_two)) (exp_pos _).le

theorem exponential_step (b d K : ℝ) (z v : Point) :
    fderiv ℝ (exponential b d K) z v =
      exponential b d K z * (slope b d (z.1/K) * (v.1/K)) := by
  have he := ((phase_deriv b d _).comp z.1
    ((hasDerivAt_id' z.1).div_const K)).exp
  have hh := he.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  change fderiv ℝ _ z v = _
  rw [show exponential b d K = (fun x => exp ((phase b d ∘ fun y => y/K) x)) ∘ Prod.fst
    by rfl, hh.fderiv]
  change (exponential b d K z * (slope b d (z.1/K) * (1/K))) * v.1 =
    exponential b d K z * (slope b d (z.1/K) * (v.1/K))
  ring

theorem exponential_step_bound (hd : 1 ≤ d) (hK : 1 ≤ K) (b : ℝ) (i : Bool) (z : Point) :
    |step 1 i (exponential b d K) z| ≤ exponential b d K z := by
  have h := exponential_weight hd hK b
  have ha : |(axis i).1| ≤ 1 := by cases i <;> simp [axis]
  rw [step, one_smul, exponential_step, abs_mul, abs_of_pos (h.pos _), abs_mul, abs_div,
    abs_of_pos (zero_lt_one.trans_le hK)]
  apply mul_le_of_le_one_right (h.pos _).le
  exact (mul_le_of_le_one_left (by positivity)
    ((slope_bound (zero_lt_one.trans_le hd) _ _).trans
      (div_le_one_of_le₀ hd (zero_le_one.trans hd)))).trans
    (div_le_one_of_le₀ (ha.trans hK) (zero_le_one.trans hK))

def phaseTime (b d K K' : ℝ) : Field := fun z =>
  slope b d (z.1/K) * (-(z.1 * K') / K^2)

theorem phaseTime_cont (b d K K' : ℝ) : Continuous (phaseTime b d K K') :=
  ((slope_cont b d).comp (continuous_fst.div_const K)).mul
    ((continuous_fst.mul continuous_const).neg.div_const _)

theorem exponential_time {κ : ℝ → ℝ} {t K' : ℝ} (hκ : HasDerivAt κ K' t) (hK : 0 < κ t)
    (b d : ℝ) (z : Point) :
    HasDerivAt (fun s => exponential b d (κ s) z)
      (exponential b d (κ t) z * phaseTime b d (κ t) K' z) t := by
  have he := ((phase_deriv b d _).comp t
    ((hasDerivAt_const t z.1).div hκ hK.ne')).exp
  simpa only [exponential, phaseTime, Function.comp_def, Pi.div_apply, zero_mul, zero_sub] using he

theorem exponential_material {K' χ B : ℝ} (hd : 0 < d) (hK : 1 ≤ K)
    (hr : K' ≤ 2*χ*K) (z v : Point) (hv : |v.1-2*χ*z.1| ≤ B) :
    -(B/d) ≤ phaseTime b d K K' z + slope b d (z.1/K) * (v.1/K) := by
  have hK' := zero_lt_one.trans_le hK
  have hl := mul_nonneg (slope_sign hd b (z.1/K))
    (div_nonneg (sub_nonneg.mpr hr) hK'.le)
  have hu : |slope b d (z.1/K) * ((v.1-2*χ*z.1)/K)| ≤ B/d := by
    rw [abs_mul, abs_div, abs_of_pos hK']
    exact (mul_le_mul (slope_bound hd b _) ((div_le_self (abs_nonneg _) hK).trans hv)
      (by positivity) (by positivity)).trans_eq (by ring)
  refine ((abs_le.mp hu).1.trans (le_add_of_nonneg_right hl)).trans_eq ?_
  unfold phaseTime
  field_simp
  ring

theorem exponential_one (hd : 0 < d) (hK : 1 ≤ K) (z : Point) (hz : |z.1| ≤ b) :
    exponential b d K z = 1 := by
  have hx : |z.1/K| ≤ b := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hK)]
    exact (div_le_self (abs_nonneg _) hK).trans hz
  rw [exponential, phase_zero hd hx, exp_zero]

theorem exponential_tail {R S M : ℝ} (hd : 0 < d) (hK : 1 ≤ K) (hS : K ≤ S)
    (hM : M ≤ (R/S-b)/d - 1) (z : Point) (hz : R ≤ |z.1|) :
    exp M ≤ exponential b d K z := by
  apply exp_le_exp.mpr
  refine hM.trans (le_trans ?_ (phase_large _ _ _))
  have hK' := zero_lt_one.trans_le hK
  rw [abs_div, abs_of_pos hK']
  gcongr

end GsqgSingular.EarlyEnergy
