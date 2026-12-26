/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CausalEnvelope
public import GsqgSingular.Horizontal.Path
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The slowly decreasing analytic radius in (nl:slow)

Here the scale is the actual time-dependent multiplier of horizontal
differentiation. A running minimum supplies a continuous antitone polynomial
weight. The exponential radius pays for one derivative inside the time
integral, including arbitrarily small nonzero lattice frequencies.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.SlowGraph
open Causal Horizontal

/-- For (nl:slow) the distortion is l² and the radius unit is Q^(-2 C_M - 1) d. -/
structure Clock (T : ℝ) where
  time : 0 < T
  scale : Scalar T
  pos : ∀ t, 0 < scale t
  distortion : ℝ
  one_le : 1 ≤ distortion
  compare : ∀ s t, s ≤ t → scale t ≤ distortion * scale s
  unit : ℝ
  unit_pos : 0 < unit

namespace Clock
variable {T : ℝ} (C : Clock T)

def start : Time T := ⟨0, left_mem_Icc.mpr C.time.le⟩

theorem start_le (t : Time T) : C.start ≤ t := t.property.1

def clip : C(ℝ, Time T) := ⟨projIcc 0 T C.time.le, continuous_projIcc⟩

theorem clip_eq {r : ℝ} (hr : r ∈ Icc 0 T) : C.clip r = ⟨r,hr⟩ :=
  projIcc_of_mem C.time.le hr

@[simp] theorem clip_val (t : Time T) : C.clip t = t := C.clip_eq t.property

theorem clip_le {t : Time T} {r : ℝ} (hr : r ∈ Icc 0 t.val) : C.clip r ≤ t := by
  rw [C.clip_eq ⟨hr.1, hr.2.trans t.property.2⟩]
  exact hr.2

def floorScale : Scalar T := Causal.lower C.start 0 C.scale

theorem floor_le (t : Time T) : C.floorScale t ≤ C.scale t :=
  lower_le_self _ _ _ _

theorem floor_antitone : Antitone C.floorScale := by
  intro s t h
  simpa [floorScale] using lower_growth 0 C.scale (C.start_le s) h

theorem distortion_pos : 0 < C.distortion := zero_lt_one.trans_le C.one_le

theorem scale_le_mul_floor (t : Time T) : C.scale t ≤ C.distortion * C.floorScale t := by
  rw [mul_comm, ← div_le_iff₀ C.distortion_pos]
  refine le_lower fun s hs => ?_
  simpa [div_le_iff₀ C.distortion_pos, mul_comm] using C.compare s t hs.2

theorem floor_pos (t : Time T) : 0 < C.floorScale t :=
  pos_of_mul_pos_right ((C.pos t).trans_le (C.scale_le_mul_floor t)) C.distortion_pos.le

theorem lower_floor {b : ℝ} (hb : ∀ s, b ≤ C.scale s) (t : Time T) : b ≤ C.floorScale t := by
  refine le_lower fun s _ => ?_
  simpa using hb s

def base : Scalar T :=
  ⟨fun t => C.unit * C.floorScale t, continuous_const.mul C.floorScale.continuous⟩

theorem base_pos (t : Time T) : 0 < C.base t := mul_pos C.unit_pos (C.floor_pos t)

theorem base_antitone : Antitone C.base :=
  fun _ _ h => mul_le_mul_of_nonneg_left (C.floor_antitone h) C.unit_pos.le

def radius : Scalar T where
  toFun t := (2 - t.val/T) * C.base t
  continuous_toFun := (continuous_const.sub (continuous_subtypeVal.div_const T)).mul
    C.base.continuous


include C in
theorem coefficient_one_le (t : Time T) : 1 ≤ 2 - t.val / T := by
  have ht := (div_le_one C.time).mpr t.property.2
  linarith

theorem base_le_radius (t : Time T) : C.base t ≤ C.radius t :=
  le_mul_of_one_le_left (C.base_pos t).le (C.coefficient_one_le t)

theorem radius_pos (t : Time T) : 0 < C.radius t :=
  (C.base_pos t).trans_le (C.base_le_radius t)

theorem radius_le (t : Time T) : C.radius t ≤ 2 * C.unit * C.scale t := by
  rw [mul_assoc]
  exact mul_le_mul (sub_le_self 2 (div_nonneg t.property.1 C.time.le))
    (mul_le_mul_of_nonneg_left (C.floor_le t) C.unit_pos.le)
    (C.base_pos t).le (by norm_num)

/-- The radius gap controls the time integral even though the running
minimum need not have a classical derivative. -/
theorem gap {s t : Time T} (hst : s ≤ t) :
    (∫ r in s.val..t.val, C.base (C.clip r)) / T ≤ C.radius s - C.radius t := by
  have hi : (∫ r in s.val..t.val, C.base (C.clip r)) ≤ (t.val - s.val) * C.base s := by
    have h := intervalIntegral.integral_mono_on (show s.val ≤ t.val from hst)
      ((C.base.continuous.comp C.clip.continuous).intervalIntegrable _ _)
      (intervalIntegrable_const (c := C.base s) (μ := volume)) (fun r hr => by
        change C.base (C.clip r) ≤ C.base s
        rw [C.clip_eq ⟨s.property.1.trans hr.1,hr.2.trans t.property.2⟩]
        exact C.base_antitone hr.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul, Function.comp_def] using h
  refine (div_le_div_of_nonneg_right hi C.time.le).trans ?_
  change _ ≤ (2 - s.val / T) * C.base s - (2 - t.val / T) * C.base t
  calc
    _ = (2 - s.val / T) * C.base s - (2 - t.val / T) * C.base s := by ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left (C.base_antitone hst)
      (zero_le_one.trans (C.coefficient_one_le t))) _

theorem radius_antitone : Antitone C.radius := by
  intro s t h
  exact sub_nonneg.mp ((div_nonneg (intervalIntegral.integral_nonneg_of_forall
    (show s.val ≤ t.val from h) (fun r => (C.base_pos (C.clip r)).le))
    C.time.le).trans (C.gap h))

def weights : Weights (Time T) where
  ω := C.floorScale
  ρ := C.radius
  w := 1
  ω_pos := C.floor_pos
  ρ_nonneg t := (C.radius_pos t).le
  w_pos _ := zero_lt_one

theorem weights_one (t : Time T) : C.weights.w t = 1 := rfl

/-- The loss from changing polynomial scale on each argument of a graph
multiplier is bounded directly from (H1). -/
theorem polynomial_le (k : ℝ) (t : Time T) :
    P (C.scale t) k ≤ C.distortion * P (C.floorScale t) k := by
  unfold P
  rw [mul_add, mul_one, ← mul_assoc]
  exact add_le_add C.one_le (mul_le_mul_of_nonneg_right
    (C.scale_le_mul_floor t) (abs_nonneg _))


/-- An integrating factor with variable decay rate. There is no division
by the frequency. -/
theorem variable_gain {q : ℝ → ℝ} (hq : Continuous q) (t k : ℝ) (hT : 0 < T) :
    (∫ r in (0:ℝ)..t, q r * |k| *
        Real.exp (-((∫ v in r..t, q v) / T) * |k|)) ≤ T := by
  let J := fun r => ∫ v in r..t, q v
  have hd (r : ℝ) : HasDerivAt J (-q r) r :=
    intervalIntegral.integral_hasDerivAt_left (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  have he (r : ℝ) : HasDerivAt (fun x => T * Real.exp (-(J x / T) * |k|))
      (q r * |k| * Real.exp (-(J r / T) * |k|)) r := by
    refine (((((hd r).div_const T).neg.mul_const |k|).exp).const_mul T).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
  have hi : Continuous (fun r => q r * |k| * Real.exp (-(J r / T) * |k|)) :=
    (hq.mul continuous_const).mul (((hc.div_const T).neg.mul continuous_const).rexp)
  change (∫ r in (0:ℝ)..t, q r * |k| * Real.exp (-(J r / T) * |k|)) ≤ T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => he r)
    (hi.intervalIntegrable _ _)]
  have ht : J t = 0 := intervalIntegral.integral_same
  rw [ht, zero_div, neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact sub_le_self _ (mul_nonneg hT.le (Real.exp_pos _).le)

/-- Majorant after transferring the exponential at the source time to
the observation time. -/
def kernel (k : ℝ) (t : Time T) (r : ℝ) :=
  C.scale (C.clip r) * |k| *
    Real.exp ((C.radius t - C.radius (C.clip r)) * |k|)

theorem kernel_continuous (k : ℝ) (t : Time T) : Continuous (C.kernel k t) :=
  ((C.scale.continuous.comp C.clip.continuous).mul continuous_const).mul
    (((continuous_const.sub (C.radius.continuous.comp C.clip.continuous)).mul
      continuous_const).rexp)

def cost := C.distortion / C.unit * T

theorem cost_pos : 0 < C.cost := mul_pos (div_pos C.distortion_pos C.unit_pos) C.time

theorem kernel_bound (k : ℝ) (t : Time T) :
    (∫ r in (0:ℝ)..t.val, C.kernel k t r) ≤ C.cost := by
  let q := fun v => C.base (C.clip v)
  have hq : Continuous q := C.base.continuous.comp C.clip.continuous
  have hU : 0 < C.distortion / C.unit := div_pos C.distortion_pos C.unit_pos
  have hJ : Continuous (fun r => ∫ v in r..t.val, q v) :=
    continuous_iff_continuousAt.mpr fun r =>
      (intervalIntegral.integral_hasDerivAt_left (hq.intervalIntegrable _ _)
        (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).continuousAt
  have hg : Continuous (fun r => C.distortion / C.unit *
      (q r * |k| * Real.exp (-((∫ v in r..t.val, q v) / T) * |k|))) :=
    continuous_const.mul ((hq.mul continuous_const).mul
      (((hJ.div_const T).neg.mul continuous_const).rexp))
  refine (intervalIntegral.integral_mono_on t.property.1
    ((C.kernel_continuous k t).intervalIntegrable _ _) (hg.intervalIntegrable _ _) ?_).trans ?_
  · intro r hr
    have hb : C.scale (C.clip r) ≤ C.distortion / C.unit * q r := by
      change _ ≤ C.distortion / C.unit * (C.unit * C.floorScale (C.clip r))
      rw [← mul_assoc, div_mul_cancel₀ _ C.unit_pos.ne']
      exact C.scale_le_mul_floor _
    have hg' := C.gap (C.clip_le hr)
    have he : (C.clip r).val = r := congrArg Subtype.val
      (C.clip_eq ⟨hr.1,hr.2.trans t.property.2⟩)
    rw [he] at hg'
    rw [kernel, ← mul_assoc (C.distortion / C.unit), ← mul_assoc (C.distortion / C.unit)]
    refine mul_le_mul (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
      (Real.exp_pos _).le (mul_nonneg ((C.pos _).le.trans hb) (abs_nonneg _))
    exact (neg_sub _ _).symm.le.trans (neg_le_neg hg')
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (variable_gain hq t.val k C.time) hU.le

end Clock
end GsqgSingular.SlowGraph
