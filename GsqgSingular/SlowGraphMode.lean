/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphClock
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# The single-mode Volterra map on compatible vertical jets

The time integration takes place in the closed space of compatible jets.
The weighted array is used only for estimates. The top derivative never
has to be reconstructed from a componentwise limit.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set MeasureTheory
namespace GsqgSingular.SlowGraph
open Causal Horizontal VerticalJet

variable {T : ℝ} {E : Set ℝ} [CompactSpace E] {m : ℕ}

/-- Weighted ℓ¹ sum of the jet coordinates after a Bochner integral. -/
theorem A_integral {f : ℝ → Jet E m} (hf : Continuous f) {a b ω : ℝ}
    (hab : a ≤ b) (hω : 0 ≤ ω) (k : ℝ) :
    A ω k (∫ s in a..b, f s) ≤ ∫ s in a..b, A ω k (f s) := by
  let p := fun i : Fin (m+1) => P ω k ^ (m-i.val)
  let g := fun (i : Fin (m+1)) (s : ℝ) => p i * ‖coord E m i (f s)‖
  have hi (i : Fin (m+1)) (_ : i ∈ Finset.univ) : IntervalIntegrable (g i) volume a b :=
    (continuous_const.mul (((coord E m i).continuous.comp hf).norm)).intervalIntegrable _ _
  change (∑ i : Fin (m+1), p i * ‖coord E m i (∫ s in a..b, f s)‖) ≤
    ∫ s in a..b, ∑ i, g i s
  rw [intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← (coord E m i).intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
  change _ ≤ ∫ s in a..b, p i * ‖coord E m i (f s)‖
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab)
    (pow_nonneg (P_nonneg hω k) _)

theorem continuous_A {X : Type*} [TopologicalSpace X] {f : X → Jet E m}
    (hf : Continuous f) (ω k : ℝ) : Continuous (fun x => A ω k (f x)) :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul (((coord E m i).continuous.comp hf).norm)

namespace Clock

variable (C : Clock T)

def integrand (σ : C(Time T, ℂ)) (v : C(Time T, Jet E m)) (s : ℝ) :=
  σ (C.clip s) • v (C.clip s)

theorem integrand_continuous (σ : C(Time T, ℂ)) (v : C(Time T, Jet E m)) :
    Continuous (C.integrand σ v) :=
  (σ.continuous.comp C.clip.continuous).smul (v.continuous.comp C.clip.continuous)

/-- Time integral of a scalar symbol multiplying a vertical path. -/
def accumulate (σ : C(Time T, ℂ)) :
    C(Time T, Jet E m) →ₗ[ℂ] C(Time T, Jet E m) where
  toFun v :=
    ⟨fun t => ∫ s in (0:ℝ)..t.val, C.integrand σ v s,
      (intervalIntegral.continuous_primitive
        (fun a b => (C.integrand_continuous σ v).intervalIntegrable a b) 0).comp
        continuous_subtypeVal⟩
  map_add' u v := by
    refine ContinuousMap.ext fun t => ?_
    change (∫ s in (0:ℝ)..t.val, C.integrand σ (u+v) s) = _
    have h (s : ℝ) : C.integrand σ (u+v) s =
        C.integrand σ u s + C.integrand σ v s := smul_add _ _ _
    simp_rw [h]
    exact intervalIntegral.integral_add ((C.integrand_continuous σ u).intervalIntegrable _ _)
      ((C.integrand_continuous σ v).intervalIntegrable _ _)
  map_smul' c v := by
    refine ContinuousMap.ext fun t => ?_
    change (∫ s in (0:ℝ)..t.val, C.integrand σ (c • v) s) = _
    have h (s : ℝ) : C.integrand σ (c • v) s = c • C.integrand σ v s :=
      smul_comm (σ (C.clip s)) c (v (C.clip s))
    simp_rw [h]
    exact intervalIntegral.integral_smul c _


theorem accumulate_eq (σ : C(Time T, ℂ)) (v : C(Time T, Jet E m)) (t : Time T) :
    C.accumulate σ v t =
      ∫ s in (0:ℝ)..t.val, σ (C.clip s) • v (C.clip s) := rfl

@[simp] theorem accumulate_initial (σ : C(Time T, ℂ)) (v : C(Time T, Jet E m)) :
    C.accumulate σ v C.start = 0 := by
  rw [accumulate_eq]
  exact intervalIntegral.integral_same

/-- One-sided time derivative at either endpoint, including all vertical
components at once. -/
theorem accumulate_derivative (σ : C(Time T, ℂ)) (v : C(Time T, Jet E m)) (t : Time T) :
    HasDerivWithinAt (fun s => C.accumulate σ v (C.clip s)) (σ t • v t) (Icc 0 T) t.val := by
  have hc := C.integrand_continuous σ v
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t.val)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : C.integrand σ v t = σ t • v t := by rw [integrand, clip_val]
  rw [he] at hd
  refine hd.hasDerivWithinAt.congr_of_mem (fun r hr => ?_) t.property
  rw [C.clip_eq hr]
  rfl

def ratio (σ : C(Time T, ℂ)) (k : ℝ) (t : Time T) (s : ℝ) :=
  ‖σ (C.clip s)‖ * Real.exp ((C.radius t - C.radius (C.clip s)) * |k|)

theorem ratio_continuous (σ : C(Time T, ℂ)) (k : ℝ) (t : Time T) :
    Continuous (C.ratio σ k t) :=
  (σ.continuous.comp C.clip.continuous).norm.mul
    (((continuous_const.sub (C.radius.continuous.comp C.clip.continuous)).mul
      continuous_const).rexp)

theorem factor_eq (k : ℝ) (t : Time T) :
    C.weights.factor k t = Real.exp (C.radius t * |k|) := by
  rw [Weights.factor, weights_one, div_one]
  rfl

theorem pointwise (σ : C(Time T, ℂ)) (k : ℝ) (v : C(Time T, Jet E m))
    (t : Time T) (s : ℝ) (hs : s ∈ Icc 0 t.val) :
    C.weights.factor k t * A (C.floorScale t) k (C.integrand σ v s) ≤
      C.ratio σ k t s * C.weights.envelope k v := by
  have hp : 0 ≤ C.ratio σ k t s :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  rw [integrand, A_smul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (A_mono (C.floor_pos t).le (C.floor_antitone (C.clip_le hs)) k (v (C.clip s)))
    (norm_nonneg _)) (C.weights.factor_pos _ _).le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (C.weights.le_envelope k v (C.clip s)) hp)
  rw [factor_eq, factor_eq, ratio, sub_mul, Real.exp_sub]
  change Real.exp _ * (_ * A (C.floorScale (C.clip s)) k _) ≤
    _ * (Real.exp _ * A (C.floorScale (C.clip s)) k _)
  exact le_of_eq (by field_simp)

theorem accumulate_bound (σ : C(Time T, ℂ)) (k : ℝ) (v : C(Time T, Jet E m))
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : Time T, (∫ s in (0:ℝ)..t.val, C.ratio σ k t s) ≤ B) :
    C.weights.envelope k (C.accumulate σ v) ≤ B * C.weights.envelope k v := by
  refine C.weights.envelope_le _ _ (mul_nonneg hB (C.weights.envelope_nonneg _ _)) ?_
  intro t
  have hc := C.integrand_continuous σ v
  change C.weights.factor k t * A (C.floorScale t) k
    (∫ s in (0:ℝ)..t.val, C.integrand σ v s) ≤ _
  refine (mul_le_mul_of_nonneg_left (A_integral hc t.property.1 (C.floor_pos t).le k)
    (C.weights.factor_pos k t).le).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  have hi := (continuous_const.mul (continuous_A hc (C.floorScale t) k) :
    Continuous (fun s => C.weights.factor k t * A (C.floorScale t) k
      (C.integrand σ v s))).intervalIntegrable (μ := volume) (0:ℝ) t.val
  have hj := ((C.ratio_continuous σ k t).mul
    (continuous_const (y := C.weights.envelope k v))).intervalIntegrable (μ := volume) (0:ℝ) t.val
  refine (intervalIntegral.integral_mono_on t.property.1 hi hj
    (C.pointwise σ k v t)).trans ?_
  simp only [Pi.mul_apply, intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h t) (C.weights.envelope_nonneg _ _)


def multiplier (k : ℝ) : C(Time T, ℂ) where
  toFun t := Complex.I * ↑(C.scale t * k)
  continuous_toFun := by fun_prop

theorem norm_multiplier (k : ℝ) (t : Time T) :
    ‖C.multiplier k t‖ = C.scale t * |k| := by
  change ‖Complex.I * ↑(C.scale t * k)‖ = _
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (C.pos t)]

theorem derivative_bound (k : ℝ) (v : C(Time T, Jet E m)) :
    C.weights.envelope k (C.accumulate (C.multiplier k) v) ≤
      C.cost * C.weights.envelope k v := by
  refine C.accumulate_bound _ _ _ C.cost_pos.le fun t => ?_
  simpa only [ratio, norm_multiplier, kernel] using C.kernel_bound k t

theorem plain_bound (k : ℝ) (v : C(Time T, Jet E m)) :
    C.weights.envelope k (C.accumulate 1 v) ≤ T * C.weights.envelope k v := by
  refine C.accumulate_bound _ _ _ C.time.le fun t => ?_
  have hb : ∀ s ∈ Icc (0:ℝ) t.val, C.ratio 1 k t s ≤ 1 := by
    intro s hs
    simp only [ratio, one_apply, norm_one, one_mul]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (C.radius_antitone (C.clip_le hs))) (abs_nonneg _))
  have h := intervalIntegral.integral_mono_on t.property.1
    ((C.ratio_continuous 1 k t).intervalIntegrable _ _)
    (intervalIntegrable_const (c := (1:ℝ)) (μ := volume)) hb
  exact (show (∫ s in (0:ℝ)..t.val, C.ratio 1 k t s) ≤ t.val by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h).trans t.property.2

end Clock
end GsqgSingular.SlowGraph
