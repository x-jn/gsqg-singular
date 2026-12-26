/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowCoefficients

@[expose] public section

/-!
# Primitive of the late comparison error

The two physical endpoints can lie anywhere on the late interval.
The coordinate s is the physical-to-strip clock, not its inverse.
-/

noncomputable section
namespace GsqgSingular.OldFlow
set_option maxRecDepth 4096
open Set Real MeasureTheory Filter Stretch MovingFrame

/-- Here t = 1/l. The clock speed is ν. -/
structure LateClock (a b t f K : ℝ) (s ν : ℝ → ℝ) : Prop where
  time : a ≤ b
  large : 1 ≤ K
  pos : 0 < t
  small : t ≤ 1
  rate : 0 < f
  lower : 1 ≤ K * f
  range : ∀ r ∈ Icc a b, -(K/t^41) ≤ s r ∧ s r ≤ 0
  speed : ∀ r ∈ Icc a b, 0 ≤ ν r
  cont : ContinuousOn ν (Icc a b)
  deriv : ∀ r ∈ Icc a b, HasDerivWithinAt s (ν r) (Icc a b) r

variable {a b t f K κ u v : ℝ} {s ν : ℝ → ℝ}

def ripple (t f : ℝ) (s : ℝ → ℝ) (r : ℝ) : ℝ := √(wave t f (s r))

def weightAt (κ t f : ℝ) (s : ℝ → ℝ) (r : ℝ) : ℝ :=
  scale κ (t^100) (ripple t f s r)

def errorAt (K t f : ℝ) (s ν : ℝ → ℝ) (r : ℝ) : ℝ :=
  ν r * penalty K (t^30) (t^100) (ripple t f s r)

def primitive (K t f : ℝ) (s : ℝ → ℝ) (r : ℝ) : ℝ :=
  4*K^2 * ((t^30 * (2 / (f*t^40))) * ripple t f s r + t^100 * s r)

namespace LateClock
variable (h : LateClock a b t f K s ν)
include h

theorem rho (hu : u ∈ Icc a b) :
    0 ≤ ripple t f s u ∧ ripple t f s u ≤ t^39 ∧ t^39 ≤ t^30 := by
  have ht := h.pos
  refine ⟨sqrt_nonneg _,?_,pow_le_pow_of_le_one ht.le h.small (by decide)⟩
  have hf := h.rate
  rw [ripple,wave_sqrt ht]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (h.range _ hu).2))

theorem rho_deriv (hu : u ∈ Icc a b) :
    HasDerivWithinAt (ripple t f s)
      (f*t^40/2 * ripple t f s u * ν u) (Icc a b) u := by
  unfold ripple
  simp only [wave_sqrt h.pos]
  apply (((h.deriv _ hu).const_mul (f*t^40/2)).exp.const_mul (t^39)).congr_deriv
  ring

theorem rho_cont : ContinuousOn (ripple t f s) (Icc a b) :=
  fun _ hu => (h.rho_deriv hu).continuousWithinAt

theorem weight_deriv (κ : ℝ) (hu : u ∈ Icc a b) :
    HasDerivWithinAt (weightAt κ t f s)
      (κ*(f*t^40/2 * ripple t f s u * ν u)) (Icc a b) u :=
  ((h.rho_deriv hu).const_mul κ).add_const _

theorem weight_ac (κ : ℝ) :
    AbsolutelyContinuousOnInterval (weightAt κ t f s) a b :=
  ac_of_deriv h.time (fun _ hu => h.weight_deriv κ hu)
    (continuousOn_const.mul ((continuousOn_const.mul h.rho_cont).mul h.cont))

theorem monotone_weight (hk : 0 ≤ κ) :
    ∀ᵐ u, u ∈ Icc a b → ∃ ρ, HasDerivAt (weightAt κ t f s) ρ u ∧ 0 ≤ ρ := by
  filter_upwards [ae_interior a b] with r he hr
  have ht := h.pos
  have hf := h.rate
  have hρ := (h.rho hr).1
  have hn := h.speed r hr
  exact ⟨_,(h.weight_deriv κ hr).hasDerivAt (Icc_mem_nhds (he hr).1 (he hr).2),
    by positivity⟩

theorem error_cont : ContinuousOn (errorAt K t f s ν) (Icc a b) := by
  have h₁ : ContinuousOn (fun r => t^30 * ripple t f s r) (Icc a b) :=
    continuousOn_const.mul h.rho_cont
  have h₂ : ContinuousOn (fun r => t^30 * ripple t f s r + t^100) (Icc a b) :=
    h₁.add continuousOn_const
  have h₃ : ContinuousOn (fun r => 4*K^2 * (t^30 * ripple t f s r + t^100)) (Icc a b) :=
    continuousOn_const.mul h₂
  exact h.cont.mul h₃

theorem primitive_deriv (hu : u ∈ Icc a b) :
    HasDerivWithinAt (primitive K t f s) (errorAt K t f s ν u) (Icc a b) u := by
  have ht := h.pos
  have hf := h.rate
  apply ((((h.rho_deriv hu).const_mul (t^30 * (2/(f*t^40)))).add
    ((h.deriv _ hu).const_mul (t^100))).const_mul (4*K^2)).congr_deriv
  rw [errorAt,penalty]
  field_simp

theorem primitive_eq (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    (∫ r in u..v, errorAt K t f s ν r) = primitive K t f s v - primitive K t f s u := by
  have sub := Icc_subset_Icc hu hv
  have hd (r : ℝ) (hr : r ∈ Icc u v) := (h.primitive_deriv (sub hr)).mono sub
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (fun _ hr => (hd _ hr).continuousWithinAt)
    (fun _ hr => (hd _ (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    ((h.error_cont.mono sub).intervalIntegrable_of_Icc huv)

theorem ripple_change (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    (t^30 * (2/(f*t^40)))*(ripple t f s v-ripple t f s u) ≤ 2*K*t^29 := by
  have ht := h.pos
  have hf := h.rate
  calc
    _ ≤ (t^30 * (2/(f*t^40))) * t^39 :=
      mul_le_mul_of_nonneg_left ((sub_le_self _ (h.rho hu).1).trans
        (h.rho hv).2.1) (by positivity)
    _ = 2*(1/f)*t^29 := by field_simp
    _ ≤ _ := by
      have hle := (div_le_iff₀ hf).mpr h.lower
      gcongr

theorem clock_change (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    t^100*(s v-s u) ≤ K*t^29 := by
  have ht := h.pos
  have hk := zero_lt_one.trans_le h.large
  calc
    _ ≤ t^100 * (K/t^41) := mul_le_mul_of_nonneg_left
      (by linarith only [(h.range _ hu).1,(h.range _ hv).2]) (by positivity)
    _ = K*t^59 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht.le h.small (by decide)) hk.le

theorem integrated_error (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    (∫ r in u..v, errorAt K t f s ν r) ≤ 12*K^3*t^29 := by
  rw [h.primitive_eq hu huv hv,primitive,primitive]
  have hu' : u ∈ Icc a b := ⟨hu,huv.trans hv⟩
  have hv' : v ∈ Icc a b := ⟨hu.trans huv,hv⟩
  linarith only [mul_le_mul_of_nonneg_left
    (add_le_add (h.ripple_change hu' hv') (h.clock_change hu' hv')) (sq_nonneg K)]

end LateClock

end GsqgSingular.OldFlow
end
