/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ActualEnergy
public import GsqgSingular.LogRate
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Time-dependent Sobolev orders for the unforced periodic equation

Differentiate the growing frequencies and the decreasing weights together.
The closed-interval calculation uses the original real scalar solution.
-/

noncomputable section
open Set
namespace GsqgSingular.LogRate
open Galerkin LogTriad UniformDecay

variable {α S B t : ℝ} {f : Field} {θ : Path} {u : Velocity}

theorem order_bounds (hB : 0 ≤ B) (hS : B * S ≤ 1) (ht : t ∈ Icc 0 S) :
    4 ≤ 5 - B * t ∧ 5 - B * t ≤ 5 := by
  have hh := (mul_le_mul_of_nonneg_left ht.2 hB).trans hS
  exact ⟨by linarith only [hh], sub_le_self _ (mul_nonneg hB ht.1)⟩

private theorem weight_deriv (s B t : ℝ) (k : Mode) :
    HasDerivAt (fun r => wt (s - B * r) k) (-B * dw (s - B*t) k) t := by
  have h := ((((hasDerivAt_id' t).const_mul B).const_sub s).mul_const (factor k)).exp
  exact h.congr_deriv (by unfold dw wt; ring)

private theorem term_bound {s C D : ℝ} {a b : ℂ}
    (hB : 0 ≤ B) (hs : s ≤ 5) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ D) (k : Mode) :
    ‖2 * wt s k * (star a * b).re - B * (dw s k * ‖a‖ ^ 2)‖ ≤
      (2 * D + B * C) * Real.exp 5 * (Decay.weight k ^ 12 * ‖a‖) := by
  have hC := (norm_nonneg _).trans ha
  have hD := (norm_nonneg _).trans hb
  have hd := (dw_pos s k).le
  have hw := (wt_pos s k).le
  have h₀ : dw s k ≤ Real.exp 5 * Decay.weight k ^ 12 :=
    (cost_upper hs k).trans (mul_le_mul_of_nonneg_left (Rate.weight_le 6 k) (Real.exp_pos _).le)
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * wt s k),
    abs_of_nonneg (by positivity : 0 ≤ B * (dw s k * ‖a‖ ^ 2))]
  have hab := Complex.abs_re_le_norm (star a * b)
  rw [norm_mul, norm_star] at hab
  calc
    _ ≤ 2 * dw s k * (‖a‖ * D) + B * (dw s k * (‖a‖ * C)) := by
      refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (wt_le_dw s k) (by norm_num))
        (hab.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (abs_nonneg _)
        (by positivity)) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) hd) hB
    _ = (2 * D + B * C) * dw s k * ‖a‖ := by ring
    _ ≤ (2 * D + B * C) * (Real.exp 5 * Decay.weight k ^ 12) * ‖a‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (by positivity)) (norm_nonneg _)
    _ = _ := by ring

/-- Exact identity for a moving Sobolev order. The summands and their
derivatives are controlled up to either regular time face. -/
theorem derivative_from {s : ℝ} (hu : α ≤ 2) (h : Solves α f S θ u) (hB : 0 ≤ B)
    (hS : ∀ r ∈ Icc 0 S, s - B * r ≤ 5) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun z => energy (s - B*z) (fourier (θ z)))
      (rate α (s-B*t) (fourier (θ t)) - B * cost (s-B*t) (fourier (θ t)))
      (Icc 0 S) t := by
  have hr : Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  have ht' := hS t ht
  have hm := Synthesis.moments (hr.slice ht)
  obtain ⟨L, hL, hℓ⟩ := hr.bound 12
  obtain ⟨C, hC⟩ := hr.envelope_bound 0
  obtain ⟨D, hD⟩ := hr.time_reg.envelope_bound 0
  have hnnC := (norm_nonneg _).trans
    ((Decay.norm_fourier_le (θ t) 0).trans (hC t ht))
  have hnnD := (norm_nonneg _).trans
    ((Decay.norm_fourier_le (time S θ t) 0).trans (hD t ht))
  have hrate := summable_rate hu ht' hm
  have hcost := summable_cost ht' hm
  rw [rate, cost, ← tsum_mul_left, ← hrate.tsum_sub (hcost.mul_left B)]
  refine deriv_tsum_closed (F := fun z k => wt (s-B*z) k * ‖fourier (θ z) k‖ ^ 2)
    (D := fun z k => 2 * wt (s-B*z) k *
      (star (fourier (θ z) k) * rhs α (fourier (θ z)) (fourier (θ z)) k).re -
        B * (dw (s-B*z) k * ‖fourier (θ z) k‖ ^ 2))
    (fun z hz => summable_energy (hS z hz)
      (Synthesis.moments (hr.slice hz))) ?_
    (hL.mul_left ((2 * D + B * C) * Real.exp 5)) ?_ ht
  · intro k z hz
    refine ((weight_deriv s B z k).hasDerivWithinAt.mul
      (h.coeff_ode hz k).norm_sq).congr_deriv ?_
    rw [Complex.inner, Complex.star_def, mul_comm (rhs α _ _ k)]
    ring
  · intro k z hz
    have h₁ := (Decay.norm_fourier_le (θ z) k).trans (hC z hz)
    have h₂ := (Decay.norm_fourier_le (time S θ z) k).trans (hD z hz)
    rw [h.rhs_eq_time hz]
    exact (term_bound hB (hS z hz) h₁ h₂ k).trans
      (mul_le_mul_of_nonneg_left (hℓ k z hz) (by positivity))

theorem derivative (hu : α ≤ 2) (h : Solves α f S θ u) (hB : 0 ≤ B)
    (hS : B * S ≤ 1) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun z => energy (5 - B*z) (fourier (θ z)))
      (rate α (5-B*t) (fourier (θ t)) - B * cost (5-B*t) (fourier (θ t)))
      (Icc 0 S) t :=
  derivative_from hu h hB (fun _ hz => (order_bounds hB hS hz).2) ht

/-- The logarithmic cost has a nonpositive net coefficient whenever the
chosen speed of decrease of the order dominates the low norm. -/
theorem differential (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (hB : 0 ≤ B) (hS : B * S ≤ 1) (ht : t ∈ Icc 0 S) :
    ∃ d : ℝ, HasDerivWithinAt (fun z => energy (5 - B*z) (fourier (θ z))) d (Icc 0 S) t ∧
      d ≤ ((2-α) * 1024 * Wiener.embedding *
        Real.sqrt (energy (5-B*t) (fourier (θ t))) - B) * cost (5-B*t) (fourier (θ t)) := by
  refine ⟨_, derivative hu h hB hS ht, ?_⟩
  have hf := Lifetime.slice h ht
  have hm := Synthesis.moments hf
  obtain ⟨hs₀, hs₁⟩ := order_bounds hB hS ht
  have hr := abs_rate_le hα hu hs₀ hs₁ hm (Synthesis.fourier_symmetric _)
  have hc := (Wiener.le_h4 hα hu (Wiener.summable_hs hf 4)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hs4_le hs₀ hs₁ hm)) Wiener.embedding_pos.le)
  rw [sub_mul _ B, mul_assoc ((2 - α) * 1024) Wiener.embedding]
  refine sub_le_sub ?_ le_rfl
  exact (le_abs_self _).trans (hr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (sub_nonneg.mpr hu) (by norm_num)))
    (cost_nonneg _ _)))

end GsqgSingular.LogRate
