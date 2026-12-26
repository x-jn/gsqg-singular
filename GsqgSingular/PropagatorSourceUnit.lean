module

public import GsqgSingular.PropagatorSourceControl
public import GsqgSingular.PropagatorCompatibility

@[expose] public section

/-! # From the capped lattice weight back to the source controls

A single lower bound for the three denominators suffices at fixed
scales. This comparison is allowed to depend on the scales. It does
not depend on the cap, the geometric clock, or the choice of lattice.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open WeightedStep (extend extend_on)

variable {ε α L K P Q S f h s D : ℝ} {φ : ℝ → ℝ} {b c M : ℕ}
    (w : StripProfile α ε φ)

/-- All three time-dependent allowances dominate this fixed constant
on the window where they are used. -/
def sourceUnit (L h S : ℝ) := 1/L^78 * amplitude (1/L^78) h (-S)

namespace DiscardScale

variable (H : DiscardScale L P f Q S h s D)

include H

theorem sourceUnit_pos : 0 < sourceUnit L h S := by
  have hL := zero_lt_one.trans_le H.large
  unfold sourceUnit amplitude
  positivity

theorem sourceUnit_early (b : ℕ) :
    sourceUnit L h S ≤ Q^b * amplitude (1/L^78) h (-S) := by
  have hL := zero_lt_one.trans_le H.large
  have hr : 1/L^78 ≤ 1 :=
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ H.large)).trans_eq one_div_one
  exact mul_le_mul_of_nonneg_right (hr.trans (one_le_pow₀ (one_le_two.trans H.scale)))
    (amplitude_nonneg (by positivity) _ _)

theorem sourceUnit_energy {r : ℝ} (hr : -S ≤ r) :
    sourceUnit L h S ≤ 1/L^78 * amplitude (1/L^78) h r := by
  have hL := zero_lt_one.trans_le H.large
  exact mul_le_mul_of_nonneg_left (amplitude_mono (by positivity) H.growth hr) (by positivity)

theorem sourceUnit_jet (α : ℝ) (j c : ℕ) (r : ℝ) :
    sourceUnit L h S ≤ 1/L^78 * jetWeight (Q^c) (jetRatio α L) (1/L^78) h S j r := by
  have hL := zero_lt_one.trans_le H.large
  have hη := (jetRatio_bounds H.large α).1
  have h₀ : 0 ≤ 1/L^78 := by positivity
  unfold sourceUnit jetWeight
  refine mul_le_mul_of_nonneg_left ?_ h₀
  exact (le_mul_of_one_le_left (amplitude_nonneg h₀ _ _)
    (one_le_pow₀ (one_le_pow₀ (one_le_two.trans H.scale)))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (activeAmplitude_nonneg h₀ _ _ _)))

theorem sourceUnit_pay {x y : ℝ} (hx : 0 ≤ x) (hy : sourceUnit L h S ≤ y) :
    2*x ≤ y*(2/sourceUnit L h S*x) := by
  have hp := H.sourceUnit_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (by positivity))
  exact le_of_eq (by field_simp)

end DiscardScale

theorem StripProfile.embed_component (u : Jet (domain ε) M) :
    ‖w.embed M u‖ ≤ 2 * ‖component (domain ε) M 0 u‖ := by
  let h : 0+0 ≤ M := Nat.zero_le _
  have hu := w.embedLinear_bound (derivativeCLM (domain ε) M h u)
  change ‖w.embed 0 (derivativeCLM (domain ε) M h u)‖ ≤ _ at hu
  rw [w.embed_derivative_zero h,norm_eq_sum,Fin.sum_univ_one,coord_derivativeCLM] at hu
  rw [component_eq _ M (Nat.zero_le M)]
  exact hu.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_self_iff.mpr (.inr one_le_two)) (norm_nonneg _))

theorem StripProfile.embed_total (k : ℝ) (u : Jet (domain ε) M) :
    (1+|k|)^M * ‖w.embed M u‖ ≤ 2 * A 1 k u := by
  have hc := component_le_A zero_le_one k u (show 0+M ≤ M by omega)
  rw [Horizontal.P,one_mul] at hc
  refine (mul_le_mul_of_nonneg_left (w.embed_component u) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc zero_le_two

theorem weight_point (H : DiscardScale L P f Q S h s D) (hK : 0 ≤ K) {k r : ℝ}
    (N : C(Icc s 0,Jet (domain ε) M)) (hr : r ∈ Icc s 0) :
    Real.exp (movingRadius f P Q S r * min |k| K) * A 1 k (extend N r) ≤
      Capped.weight H.weights (ENNReal.ofReal K) k N := by
  have h₁ := (Capped.atFreq H.weights (ENNReal.ofReal K) k).le_envelope k N ⟨r,hr⟩
  rw [Capped.factor_eq,Capped.height_finite hK] at h₁
  change Real.exp (movingRadius f P Q S r * min |k| K) / 1 * A 1 k (N ⟨r,hr⟩) ≤ _ at h₁
  rw [div_one] at h₁
  rw [extend_on _ hr]
  exact h₁

end GsqgSingular.Propagator
