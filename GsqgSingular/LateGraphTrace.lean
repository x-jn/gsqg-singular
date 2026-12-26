/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphIntegrate

@[expose] public section

/-!
# Compensated division at the initial trace

The low-frequency gain is taken only up to 1/Q. At larger frequencies
the undivided energy estimate suffices. Neither estimate uses a lower
bound for the nonzero frequencies of the circle.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {K k T : ℝ} {G : Grid} (P : Moving) (O : Observation E m H)

theorem v_left : P.v P.a ≤ (P.Γ + 1) * P.re := by
  rw [add_mul,one_mul,v,energyWeight]
  split
  · exact le_add_of_nonneg_right P.re_pos.le
  exact add_le_add le_rfl (P.r_mono P.early)

theorem num_ge_one (K k : ℝ) (j : ℕ) (t : P.Time) : 1 ≤ P.num K k j t :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg
    ((half_pos P.base_pos).le.trans (P.radius_bounds t).1) (height_nonneg ..)))
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))

theorem trace_energy (K k : ℝ) (X : C(P.Time,Jet E m)) :
    ‖O.embed (X P.left)‖ ≤ ((P.Γ+1) * P.re) * P.L^5 * (P.Z O).mode K k X := by
  have h := (P.Z O).energy.point_le K k X P.left
  rw [P.Z_energy,div_le_iff₀ (P.v_pos _)] at h
  have hv := (P.Z O).energy.value_nonneg K k X
  have h₁ : (P.Z O).energy.value K k X ≤ P.L^5 * (P.Z O).mode K k X := by
    rw [← div_le_iff₀' (pow_pos P.Lpos _),← inv_mul_eq_div,← one_div]
    exact (mul_le_mul_of_nonneg_right (discount_range P.large k).1 hv).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ((P.Z O).jet j).value_nonneg ..))
  refine (le_mul_of_one_le_left (norm_nonneg _) (P.num_ge_one K k m P.left)).trans (h.trans ?_)
  rw [mul_comm _ (P.v P.left),mul_assoc _ (P.L^5)]
  exact mul_le_mul P.v_left h₁ hv ((P.v_pos _).le.trans P.v_left)

def tracePrice (T y z : ℝ) := T * P.Γ * y + P.Q * (P.Γ + 1) * P.L^5 * z

theorem sourceEarly_le (K k : ℝ) (N : C(P.Time,Jet E m)) :
    P.sourceEarly K k N ≤ P.Ymode O K k N := by
  rw [sourceEarly,div_le_iff₀' P.Γpos]
  exact P.early_le_Ymode O K k N

theorem tracePrice_nonneg (hT : 0 ≤ T) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ P.tracePrice T y z := by
  have := P.Γpos
  have := P.Qpos
  have := P.Lpos
  unfold tracePrice
  positivity

theorem trace_div (hT : 0 ≤ T) (K k : ℝ) (N X : C(P.Time,Jet E m))
    (htiny : 0 < |k| → |k| ≤ P.Q⁻¹ →
      ‖O.embed (X P.left)‖ ≤ T * |k| * (P.Γ * P.re) * P.sourceEarly K k N) :
    ‖O.embed (X P.left)‖ / |k| ≤
      P.re * P.tracePrice T (P.Ymode O K k N) ((P.Z O).mode K k X) := by
  have hy := P.Ymode_nonneg O K k N
  have hz := (P.Z O).mode_nonneg K k X
  have hΓ := P.Γpos
  have hr := P.re_pos
  have hQ := P.Qpos
  have hL := P.Lpos
  rcases eq_or_lt_of_le (abs_nonneg k) with h|h
  · rw [← h,div_zero]
    exact mul_nonneg hr.le (P.tracePrice_nonneg hT hy hz)
  rw [tracePrice,mul_add]
  rcases le_total |k| P.Q⁻¹ with hk|hk
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [div_le_iff₀ h]
    exact (htiny h hk).trans ((mul_le_mul_of_nonneg_left (P.sourceEarly_le O K k N)
      (by positivity : 0 ≤ T * |k| * (P.Γ * P.re))).trans_eq (by ring))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have hi : |k|⁻¹ ≤ P.Q := (inv_le_comm₀ h hQ).mpr hk
  rw [div_eq_mul_inv]
  exact (mul_le_mul (P.trace_energy O K k X) hi (inv_nonneg.mpr h.le)
    (by positivity)).trans_eq (by ring)

theorem primitive_left_le {R : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (K k : ℝ)
    (N X D : C(P.Time,Jet E m))
    (hlift : ‖X P.left‖ ≤ R * ‖O.embed (X P.left)‖)
    (htiny : 0 < |k| → |k| ≤ P.Q⁻¹ →
      ‖O.embed (X P.left)‖ ≤ T * |k| * (P.Γ * P.re) * P.sourceEarly K k N) :
    ‖P.primitive k X D P.left‖ ≤ R *
      (P.re * P.tracePrice T (P.Ymode O K k N) ((P.Z O).mode K k X)) := by
  rw [P.primitive_left_norm]
  refine (div_le_div_of_nonneg_right hlift (abs_nonneg k)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (P.trace_div O hT K k N X htiny) hR

end GsqgSingular.LateGraph.Moving
