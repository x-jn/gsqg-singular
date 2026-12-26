module

public import GsqgSingular.PropagatorGraphExtend

@[expose] public section

/-! # Uniform cost of extending the selected output in ev:norm

The initial coefficient vanishes above 7/2. This concerns only the
initial data, and permits arbitrarily many active frequencies in the
interior of the moving strip. The initial time lies in the open early
window. At the joining time the time weights can jump.
-/

noncomputable section
namespace GsqgSingular.Propagator.GraphExtension

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving Observation)
open scoped ENNReal LateGraph.Moving

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable (P : Moving) {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {G : Grid} {R K k : ℝ} {J : ℝ≥0∞}

theorem active_eq (ha : P.a < -P.S) (t : (full P).Time) :
    activeAmplitude P.r₀ P.h P.S t = activeAmplitude P.r₀ P.h P.S (clamp P t) := by
  rcases le_total P.a t.val with ht | ht
  · rw [clamp_eq P t ht]
  rw [clamp_left P t ht]
  change _ = activeAmplitude P.r₀ P.h P.S P.a
  rw [activeAmplitude,ite_eq_left (ht.trans_lt ha),activeAmplitude,ite_eq_left ha]

theorem energy_eq (ha : P.a < -P.S) (t : (full P).Time) :
    (full P).v t = P.v (clamp P t) := by
  change P.v t = _
  simp only [Moving.v,energyWeight_eq,active_eq P ha t]

theorem jet_eq (ha : P.a < -P.S) (t : (full P).Time) (j : ℕ) :
    (full P).w j t = P.w j (clamp P t) := by
  change P.w j t = _
  simp only [Moving.w,jetWeight,active_eq P ha t]

omit [CompactSpace E] in
theorem num_zero_or_bound (hR : 0 ≤ R) (u : C(P.Time,Jet E M))
    (hu : R < height J k → u (left P) = 0) (t : (full P).Time) (n : ℕ) :
    u (clamp P t) = 0 ∨ (full P).num (height J k) k n t ≤
      Real.exp (P.base*R) * P.num (height J k) k n (clamp P t) := by
  rcases le_total P.a t.val with ht | ht
  · right
    have he : (full P).num (height J k) k n t = P.num (height J k) k n (clamp P t) := by
      change Real.exp (P.radius t * _) * _ = P.num _ _ _ _
      rw [Moving.num,clamp_eq P t ht]
    rw [he]
    exact le_mul_of_one_le_left (P.num_pos ..).le
      (Real.one_le_exp (mul_nonneg P.base_pos.le hR))
  rcases lt_or_ge R (height J k) with hk | hk
  · left
    rw [clamp_left P t ht,hu hk]
  right
  rw [Moving.num,Moving.num,height_cap,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (radius_factor P t (height_nonneg _ _) hk) (by positivity)

omit [CompactSpace E] in
theorem probe_bound (hR : 0 ≤ R) (u : C(P.Time,Jet E M))
    (hu : R < height J k → u (left P) = 0) (t : (full P).Time)
    (n : ℕ) (A : Jet E M →L[ℂ] H) {d : ℝ} (hd : 0 < d) :
    (full P).num (height J k) k n t * ‖A (u.comp (clamp P) t)‖ / d ≤
      Real.exp (P.base*R) * (P.num (height J k) k n (clamp P t) * ‖A (u (clamp P t))‖ / d) := by
  rw [ContinuousMap.comp_apply,← mul_div_assoc,← mul_assoc]
  rcases num_zero_or_bound P hR u hu t n with hz | hb
  · rw [hz,map_zero,norm_zero,mul_zero,mul_zero]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hd.le

theorem mode_bound (O : Observation E M H) (ha : P.a < -P.S)
    (hR : 0 ≤ R) (u : C(P.Time,Jet E M)) (hu : R < height J k → u (left P) = 0) :
    graphMode ((full P).Z O) J k (u.comp (clamp P)) ≤
      Real.exp (P.base*R) * graphMode (P.Z O) J k u := by
  rw [graphMode,graphMode,mul_add,Finset.mul_sum,mul_left_comm (Real.exp _)]
  have hd := (LateGraph.discount_pos P.large k).le.trans (LateGraph.discount_le P.large k)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hd) (Finset.sum_le_sum ?_)
  · apply LateGraph.Probe.value_le
    intro t
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((P.Z O).energy.point_le _ _ _ (clamp P t)) (Real.exp_pos _).le)
    rw [(full P).Z_energy,P.Z_energy,energy_eq P ha]
    exact probe_bound P hR u hu t M O.embed (P.v_pos _)
  intro j _
  apply LateGraph.Probe.value_le
  intro t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (((P.Z O).jet j).point_le _ _ _ (clamp P t)) (Real.exp_pos _).le)
  rw [(full P).Z_jet,P.Z_jet,jet_eq P ha]
  exact probe_bound P hR u hu t (M-j) (component E M j) (P.w_pos _ _)

theorem graph_bound (O : Observation E M H) (ha : P.a < -P.S) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (u : P.Paths G K E M)
    (hu : ∀ j, R < height (ENNReal.ofReal K) (G.freq j) → coeff u j (left P) = 0) :
    graphSeminorm ((full P).Z O) G (ENNReal.ofReal K) (extend P G hK E M u) ≤
      Real.exp (P.base*R) * graphSeminorm (P.Z O) G (ENNReal.ofReal K) u := by
  rw [graphSeminorm_eq,graphSeminorm_eq]
  refine hasSum_le ?_ (summable_graphMode ((full P).Z O) G _ (extend P G hK E M u)).hasSum
    ((summable_graphMode (P.Z O) G _ u).hasSum.mul_left (Real.exp (P.base*R)))
  intro j
  rw [coeff_extend]
  exact mode_bound P O ha hR (coeff u j) (hu j)

theorem graph_bound_cap (O : Observation E M H) (ha : P.a < -P.S) (hK : 0 ≤ K)
    (u : P.Paths G K E M) :
    graphSeminorm ((full P).Z O) G (ENNReal.ofReal K) (extend P G hK E M u) ≤
      Real.exp (P.base*K) * graphSeminorm (P.Z O) G (ENNReal.ofReal K) u := by
  refine graph_bound P O ha hK hK u ?_
  intro j hj
  rw [height_finite hK] at hj
  exact False.elim ((not_lt_of_ge (min_le_right _ _)) hj)

theorem graph_bound_selected (O : Observation E M H) (ha : P.a < -P.S) (hK : 0 ≤ K)
    (u : P.Paths G K E M) (hu : ∀ j, 7/2 < |G.freq j| → coeff u j (left P) = 0) :
    graphSeminorm ((full P).Z O) G (ENNReal.ofReal K) (extend P G hK E M u) ≤
      Real.exp (P.base*(7/2)) * graphSeminorm (P.Z O) G (ENNReal.ofReal K) u :=
  graph_bound P O ha hK (by norm_num : (0:ℝ) ≤ 7/2) u
    (fun j hj => hu j (hj.trans_le (height_le _ _)))

end GsqgSingular.Propagator.GraphExtension
