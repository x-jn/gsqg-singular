/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphClock

@[expose] public section

/-!
# The actual allowances and the moving graph norm

The Hilbert space observation is the vertical profile norm τ. Unlike
a bound by the entire jet, its value estimate is uniform after the
full horizontal multiplier of order m is restored.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal Horizontal.VerticalJet Horizontal.Capped

structure Observation (E : Set ℝ) [CompactSpace E] (m : ℕ)
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  embed : Jet E m →L[ℂ] H
  bound : ∀ u, ‖embed u‖ ≤ √2 * ‖component E m 0 u‖

namespace Moving
variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {K F : ℝ} {G : Grid} (P : Moving)

theorem component_bound (j : ℕ) (k : ℝ) (u : Jet E m) :
    (1+|k|)^(m-j) * ‖component E m j u‖ ≤ A 1 k u := by
  by_cases hj : j ≤ m
  · simpa only [Horizontal.P,one_mul] using component_le_A zero_le_one k u
      (i := j) (h := m-j) (by omega)
  rw [component,dite_eq_right (by omega : ¬ j < m+1)]
  change (1+|k|)^(m-j) * ‖(0 : C(E,ℂ))‖ ≤ A 1 k u
  rw [norm_zero,mul_zero]
  exact A_nonneg zero_le_one _ _

theorem A_components (k : ℝ) (u : Jet E m) :
    A 1 k u = ∑ j ∈ Finset.range (m+1), (1+|k|)^(m-j) * ‖component E m j u‖ := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => (1+|k|)^(m-j) * ‖component E m j u‖)]
  simp only [A,Horizontal.P,one_mul,component_val]

def jetProbe (E : Set ℝ) [CompactSpace E] (m j : ℕ) (d : P.Time → ℝ)
    (hF : 0 ≤ F) (hd : ∀ t, d t ∈ Icc (0:ℝ) F) : Probe P.W E m C(E,ℂ) where
  map := component E m j
  order := m-j
  order_le := Nat.sub_le _ _
  d := d
  d_nonneg := fun t => (hd t).1
  cost := F
  nonneg := hF
  upper k t u := by
    rw [mul_assoc]
    exact mul_le_mul (hd t).2 (component_bound j k u) (by positivity) hF

def energyProbe (O : Observation E m H) (d : P.Time → ℝ)
    (hF : 0 ≤ F) (hd : ∀ t, d t ∈ Icc (0:ℝ) F) : Probe P.W E m H where
  map := O.embed
  order := m
  order_le := le_rfl
  d := d
  d_nonneg := fun t => (hd t).1
  cost := F * √2
  nonneg := by positivity
  upper k t u := by
    have hu := component_bound 0 k u
    rw [Nat.sub_zero] at hu
    calc
      _ ≤ F * (1+|k|)^m * (√2 * ‖component E m 0 u‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hd t).2 (by positivity))
          (O.bound u) (norm_nonneg _) (by positivity)
      _ = F * √2 * ((1+|k|)^m * ‖component E m 0 u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

def Z (O : Observation E m H) : GraphNorm P.W E m H where
  L := P.L
  large := P.large
  energy := P.energyProbe O (fun t => P.allowance t / P.v t) zero_le_one
    (fun _ => ⟨div_nonneg (P.allowance_pos _).le (P.v_pos _).le,
      (div_le_one (P.v_pos _)).mpr (P.allowance_le_v _)⟩)
  jet j := P.jetProbe E m j (fun t => P.allowance t / P.w j t) zero_le_one
    (fun _ => ⟨div_nonneg (P.allowance_pos _).le (P.w_pos _ _).le,
      (div_le_one (P.w_pos _ _)).mpr (P.allowance_le_w _ _)⟩)

def num (K k : ℝ) (n : ℕ) (t : P.Time) :=
  Real.exp (P.radius t * height (ENNReal.ofReal K) k) * (1+|k|)^n

theorem num_pos (K k : ℝ) (n : ℕ) (t : P.Time) : 0 < P.num K k n t := by
  unfold num
  positivity

theorem point_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (p : Probe P.W E m Y) (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :
    p.point K k u t = P.num K k p.order t * ‖p.map (u t)‖ * p.d t / P.allowance t := by
  rw [Probe.point,Probe.scale,factor_eq]
  change (Real.exp (P.radius t * _) / P.allowance t * _) * _ = _
  unfold num
  ring

theorem Z_energy (O : Observation E m H) (K k : ℝ)
    (u : C(P.Time,Jet E m)) (t : P.Time) :
    (P.Z O).energy.point K k u t = P.num K k m t * ‖O.embed (u t)‖ / P.v t := by
  rw [P.point_eq]
  change P.num K k m t * ‖O.embed (u t)‖ * (P.allowance t / P.v t) / P.allowance t = _
  have := P.allowance_pos t
  have := P.v_pos t
  field_simp

theorem Z_jet (O : Observation E m H) (K k : ℝ)
    (u : C(P.Time,Jet E m)) (t : P.Time) (j : ℕ) :
    ((P.Z O).jet j).point K k u t =
      P.num K k (m-j) t * ‖component E m j (u t)‖ / P.w j t := by
  rw [P.point_eq]
  change P.num K k (m-j) t * ‖component E m j (u t)‖ *
    (P.allowance t / P.w j t) / P.allowance t = _
  have := P.allowance_pos t
  have := P.w_pos j t
  field_simp

def work (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :=
  Real.exp (P.radius t * height (ENNReal.ofReal K) k) / P.allowance t * A 1 k (u t)

theorem work_nonneg (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :
    0 ≤ P.work K k u t :=
  mul_nonneg (div_nonneg (exp_pos _).le (P.allowance_pos _).le) (A_nonneg zero_le_one k _)

theorem work_le (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :
    P.work K k u t ≤ weight P.W (ENNReal.ofReal K) k u := by
  have ht := (atFreq P.W (ENNReal.ofReal K) k).le_envelope k u t
  rw [factor_eq] at ht
  exact ht

theorem weight_le {k b : ℝ} {u : C(P.Time,Jet E m)}
    (hb : 0 ≤ b) (ht : ∀ t, P.work K k u t ≤ b) :
    weight P.W (ENNReal.ofReal K) k u ≤ b := by
  refine Weights.envelope_le _ _ _ hb (fun t => ?_)
  rw [factor_eq]
  exact ht t

theorem work_sum (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :
    P.work K k u t = ∑ j ∈ Finset.range (m+1),
      P.num K k (m-j) t * ‖component E m j (u t)‖ / P.allowance t := by
  rw [work,A_components,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by unfold num; ring)

theorem Z_cost (O : Observation E m H) :
    (P.Z O).cost = √2 + ((m:ℝ)+1) := by
  change 1 * √2 + (∑ _j ∈ Finset.range (m+1), (1:ℝ)) = _
  simp

theorem weight_le_Z (O : Observation E m H) (K k : ℝ) (u : C(P.Time,Jet E m)) :
    weight P.W (ENNReal.ofReal K) k u ≤ P.jetCost m * (P.Z O).mode K k u := by
  have hn := (P.jetCost_pos m).le
  refine P.weight_le (mul_nonneg hn ((P.Z O).mode_nonneg ..)) fun t => ?_
  rw [P.work_sum,GraphNorm.mode]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (discount_pos (P.Z O).large _).le ((P.Z O).energy.value_nonneg ..))) hn)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have he := ((P.Z O).jet j).point_le K k u t
  rw [P.Z_jet,div_le_iff₀ (P.w_pos _ _)] at he
  rw [div_le_iff₀ (P.allowance_pos _)]
  refine he.trans ?_
  rw [mul_comm (P.jetCost m),mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.w_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) t)
    (((P.Z O).jet j).value_nonneg ..)

theorem Z_compare (O : Observation E m H) (u : P.Paths G K E m) :
    (P.Z O).mass u ≤ (√2+((m:ℝ)+1)) * ‖u‖ ∧
    ‖u‖ ≤ P.jetCost m * (P.Z O).mass u := by
  rw [← P.Z_cost O]
  exact ⟨(P.Z O).mass_bound u,hasSum_le (fun _ => P.weight_le_Z O _ _ _)
    (hasSum_weight u) (((P.Z O).summable u).hasSum.mul_left (P.jetCost m))⟩

end Moving
end GsqgSingular.LateGraph
