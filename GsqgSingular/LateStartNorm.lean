/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartDefs
public import GsqgSingular.LateGraphCompare

@[expose] public section

/-!
# Splitting the initial source estimate at the joining time

The factor D in the source price applies only to the early slice.
The polynomial defect on the late interval cannot be charged D.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000

open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator
open scoped LateGraph.Moving

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : ℝ} {G : Grid} (P : Moving) (O : Observation E m H)

def outerCost (m : ℕ) := √2 + ((m:ℝ)+1)

theorem outerCost_pos (m : ℕ) : 0 < outerCost m := by unfold outerCost; positivity

theorem probe_late (p : Probe P.W E m H)
    (h : ∀ t : P.Time, (t:ℝ) < -P.S → p.d t = 0)
    (K k : ℝ) (v : C(P.Time,Jet E m)) :
    p.value K k v ≤ p.cost * P.slice P.J K k v := by
  apply p.value_le
  intro t
  rcases le_or_gt (-P.S) (t:ℝ) with ht | ht
  · let V := atFreq P.W (ENNReal.ofReal K) k
    have hb := mul_le_mul_of_nonneg_left (p.upper k t (v t)) (V.factor_pos k t).le
    rw [Probe.point,Probe.scale,mul_assoc]
    apply hb.trans
    unfold V
    rw [mul_left_comm, factor_eq]
    exact mul_le_mul_of_nonneg_left ((P.slice_bounds P.J K k v).2.2 t ⟨ht,t.property.2⟩)
      p.nonneg
  · rw [Probe.point,Probe.scale,h t ht,zero_mul,mul_zero,zero_mul]
    exact mul_nonneg p.nonneg (P.slice_bounds ..).1

theorem price_mode (K k : ℝ) (u : C(P.Time,Jet E m)) :
    P.Ymode O K k u ≤ (P.r₀⁻¹ * outerCost m) * P.slice P.J K k u +
      P.D * P.slice P.I K k u := by
  let W := P.slice P.J K k u
  have he : P.A0 O K k u ≤ P.r₀⁻¹ * √2 * W :=
    probe_late P (P.sourceEnergy O) (fun t ht => ite_eq_right (not_le.mpr ht)) K k u
  have hj : (∑ j ∈ Finset.range (m+1), P.Aj K k u j) ≤
      ((m:ℝ)+1) * (P.r₀⁻¹ * W) := by
    refine (Finset.sum_le_sum (s := Finset.range (m+1))
      (g := fun _ => P.r₀⁻¹ * W) (fun j _ =>
        show P.Aj K k u j ≤ P.r₀⁻¹ * W from
          probe_late P (P.sourceJet E m j) (fun t ht => ite_eq_right (not_le.mpr ht)) K k u)).trans_eq ?_
    simp
  have hi : P.sourceEarly K k u ≤ P.slice P.I K k u :=
    div_le_self (P.slice_bounds P.I K k u).1 P.energy
  have hl : 1/P.L^37 ≤ 1 :=
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ P.large)).trans_eq one_div_one
  refine (add_le_add (add_le_add
    ((mul_le_of_le_one_left (P.A0_nonneg O K k u) (P.rate_le_one k)).trans he)
    ((mul_le_of_le_one_left (Finset.sum_nonneg (fun j _ => P.Aj_nonneg K k u j)) hl).trans hj))
    (mul_le_mul_of_nonneg_left hi P.Dpos.le)).trans_eq ?_
  unfold outerCost W
  ring

theorem price (u : P.Paths G K E m) :
    P.Y O u ≤ P.r₀⁻¹ * outerCost m * P.sliceMass P.J u + P.D * P.sliceMass P.I u :=
  hasSum_le (fun i => price_mode P O K (G.freq i) (coeff u i)) (P.Y_summable O u).hasSum
    (((P.slice_summable P.J u).hasSum.mul_left _).add
      ((P.slice_summable P.I u).hasSum.mul_left _))

theorem price_of_slices {u : P.Paths G K E m} {A B : ℝ}
    (hi : P.sliceMass P.I u ≤ A) (hj : P.sliceMass P.J u ≤ P.r₀ * B) :
    P.Y O u ≤ outerCost m * B + P.D * A := by
  have hp := P.rpos
  refine (price P O u).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hi P.Dpos.le))
  exact (mul_le_mul_of_nonneg_left hj
    (mul_nonneg (inv_pos.mpr hp).le (outerCost_pos _).le)).trans_eq (by field_simp)

end GsqgSingular.LateStart
