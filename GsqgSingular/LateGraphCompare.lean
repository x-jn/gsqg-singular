/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphSource

@[expose] public section

/-!
# Explicit comparison of the three full lattice norms

The comparison constants do not depend on the period, the horizontal
frequency cap, or the small value rₑ at the joining time.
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
  {K k : ℝ} {G : Grid} (P : Moving) (O : Observation E m H)

def yCost (m : ℕ) := P.r₀⁻¹ * (√2 + ((m:ℝ)+1)) + P.D
def workCost (m : ℕ) := P.Γ + P.r₀ * P.jetCost m * P.L^37

theorem yCost_pos (m : ℕ) : 0 < P.yCost m :=
  add_pos (mul_pos (inv_pos.mpr P.rpos) (by positivity)) P.Dpos

theorem workCost_pos (m : ℕ) : 0 < P.workCost m :=
  add_pos P.Γpos (mul_pos (mul_pos P.rpos (P.jetCost_pos _)) (pow_pos P.Lpos _))

theorem rate_le_one (k : ℝ) : energyRate P.L k ≤ 1 := by
  unfold energyRate
  split <;> exact (one_div_le_one_div_of_le zero_lt_one (by first | exact P.large |
    exact one_le_pow₀ P.large)).trans_eq one_div_one

theorem Ymode_upper (K k : ℝ) (u : C(P.Time,Jet E m)) :
    P.Ymode O K k u ≤ P.yCost m * weight P.W (ENNReal.ofReal K) k u := by
  let W := weight P.W (ENNReal.ofReal K) k u
  have hw : 0 ≤ W := weight_nonneg ..
  have he : P.A0 O K k u ≤ P.r₀⁻¹ * √2 * W := (P.sourceEnergy O).value_bound ..
  have hj : (∑ j ∈ Finset.range (m+1), P.Aj K k u j) ≤
      ((m:ℝ)+1) * (P.r₀⁻¹ * W) := by
    refine (Finset.sum_le_sum (s := Finset.range (m+1))
      (g := fun _ => P.r₀⁻¹ * W) (fun j _ =>
        show P.Aj K k u j ≤ P.r₀⁻¹ * W from (P.sourceJet E m j).value_bound ..)).trans_eq ?_
    simp
  have hi : P.sourceEarly K k u ≤ W :=
    (div_le_self (P.slice_bounds P.I K k u).1 P.energy).trans (P.slice_bounds P.I K k u).2.1
  have hl : 1/P.L^37 ≤ 1 :=
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ P.large)).trans_eq one_div_one
  refine (add_le_add (add_le_add
    ((mul_le_of_le_one_left (P.A0_nonneg O K k u) (P.rate_le_one k)).trans he)
    ((mul_le_of_le_one_left (Finset.sum_nonneg (fun j _ => P.Aj_nonneg K k u j)) hl).trans hj))
    (mul_le_mul_of_nonneg_left hi P.Dpos.le)).trans_eq ?_
  change _ = P.yCost m * W
  unfold yCost
  ring

theorem early_le_Ymode (K k : ℝ) (u : C(P.Time,Jet E m)) :
    P.slice P.I K k u ≤ P.Γ * P.Ymode O K k u := by
  have he := mul_nonneg (WeightedStep.rate_nonneg P.Lpos k) (P.A0_nonneg O K k u)
  have hj := mul_nonneg (div_nonneg zero_le_one (pow_nonneg P.Lpos.le 37))
    (Finset.sum_nonneg (s := Finset.range (m+1)) fun j _ => P.Aj_nonneg K k u j)
  rw [mul_comm P.Γ,← div_le_iff₀ P.Γpos]
  exact (le_mul_of_one_le_left (P.early_nonneg K k u) P.source).trans
    (le_add_of_nonneg_left (add_nonneg he hj))

theorem late_le_Ymode (K k : ℝ) (u : C(P.Time,Jet E m)) :
    P.slice P.J K k u ≤ (P.r₀ * P.jetCost m * P.L^37) * P.Ymode O K k u := by
  have he := mul_nonneg (WeightedStep.rate_nonneg P.Lpos k) (P.A0_nonneg O K k u)
  have hi := mul_nonneg P.Dpos.le (P.early_nonneg K k u)
  have hj : (∑ j ∈ Finset.range (m+1), P.Aj K k u j) ≤ P.L^37 * P.Ymode O K k u := by
    rw [mul_comm,← div_le_iff₀ (pow_pos P.Lpos 37),← inv_mul_eq_div,← one_div]
    exact (le_add_of_nonneg_left he).trans (le_add_of_nonneg_right hi)
  rw [mul_assoc (P.r₀ * P.jetCost m)]
  have hc := (mul_pos P.rpos (P.jetCost_pos m)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj hc)
  apply P.slice_le (mul_nonneg hc (Finset.sum_nonneg fun j _ => P.Aj_nonneg K k u j))
  intro t ht
  rw [P.work_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj'
  have ha := (P.Aj_le_iff K k u j (P.Aj_nonneg K k u j)).mp le_rfl t ht
  rw [div_le_iff₀ (P.allowance_pos _)]
  refine ha.trans ?_
  have hw := P.w_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')) t
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw P.rpos.le)
    (P.Aj_nonneg K k u j)).trans_eq ?_
  ring

theorem Y_summable (u : P.Paths G K E m) :
    Summable (fun n => P.Ymode O K (G.freq n) (coeff u n)) :=
  Summable.of_nonneg_of_le (fun _ => P.Ymode_nonneg ..) (fun _ => P.Ymode_upper ..)
    ((hasSum_weight u).summable.mul_left (P.yCost m))

theorem Y_nonneg (u : P.Paths G K E m) : 0 ≤ P.Y O u :=
  tsum_nonneg fun _ => P.Ymode_nonneg ..

theorem Y_upper (u : P.Paths G K E m) : P.Y O u ≤ P.yCost m * ‖u‖ :=
  hasSum_le (fun _ => P.Ymode_upper ..) (P.Y_summable O u).hasSum
    ((hasSum_weight u).mul_left (P.yCost m))

theorem work_le_Y (u : P.Paths G K E m) : P.workMass u ≤ P.workCost m * P.Y O u := by
  rw [workCost,add_mul]
  have hy := (P.Y_summable O u).hasSum
  exact add_le_add
    (hasSum_le (fun _ => P.early_le_Ymode ..) (P.slice_summable P.I u).hasSum
      (hy.mul_left P.Γ))
    (hasSum_le (fun _ => P.late_le_Ymode ..) (P.slice_summable P.J u).hasSum
      (hy.mul_left (P.r₀ * P.jetCost m * P.L^37)))

theorem compare (u : P.Paths G K E m) :
    (P.Z O).mass u ≤ (√2+((m:ℝ)+1)) * P.workMass u ∧
    P.workMass u ≤ (2 * P.jetCost m) * (P.Z O).mass u ∧
    P.Y O u ≤ P.yCost m * P.workMass u ∧
    P.workMass u ≤ P.workCost m * P.Y O u := by
  obtain ⟨h₁,h₂⟩ := P.workMass_compare u
  obtain ⟨h₃,h₄⟩ := P.Z_compare O u
  exact ⟨h₃.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)),
    h₂.trans ((mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (mul_assoc ..).symm),
    (P.Y_upper O u).trans (mul_le_mul_of_nonneg_left h₁ (P.yCost_pos _).le),
    P.work_le_Y O u⟩

end GsqgSingular.LateGraph.Moving
