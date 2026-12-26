/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphCompare

@[expose] public section

/-!
# Subadditivity of the actual moving source norm

The two clock intervals meet at their common endpoint. On the early
interval we take the supremum before summing modes. All frequency sums
below have explicit summability witnesses.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

variable {E : Set ℝ} [CompactSpace E] {m : ℕ} {K : ℝ} {G : Grid}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (P : Moving) (O : Observation E m H)

theorem slice_add (U : Set ℝ) (K k : ℝ) (u v : C(P.Time, Jet E m)) :
    P.slice U K k (u+v) ≤ P.slice U K k u + P.slice U K k v := by
  have hu := P.slice_bounds U K k u
  have hv := P.slice_bounds U K k v
  refine P.slice_le (add_nonneg hu.1 hv.1) fun t ht => ?_
  refine le_trans ?_ (add_le_add (hu.2.2 t ht) (hv.2.2 t ht))
  rw [work,work,work,← mul_add,add_apply]
  exact mul_le_mul_of_nonneg_left (A_add zero_le_one ..)
    (div_nonneg (Real.exp_pos _).le (P.allowance_pos _).le)

theorem slice_neg (U : Set ℝ) (K k : ℝ) (u : C(P.Time, Jet E m)) :
    P.slice U K k (-u) = P.slice U K k u := by
  have hw (t : P.Time) : P.work K k (-u) t = P.work K k u t := by
    rw [work,work,neg_apply,← neg_one_smul ℂ (u t),A_smul,
      norm_neg,norm_one,one_mul]
  unfold slice
  simp_rw [hw]

theorem sliceMass_add (U : Set ℝ) (u v : P.Paths G K E m) :
    P.sliceMass U (u+v) ≤ P.sliceMass U u + P.sliceMass U v :=
  hasSum_le (fun j => by rw [coeff_add]; exact P.slice_add ..)
    (P.slice_summable U _).hasSum ((P.slice_summable U u).hasSum.add (P.slice_summable U v).hasSum)

theorem sliceMass_neg (U : Set ℝ) (u : P.Paths G K E m) :
    P.sliceMass U (-u) = P.sliceMass U u := by
  refine tsum_congr fun j => ?_
  rw [show coeff (-u) j = -coeff u j from map_neg (atIndex G _ P.W E m j) u,P.slice_neg]

theorem sliceMass_sub (U : Set ℝ) (u v : P.Paths G K E m) :
    P.sliceMass U (u-v) ≤ P.sliceMass U u + P.sliceMass U v := by
  rw [sub_eq_add_neg]
  exact (P.sliceMass_add _ _ _).trans_eq (congrArg (_ + ·) (P.sliceMass_neg U v))

theorem sourceEarly_add (K k : ℝ) (u v : C(P.Time,Jet E m)) :
    P.sourceEarly K k (u+v) ≤ P.sourceEarly K k u + P.sourceEarly K k v := by
  rw [sourceEarly,sourceEarly,sourceEarly,← add_div]
  exact div_le_div_of_nonneg_right (P.slice_add ..) P.Γpos.le

theorem Ymode_add (K k : ℝ) (u v : C(P.Time,Jet E m)) :
    P.Ymode O K k (u+v) ≤ P.Ymode O K k u + P.Ymode O K k v := by
  unfold Ymode WeightedStep.price
  have hu := P.Lpos
  have hz := mul_le_mul_of_nonneg_left ((P.sourceEnergy O).value_add K k u v)
    (WeightedStep.rate_nonneg hu k)
  have hj := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range (m+1))
    (fun j _ => (P.sourceJet E m j).value_add K k u v)) (by positivity : 0 ≤ 1/P.L^37)
  have he := mul_le_mul_of_nonneg_left (P.sourceEarly_add K k u v) P.Dpos.le
  refine (add_le_add (add_le_add hz hj) he).trans_eq ?_
  unfold A0 Aj
  rw [Finset.sum_add_distrib]
  ring

theorem Y_add (u v : P.Paths G K E m) :
    P.Y O (u+v) ≤ P.Y O u + P.Y O v :=
  hasSum_le (fun j => by rw [coeff_add]; exact P.Ymode_add ..)
    (P.Y_summable O _).hasSum ((P.Y_summable O u).hasSum.add (P.Y_summable O v).hasSum)

theorem probe_neg (p : Probe P.W E m H) (K k : ℝ) (u : C(P.Time,Jet E m)) :
    p.value K k (-u) = p.value K k u := by
  have hp : p.point K k (-u) = p.point K k u := by
    funext t
    rw [Probe.point,Probe.point,neg_apply,map_neg,norm_neg]
  rw [Probe.value,Probe.value,hp]

theorem Ymode_neg (K k : ℝ) (u : C(P.Time,Jet E m)) :
    P.Ymode O K k (-u) = P.Ymode O K k u := by
  have hj : P.Aj K k (-u) = P.Aj K k u := by
    funext j
    exact P.probe_neg (P.sourceJet E m j) K k u
  simp only [Ymode,hj,A0,sourceEarly,P.slice_neg,P.probe_neg]

theorem Y_neg (u : P.Paths G K E m) : P.Y O (-u) = P.Y O u := by
  refine tsum_congr fun j => ?_
  rw [show coeff (-u) j = -coeff u j from map_neg (atIndex G _ P.W E m j) u,P.Ymode_neg]

theorem Y_sub (u v : P.Paths G K E m) :
    P.Y O (u-v) ≤ P.Y O u + P.Y O v := by
  rw [sub_eq_add_neg]
  exact (P.Y_add O _ _).trans_eq (congrArg (_ + ·) (P.Y_neg O v))

theorem Z_zero (G : Grid) (K : ℝ) :
    (P.Z O).mass (0 : P.Paths G K E m) = 0 := by
  refine le_antisymm (((P.Z O).mass_bound _).trans ?_) ((P.Z O).mass_nonneg _)
  rw [norm_zero,mul_zero]

end GsqgSingular.LateGraph.Moving
