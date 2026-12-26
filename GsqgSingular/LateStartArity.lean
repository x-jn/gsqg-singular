/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartSeries

@[expose] public section

/-!
# Summing the weighted shell tuples from arity two onward
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

def tuples (p n : ℕ) := Fintype.piFinset fun _ : Fin (n+2) => Finset.Icc 1 p

def amount (p : ℕ) (B : ℝ) (z : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 p, B^j * z j

def size (m n : ℕ) (C a x : ℝ) :=
  C * (↑(n+2) + 1 : ℝ)^m * (a*x)^(n+2)

theorem amount_nonneg {p : ℕ} {B : ℝ} {z : ℕ → ℝ} (hB : 0 ≤ B) (hz : ∀ j, 0 ≤ z j) :
    0 ≤ amount p B z :=
  Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hB _) (hz j)

theorem amount_mono {p : ℕ} {B B' : ℝ} {z w : ℕ → ℝ} (hB : 0 ≤ B) (h : B ≤ B')
    (hz : ∀ j, 0 ≤ z j) (hw : ∀ j ∈ Finset.Icc 1 p, z j ≤ w j) :
    amount p B z ≤ amount p B' w :=
  Finset.sum_le_sum fun j hj => mul_le_mul (pow_le_pow_left₀ hB h _) (hw j hj)
    (hz j) (pow_nonneg (hB.trans h) _)


theorem tuple_sum (m n p : ℕ) (C a B R : ℝ) (z : ℕ → ℝ) :
    (∑ k ∈ tuples p n, B^(∑ i, k i) *
      (C * (↑(n+2) + 1 : ℝ)^m * a^(n+2) * ∏ i, R * z (k i))) =
      size m n C a (R * amount p B z) := by
  unfold tuples size amount
  rw [mul_pow a, ← mul_assoc _ (a^(n+2)), Finset.mul_sum _ _ R, Finset.sum_pow', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => mul_left_comm ..

def major (m n : ℕ) : ℝ := (↑(n+2) + 1 : ℝ)^m * (1/2:ℝ)^n

def majorCost (m : ℕ) : ℝ := ∑' n, major m n

theorem major_nonneg (m n : ℕ) : 0 ≤ major m n := by unfold major; positivity

theorem major_summable (m : ℕ) : Summable (major m) := by
  have h := Series.summable_majorant m 1 zero_le_one
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  have h' := ((summable_nat_add_iff 2).mpr h).mul_left 4
  apply h'.congr
  intro n
  unfold major
  rw [pow_add]
  ring

theorem majorCost_nonneg (m : ℕ) : 0 ≤ majorCost m :=
  tsum_nonneg (major_nonneg _)


theorem size_le {C a x : ℝ} (m n : ℕ) (hC : 0 ≤ C) (h₀ : 0 ≤ a*x)
    (hs : a*x ≤ 1/2) : size m n C a x ≤ C * (a*x)^2 * major m n := by
  unfold size major
  rw [pow_add]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hs n) (sq_nonneg _))
    (by positivity : 0 ≤ C * (↑(n+2)+1:ℝ)^m)).trans_eq ?_
  ring

def orderCost (m : ℕ) (L C a Z : ℝ) :=
  (L^m)^3 * C * (a*Z)^2

theorem size_normalized {L C a R Z : ℝ} (m n : ℕ) (hL : 0 ≤ L) (hR : 0 < R)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hs : a * (L^m * R * Z) ≤ 1/2) :
    size m n (L^m/R*C) a (L^m * R * Z) ≤ R * orderCost m L C a Z * major m n := by
  refine (size_le m n (by positivity) (by positivity) hs).trans_eq ?_
  unfold orderCost
  field_simp

variable {P : Moving} {G : Grid} {K : ℝ} {E : Set ℝ} [CompactSpace E] {m : ℕ}

theorem sum_arity {u : ℕ → P.Paths G K E m} {A B : ℝ}
    (hi : ∀ n, P.sliceMass P.I (u n) ≤ A * major m n)
    (hj : ∀ n, P.sliceMass P.J (u n) ≤ B * major m n) :
    Summable (fun n => ‖u n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (((major_summable m).mul_left A).add ((major_summable m).mul_left B))
  intro n
  exact (P.workMass_compare _).1.trans (add_le_add (hi n) (hj n))

theorem slice_arity {U : Set ℝ} (c : Clip P U)
    {u : ℕ → P.Paths G K E m} {v : P.Paths G K E m} {A : ℝ}
    (hv : HasSum u v) (hu : ∀ n, P.sliceMass U (u n) ≤ A * major m n) :
    P.sliceMass U v ≤ A * majorCost m := by
  rw [← c.exact_norm]
  have he (n) : ‖c.apply (u n)‖ ≤ A * major m n := (c.exact_norm _).trans_le (hu n)
  have hs := (c.pull G (ENNReal.ofReal K) P.W E m).map.hasSum hv
  have ha := (major_summable m).mul_left A
  change HasSum (fun n => c.apply (u n)) (c.apply v) at hs
  rw [← hs.tsum_eq]
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he ha)).trans
    (hasSum_le he (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he ha).hasSum
      ((major_summable m).hasSum.mul_left A))

end GsqgSingular.LateStart
