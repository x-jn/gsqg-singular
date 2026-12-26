/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStep
public import GsqgSingular.Horizontal.Capped

@[expose] public section

/-!
# The two integer translations of the resonant band

The weights belong to the output frequency in the energy estimate.
For the linearization at the first harmonic, the input frequencies
are displaced by exactly one. Their discounts absorb the worst output
rate without any loss in the mesh. This is the shift argument in
(nl:diff), with the early interval absent, for all of N⁻¹ℤ.
-/

noncomputable section
set_option autoImplicit false
open Set
namespace GsqgSingular.FirstGraph

open Propagator WeightedStep Horizontal.Capped

variable {L k l C B D X : ℝ} {G : Grid}

theorem radius_le_quarter (hL : 2 ≤ L) : 1/L^40 ≤ 1/4 := by
  have h : 1 ≤ L := by linarith
  have h₂ : 4 ≤ L^2 := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num)
    (h₂.trans (pow_le_pow_right₀ h (by decide : 2 ≤ 40)))

/-- Both real resonant intervals are accounted for at once. -/
theorem shifted_not_resonant (hL : 2 ≤ L) (h : abs (|k|-1) ≤ 1/L^40)
    (he : |l-k| = 1) : ¬ abs (|l|-1) ≤ 1/L^40 := by
  intro h'
  have h₀ := abs_le.mp (h.trans (radius_le_quarter hL))
  have h₁ := abs_le.mp (h'.trans (radius_le_quarter hL))
  rcases le_total 0 k with hk | hk <;>
    rcases le_total 0 l with hl | hl <;>
    rcases le_total 0 (l-k) with hd | hd <;>
    first | rw [abs_of_nonneg hd] at he | rw [abs_of_nonpos hd] at he
  all_goals
    first | rw [abs_of_nonneg hk] at h₀ | rw [abs_of_nonpos hk] at h₀
    first | rw [abs_of_nonneg hl] at h₁ | rw [abs_of_nonpos hl] at h₁
    linarith

theorem rate_le (hL : 1 ≤ L) (k : ℝ) : energyRate L k ≤ 1/L := by
  have h := zero_lt_one.trans_le hL
  unfold energyRate
  split
  · exact le_rfl
  · exact one_div_le_one_div_of_le h
      (by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 17))

theorem rate_discount_shift (hL : 2 ≤ L) (he : |l-k| = 1) :
    energyRate L k ≤ 1/L * energyDiscount L l := by
  have h : 1 ≤ L := by linarith
  have h₀ := zero_lt_one.trans_le h
  unfold energyRate
  split
  next h' =>
    rw [energyDiscount, ite_eq_right (shifted_not_resonant hL h' he),mul_one]
  next =>
    calc
      _ ≤ 1/L^6 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ h (by decide : 6 ≤ 17))
      _ = 1/L * (1/L^5) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (discount_bounds h _).1 (by positivity)

theorem freq_add_nat (G : Grid) (i : ℤ) : G.freq (i+G.N) = G.freq i + 1 := by
  have he : G.freq G.N = 1 := by simpa using G.harmonic 1
  rw [G.freq_add,he]

theorem freq_sub_nat (G : Grid) (i : ℤ) : G.freq (i-G.N) = G.freq i - 1 := by
  have he : G.freq G.N = 1 := by simpa using G.harmonic 1
  rw [sub_eq_add_neg,G.freq_add,G.freq_neg,he,sub_eq_add_neg]

/-- A nonnegative input envelope weighted by ϖ can be used before
either translation. The constant is independent of the denominator. -/
theorem pair_le (hL : 2 ≤ L) {v z : ℤ → ℝ}
    (hv : ∀ i, 0 ≤ v i ∧ energyDiscount L (G.freq i) * v i ≤ z i) (i : ℤ) :
    energyRate L (G.freq i) * (v (i-G.N) + v (i+G.N)) ≤
      1/L * (z (i-G.N) + z (i+G.N)) := by
  have hp : 0 < L := by linarith
  have ha : |G.freq (i-G.N) - G.freq i| = 1 := by
    rw [freq_sub_nat,sub_right_comm,sub_self,zero_sub,abs_neg,abs_one]
  have hb : |G.freq (i+G.N) - G.freq i| = 1 := by
    rw [freq_add_nat,add_sub_cancel_left,abs_one]
  rw [mul_add,mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right (rate_discount_shift hL ha) (hv _).1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv _).2 (by positivity)
  · refine (mul_le_mul_of_nonneg_right (rate_discount_shift hL hb) (hv _).1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv _).2 (by positivity)

theorem hasSum_pair (G : Grid) {z : ℤ → ℝ} (hz : HasSum z X) :
    HasSum (fun i => z (i-G.N) + z (i+G.N)) (X+X) := by
  have hl : HasSum (fun i : ℤ => z (i-G.N)) X := by
    simp only [sub_eq_add_neg]
    exact
      (Equiv.addRight (-(G.N:ℤ))).hasSum_iff.mpr hz
  have hr : HasSum (fun i : ℤ => z (i+G.N)) X :=
    (Equiv.addRight (G.N:ℤ)).hasSum_iff.mpr hz
  exact hl.add hr

/-- The effective slope for the first strip. The two translated terms
have individual constant C, the remaining energy costs D and the jets B. -/
def slope (L C D B : ℝ) := (2*C+D)/L + 1/L^37 * B

theorem price_pair (hL : 2 ≤ L) (hC : 0 ≤ C)
    {M : ℕ} {v z g e : ℤ → ℝ} {A : ℤ → ℕ → ℝ}
    (hz : HasSum z X)
    (hv : ∀ i, 0 ≤ v i ∧ energyDiscount L (G.freq i) * v i ≤ z i)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ C * (v (i-G.N) + v (i+G.N)) + e i)
    (he : ∀ i, 0 ≤ e i) (hes : Summable e) (he' : (∑' i, e i) ≤ D * X)
    (hA : ∀ i, ∀ j ≤ M, 0 ≤ A i j)
    (hs : Summable fun i => ∑ j ∈ Finset.range (M+1), A i j)
    (hB : (∑' i, ∑ j ∈ Finset.range (M+1), A i j) ≤ B * X) :
    let p := fun i => price M L 1 0 (G.freq i) (g i) 0 (A i)
    Summable p ∧ (∑' i, p i) ≤ slope L C D B * X := by
  intro p
  have hp : 0 < L := by linarith
  have hl : 1 ≤ L := by linarith
  have hn (i : ℤ) : 0 ≤ p i :=
    price_nonneg hp zero_le_one le_rfl (hg i).1 le_rfl (hA i)
  have ha := ((((hasSum_pair G hz).mul_left (1/L)).mul_left C).add
    (hes.hasSum.mul_left (1/L))).add (hs.hasSum.mul_left (1/L^37))
  have hh (i : ℤ) :
      p i ≤ C * (1/L * (z (i-G.N) + z (i+G.N))) + 1/L * e i +
        1/L^37 * ∑ j ∈ Finset.range (M+1), A i j := by
    unfold p price
    rw [zero_mul,add_zero]
    apply add_le_add _ le_rfl
    refine (mul_le_mul_of_nonneg_left (hg i).2 (rate_nonneg hp _)).trans ?_
    rw [mul_add, mul_left_comm (energyRate L (G.freq i)) C]
    exact add_le_add (mul_le_mul_of_nonneg_left (pair_le hL hv i) hC)
      (mul_le_mul_of_nonneg_right (rate_le hl _) (he i))
  have hi := Summable.of_nonneg_of_le hn hh ha.summable
  refine ⟨hi,(hasSum_le hh hi.hasSum ha).trans ?_⟩
  refine (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 1/L)))
    (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 1/L^37))).trans ?_
  exact le_of_eq (by unfold slope; ring)

/-- At zero no shift is required. -/
theorem price_plain (G : Grid) (hL : 1 ≤ L)
    {M : ℕ} {g : ℤ → ℝ} {A : ℤ → ℕ → ℝ}
    (hg : ∀ i, 0 ≤ g i)
    (hA : ∀ i, ∀ j ≤ M, 0 ≤ A i j)
    (hs : Summable fun i => g i + ∑ j ∈ Finset.range (M+1), A i j)
    (hX : (∑' i, (g i + ∑ j ∈ Finset.range (M+1), A i j)) ≤ X) :
    let p := fun i => price M L 1 0 (G.freq i) (g i) 0 (A i)
    Summable p ∧ (∑' i, p i) ≤ X := by
  intro p
  have hp := zero_lt_one.trans_le hL
  have h : 1/L ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hL).trans_eq one_div_one
  have h' : 1/L^37 ≤ 1 := (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ hL)).trans_eq one_div_one
  have hn (i : ℤ) : 0 ≤ p i :=
    price_nonneg hp zero_le_one le_rfl (hg i) le_rfl (hA i)
  have hh (i : ℤ) : p i ≤ g i + ∑ j ∈ Finset.range (M+1), A i j := by
    unfold p price
    rw [zero_mul,add_zero]
    exact add_le_add (mul_le_of_le_one_left (hg i) ((rate_le hL _).trans h))
      (mul_le_of_le_one_left (Finset.sum_nonneg (fun j hj =>
        hA i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) h')
  have hi := Summable.of_nonneg_of_le hn hh hs
  exact ⟨hi,(hi.tsum_le_tsum hh hs).trans hX⟩

end GsqgSingular.FirstGraph
