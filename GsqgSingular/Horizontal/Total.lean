/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.VerticalSmooth
public import GsqgSingular.Horizontal.VerticalProduct

@[expose] public section

/-!
# Total-order Fourier coefficients on the two bands

The exponent of the horizontal weight drops by one at each vertical
derivative. All estimates hold at the zero frequency, including the atom
of mass one in the mixed convention.
-/

noncomputable section
open Set
namespace GsqgSingular.Horizontal
open VerticalJet

variable {E : Set ℝ} [CompactSpace E] {m n : ℕ} {ω ω' k l : ℝ}

/-- The frequency weight in the strip coordinates. -/
def P (ω k : ℝ) := 1 + ω * |k|

theorem one_le_P (hω : 0 ≤ ω) (k : ℝ) : 1 ≤ P ω k :=
  le_add_of_nonneg_right (mul_nonneg hω (abs_nonneg _))

theorem P_pos (hω : 0 ≤ ω) (k : ℝ) : 0 < P ω k :=
  zero_lt_one.trans_le (one_le_P hω k)

theorem P_nonneg (hω : 0 ≤ ω) (k : ℝ) : 0 ≤ P ω k := (P_pos hω k).le

@[simp] theorem P_zero (ω : ℝ) : P ω 0 = 1 := by simp [P]

theorem P_mono (h : ω ≤ ω') (k : ℝ) : P ω k ≤ P ω' k :=
  add_le_add_right (mul_le_mul_of_nonneg_right h (abs_nonneg _)) _

theorem P_le_mul (hω : 0 ≤ ω) (k l : ℝ) : P ω (k+l) ≤ P ω k * P ω l := by
  have ha := mul_le_mul_of_nonneg_left (abs_add_le k l) hω
  unfold P
  nlinarith only [ha, mul_nonneg (mul_nonneg hω (abs_nonneg k)) (mul_nonneg hω (abs_nonneg l))]

theorem P_le_add (hω : 0 ≤ ω) (k l : ℝ) : P ω (k+l) ≤ P ω k + P ω l := by
  unfold P
  linarith only [mul_le_mul_of_nonneg_left (abs_add_le k l) hω]

/-- The sum of the suprema of the actual vertical jet, with the
horizontal order remaining after each derivative. -/
def A (ω k : ℝ) (u : Jet E m) : ℝ :=
  ∑ i : Fin (m+1), P ω k ^ (m-i.val) * ‖coord E m i u‖

@[simp] theorem A_zero_freq (ω : ℝ) (u : Jet E m) : A ω 0 u = ‖u‖ := by
  rw [A, norm_eq_sum E m u]
  simp only [P_zero, one_pow, one_mul]

theorem norm_le_A (hω : 0 ≤ ω) (k : ℝ) (u : Jet E m) : ‖u‖ ≤ A ω k u := by
  rw [norm_eq_sum, A]
  exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (one_le_P hω _))

theorem A_nonneg (hω : 0 ≤ ω) (k : ℝ) (u : Jet E m) : 0 ≤ A ω k u :=
  (norm_nonneg _).trans (norm_le_A hω k u)

theorem A_le (hω : 0 ≤ ω) (k : ℝ) (u : Jet E m) : A ω k u ≤ P ω k ^ m * ‖u‖ := by
  rw [norm_eq_sum, Finset.mul_sum, A]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_P hω k) (Nat.sub_le _ _)) (norm_nonneg _)

theorem A_mono (hω : 0 ≤ ω) (h : ω ≤ ω') (k : ℝ) (u : Jet E m) : A ω k u ≤ A ω' k u :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (P_nonneg hω k) (P_mono h k) _) (norm_nonneg _)

theorem A_smul (c : ℂ) (ω k : ℝ) (u : Jet E m) : A ω k (c • u) = ‖c‖ * A ω k u := by
  simp only [A, map_smul, norm_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem A_add (hω : 0 ≤ ω) (k : ℝ) (u v : Jet E m) :
    A ω k (u+v) ≤ A ω k u + A ω k v := by
  rw [A, A, A, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (P_nonneg hω _) _)

theorem coord_le_A (hω : 0 ≤ ω) (k : ℝ) (u : Jet E m) (i : Fin (m+1)) :
    P ω k ^ (m-i.val) * ‖coord E m i u‖ ≤ A ω k u :=
  Finset.single_le_sum (f := fun j : Fin (m+1) => P ω k ^ (m-j.val) * ‖coord E m j u‖)
    (fun _ _ => mul_nonneg (pow_nonneg (P_nonneg hω _) _) (norm_nonneg _))
    (Finset.mem_univ i)

theorem component_le_A (hω : 0 ≤ ω) (k : ℝ) (u : Jet E m) {i h : ℕ} (hi : i + h ≤ m) :
    P ω k ^ h * ‖component E m i u‖ ≤ A ω k u := by
  rw [component_eq E m (by omega : i ≤ m)]
  refine le_trans ?_ (coord_le_A hω k u ⟨i, by omega⟩)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_P hω k)
    (show h ≤ m-i by omega)) (norm_nonneg _)

/-- Projection onto the j-th vertical derivative, retaining n derivatives
of it and reserving a further h horizontal powers. -/
theorem derivative_le_A (hω : 0 ≤ ω) (k : ℝ) (u : Jet E m) {j h : ℕ}
    (hj : j+n ≤ m) (ht : j+n+h ≤ m) :
    P ω k ^ h * A ω k (derivativeCLM E m hj u) ≤ A ω k u := by
  let w (i : Fin (m+1)) := P ω k ^ (m-i.val) * ‖coord E m i u‖
  rw [A, Finset.mul_sum]
  refine le_trans (b := ∑ i : Fin (n+1), w (shiftIndices m hj i)) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [coord_derivativeCLM, ← mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_P hω k) ?_) (norm_nonneg _)
    change h + (n-i.val) ≤ m-(j+i.val)
    omega
  · rw [← Finset.sum_map Finset.univ (shiftIndices m hj) w]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg (pow_nonneg (P_nonneg hω _) _) (norm_nonneg _))

/-- Multiplication on the actual jets. For each Leibniz term, both
inputs have enough room for the remaining horizontal order. -/
theorem weighted_leibniz (hω : 0 ≤ ω) (k l : ℝ) (u v : Jet E m) {n : ℕ} (hn : n ≤ m) :
    P ω (k+l) ^ (m-n) * ‖leibniz E m n u v‖ ≤ 2^n * A ω k u * A ω l v := by
  have he : (2 : ℝ)^n = ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) := by
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [he, Finset.sum_mul, Finset.sum_mul, leibniz]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (P_nonneg hω _) _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [norm_smul, Complex.norm_natCast, mul_left_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul (pow_le_pow_left₀ (P_nonneg hω _) (P_le_mul hω k l) _)
    (norm_mul_le _ _) (norm_nonneg _) (pow_nonneg (mul_nonneg (P_nonneg hω _)
      (P_nonneg hω _)) _)).trans ?_
  rw [mul_pow, mul_mul_mul_comm]
  exact mul_le_mul (component_le_A hω k u (by omega : j + (m-n) ≤ m))
    (component_le_A hω l v (by omega : n-j + (m-n) ≤ m))
    (mul_nonneg (pow_nonneg (P_nonneg hω _) _) (norm_nonneg _)) (A_nonneg hω _ _)

theorem A_prod (hω : 0 ≤ ω) (k l : ℝ) (u v : Jet E m) :
    A ω (k+l) (prodCLM E m u v) ≤ (2^(m+1)-1) * A ω k u * A ω l v := by
  have he : (2 : ℝ)^(m+1)-1 = ∑ i : Fin (m+1), (2 : ℝ)^i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ)^i), ← geom_sum_mul]
    norm_num
  rw [he, Finset.sum_mul, Finset.sum_mul, A]
  exact Finset.sum_le_sum fun i _ => weighted_leibniz hω k l u v (Nat.le_of_lt_succ i.isLt)

/-- Extend a derivative by zero to represent the coefficient in integrals.
Derivative identities are asserted on the closed bands only. -/
def value (j : ℕ) (u : Jet E m) : ℝ → ℂ := Compactness.rep (component E m j u)

theorem value_le (j : ℕ) (u : Jet E m) (y : ℝ) :
    ‖value j u y‖ ≤ ‖component E m j u‖ := by
  by_cases hy : y ∈ E
  · rw [value, Compactness.rep_of_mem _ hy]
    exact ContinuousMap.norm_coe_le_norm _ _
  · simp [value, Compactness.rep, hy]

theorem value_le_A (hω : 0 ≤ ω) (k : ℝ) (u : Jet E m) {i h : ℕ} (hi : i + h ≤ m) (y : ℝ) :
    P ω k ^ h * ‖value i u y‖ ≤ A ω k u :=
  (mul_le_mul_of_nonneg_left (value_le _ _ _) (pow_nonneg (P_nonneg hω _) _)).trans
    (component_le_A hω k u hi)

end GsqgSingular.Horizontal
