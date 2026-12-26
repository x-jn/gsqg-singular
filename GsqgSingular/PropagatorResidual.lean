module

public import GsqgSingular.PropagatorJoin

@[expose] public section

/-! # Passing from the pointwise graph residual to the jet inequalities

At a fixed time write N for the norm of the j-th derivative of the
source, J i for the i-th derivative of the solution and τ for its
energy norm. After removing the real multiplication phase, R denotes
the remaining speed of the selected jet at one point of E. The
constant C includes the upper bound for λ and the bounded late shear.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Finset

variable {M j i : ℕ} {k r N τ R B C D W A η β δ V w v I : ℝ}
    {J U b : ℕ → ℝ}

/-- The polynomial factor left over after j vertical derivatives. -/
def horizontal (M : ℕ) (k : ℝ) (j : ℕ) := (1 + |k|)^(M-j)

theorem horizontal_mono (M : ℕ) (k : ℝ) : Antitone (horizontal M k) :=
  fun _ _ hij => pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg k))
    (Nat.sub_le_sub_left hij M)

theorem horizontal_nonneg (M : ℕ) (k : ℝ) (j : ℕ) : 0 ≤ horizontal M k j := by
  unfold horizontal
  positivity

/-- The weaker horizontal weight at order j works at every lower order. -/
theorem lower_jet_transfer (M : ℕ) (k r : ℝ) (hτ : 0 ≤ τ)
    (hJ : ∀ i < j, 0 ≤ J i)
    (hv : Real.exp (r*k) * (1+|k|)^M * τ ≤ V)
    (hb : ∀ i < j, Real.exp (r*k) * horizontal M k i * J i ≤ b i) :
    Real.exp (r*k) * horizontal M k j * (τ + ∑ i ∈ range j, J i)
      ≤ V + ∑ i ∈ range j, b i := by
  rw [mul_add,mul_sum]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (horizontal_mono M k (Nat.zero_le j)) (Real.exp_pos _).le) hτ).trans hv
  · apply sum_le_sum
    intro i hi
    have hij := mem_range.mp hi
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (horizontal_mono M k hij.le) (Real.exp_pos _).le) (hJ i hij)).trans (hb i hij)

/-- The late weight ratios are applied at the integration time.
All the resulting terms have a common denominator. -/
theorem lower_jet_ratio (M : ℕ) (k r : ℝ)
    (hτ : 0 ≤ τ) (hJ : ∀ i < j, 0 ≤ J i) (hV : 0 ≤ V) (hU : ∀ i < j, 0 ≤ U i)
    (hv : Real.exp (r*k) * (1+|k|)^M * τ ≤ V * v)
    (hb : ∀ i < j, Real.exp (r*k) * horizontal M k i * J i ≤ U i * b i)
    (hrv : v ≤ η * w) (hrb : ∀ i < j, b i ≤ η * w) :
    Real.exp (r*k) * horizontal M k j * (τ + ∑ i ∈ range j, J i)
      ≤ η * (V + ∑ i ∈ range j, U i) * w := by
  have he : V * v ≤ V * (η*w) := mul_le_mul_of_nonneg_left hrv hV
  have hj (i : ℕ) (hi : i < j) :
      Real.exp (r*k) * horizontal M k i * J i ≤ U i * (η*w) :=
    (hb i hi).trans (mul_le_mul_of_nonneg_left (hrb i hi) (hU i hi))
  refine (lower_jet_transfer M k r hτ hJ (hv.trans he)
    (b := fun i => U i * (η*w)) hj).trans_eq ?_
  rw [← sum_mul]
  ring

/-- The early estimate uses the whole source sum in ev:source. -/
theorem early_source_single {N : ℕ → ℝ} (hj : j ≤ M) (hN : ∀ i ≤ M, 0 ≤ N i)
    (h : Real.exp (r*k) * (∑ i ∈ range (M+1), horizontal M k i * N i) ≤ D) :
    Real.exp (r*k) * horizontal M k j * N j ≤ D := by
  have hn (i : ℕ) (hi : i ∈ range (M+1)) := mul_nonneg (horizontal_nonneg M k i)
    (hN i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (single_le_sum hn
    (mem_range.mpr (Nat.lt_succ_of_le hj))) (Real.exp_pos _).le).trans h

private theorem scale_residual {Z L U : ℝ} (hw : 0 ≤ W) (hk : 0 ≤ k)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (h : R ≤ (C*Z + B * (N + A*L)) * k)
    (hn : W*N ≤ D) (hl : W*L ≤ U) :
    W*R ≤ (C * (W*Z) + B * (D + A*U)) * k := by
  calc
    _ ≤ W * ((C*Z + B * (N + A*L)) * k) := mul_le_mul_of_nonneg_left h hw
    _ = (C * (W*Z) + B * (W*N + A*(W*L))) * k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hn (mul_le_mul_of_nonneg_left hl hA)) hB)) hk

/-- Input for the induction in ev:earlyjet. One can take
I ≥ ωₑ a_I + 2 ωₑ fᵛ and then increase I to cover the initial graph. -/
theorem early_residual (M : ℕ) (hk : 0 ≤ k) (hB : 0 ≤ B)
    (hτ : 0 ≤ τ) (hJ : ∀ i < j, 0 ≤ J i)
    (hv : Real.exp (r*k) * (1+|k|)^M * τ ≤ V)
    (hn : Real.exp (r*k) * horizontal M k j * N ≤ D)
    (hi : D + V ≤ I)
    (h : R ≤ (C * J j + B * (N + (τ + ∑ i ∈ range j, J i))) * k) :
    Real.exp (r*k) * horizontal M k j * R ≤
      (C * (Real.exp (r*k) * horizontal M k j * J j) +
        B * (I + ∑ i ∈ range j, Real.exp (r*k) * horizontal M k i * J i)) * k := by
  have hl := lower_jet_transfer M k r hτ hJ hv
    (b := fun i => Real.exp (r*k) * horizontal M k i * J i) (fun _ _ => le_rfl)
  have h' := scale_residual (C := C) (Z := J j) (R := R)
    (mul_nonneg (Real.exp_pos _).le (horizontal_nonneg M k j))
    hk hB zero_le_one (by simpa only [one_mul] using h) hn hl
  rw [one_mul,← add_assoc D] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hB)) hk)

/-- Input for ev:lj on either late interval. For j = 0 the sum is
empty and the energy term supplies the entire lower-order contribution. -/
theorem late_residual (M : ℕ) (hk : 0 ≤ k) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hτ : 0 ≤ τ) (hJ : ∀ i < j, 0 ≤ J i) (hV : 0 ≤ V) (hU : ∀ i < j, 0 ≤ U i)
    (hv : Real.exp (r*k) * (1+|k|)^M * τ ≤ V * v)
    (hb : ∀ i < j, Real.exp (r*k) * horizontal M k i * J i ≤ U i * b i)
    (hrv : v ≤ η * w) (hrb : ∀ i < j, b i ≤ η * w)
    (hn : Real.exp (r*k) * horizontal M k j * N ≤ D * w)
    (h : R ≤ (C * δ^β * J j + C * (N + δ^(β-1) * (τ + ∑ i ∈ range j, J i))) * k) :
    Real.exp (r*k) * horizontal M k j * R ≤
      (C * δ^β * (Real.exp (r*k) * horizontal M k j * J j) +
        C * (D + δ^(β-1) * η * (V + ∑ i ∈ range j, U i)) * w) * k := by
  have hl := lower_jet_ratio M k r hτ hJ hV hU hv hb hrv hrb
  refine (scale_residual (mul_nonneg (Real.exp_pos _).le (horizontal_nonneg M k j))
    hk hC (by positivity : 0 ≤ δ^(β-1)) h hn hl).trans_eq ?_
  ring

end GsqgSingular.Propagator
