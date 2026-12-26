module

public import GsqgSingular.PropagatorJet
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-! # An explicit cutoff for the singular range

For β = 2 − α and d₀ = ⌈4 + 2/β⌉, take δ = μ^(d₀−1).
Then the worst permitted radius loss L^61 leaves at least
nineteen spare powers of L. The lower-order factor δ^(β−1)
is compensated exactly by the prescribed ratio μ^d₀.
-/

noncomputable section
namespace GsqgSingular.Propagator

variable {α β L R C : ℝ} {d : ℕ}

theorem cutoff_exponent (hβ : 0 < β) (hd : 4 + 2 / β ≤ (d : ℝ)) :
    1 ≤ d ∧ 80 ≤ ((40:ℕ) : ℝ) * (((d-1:ℕ) : ℝ) * β) := by
  have hd₀ : 1 ≤ (d:ℝ) := by linarith [show 0 < 2 / β by positivity]
  have hd' : 1 ≤ d := by exact_mod_cast hd₀
  refine ⟨hd',?_⟩
  have h := mul_le_mul_of_nonneg_right hd hβ.le
  rw [add_mul,div_mul_cancel₀ _ hβ.ne'] at h
  rw [Nat.cast_sub hd',Nat.cast_one]
  norm_num
  linarith

theorem cutoff_power (hβ : 0 < β) (hL : 1 ≤ L) (hd : 4 + 2 / β ≤ (d : ℝ)) :
    ((1/L^40)^(d-1))^β ≤ 1 / L^80 := by
  have hL₀ := zero_lt_one.trans_le hL
  have hp := (cutoff_exponent hβ hd).2
  rw [one_div,inv_pow,Real.inv_rpow (by positivity),← one_div]
  apply one_div_le_one_div_of_le (pow_pos hL₀ _)
  rw [← Real.rpow_natCast_mul (pow_pos hL₀ 40).le,← Real.rpow_natCast_mul hL₀.le,
    ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hL
  simpa only [Nat.cast_ofNat] using hp

/-- This package supplies δ, the weight ratio, and the smallness
hypothesis of ev_lj_window, uniformly up to P = L^20. -/
theorem ev_lj_cutoff (ha : 1 < α) (ha' : α < 2) (hL : 1 ≤ L)
    (hl : 4*C ≤ L) (hR : 0 ≤ R) (hr : R ≤ C * L^61) :
    let β := 2 - α
    let d := ⌈4 + 2 / β⌉₊
    let μ := 1 / L^40
    let δ := μ^(d-1)
    0 < β ∧ β < 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ μ^d = μ * δ ∧ R * δ^β ≤ 1/4 := by
  let β := 2 - α
  let d := ⌈4 + 2 / β⌉₊
  let μ := 1 / L^40
  have hβ : 0 < β := sub_pos.mpr ha'
  have hd : 4 + 2 / β ≤ (d : ℝ) := Nat.le_ceil _
  have hd₁ := (cutoff_exponent hβ hd).1
  have hL₀ := zero_lt_one.trans_le hL
  have hμ : 0 < μ := by unfold μ; positivity
  have hμ₁ : μ ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)
    |>.trans_eq one_div_one
  refine ⟨hβ,by linarith only [ha],pow_pos hμ _,pow_le_one₀ hμ.le hμ₁,?_,?_⟩
  · exact (congrArg (fun n => μ^n) (Nat.sub_add_cancel hd₁).symm).trans (pow_succ' μ (d-1))
  · calc
      _ ≤ C * L^61 * (1 / L^80) :=
        mul_le_mul hr (cutoff_power hβ hL hd) (by positivity) (hR.trans hr)
      _ = C / L^19 := by field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ (pow_pos hL₀ _) (by norm_num : (0:ℝ) < 4),one_mul,mul_comm]
        exact hl.trans (by simpa only [pow_one] using
          pow_le_pow_right₀ hL (by decide : 1 ≤ 19))

end GsqgSingular.Propagator
