/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetGeometry
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Lattice estimates for the exterior field

The estimate for each half of the discarded spectrum is uniform in
its mesh. A first difference of a reciprocal replaces an integral
comparison, including the first sampling point. The low modes have
a separate harmonic estimate, with the zero mode kept explicitly.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes Finset

theorem filtered_mode {x ξ a : ℝ} {b N : ℕ}
    (hξ : 0 < ξ) (h₁ : ξ ≤ 1) (hx : ξ ≤ x) (ha : 0 ≤ a)
    (haξ : a ≤ exp (-2)*ξ) (hN : b+2 ≤ N) :
    (1+x)^b * (a/x)^N ≤ 2^b * exp (-2*(N:ℝ)) * (ξ/x)^2 := by
  have hx₀ := hξ.trans_le hx
  have hp : 0 < ξ/x := div_pos hξ hx₀
  have hp₁ : ξ/x ≤ 1 := (div_le_one hx₀).mpr hx
  have h₀ : (1+x)*(ξ/x) ≤ 2 := by
    rw [add_mul, one_mul, mul_div_cancel₀ _ hx₀.ne']
    linarith
  have hc : a/x ≤ exp (-2)*(ξ/x) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right haξ hx₀.le
  calc
    _ ≤ (1+x)^b * (exp (-2)*(ξ/x))^N := by gcongr
    _ = exp (-2*(N:ℝ)) * ((1+x)^b * (ξ/x)^N) := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (N:ℝ)]; ring
    _ ≤ exp (-2*(N:ℝ)) * ((1+x)^b * (ξ/x)^(b+2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hp.le hp₁ hN) (by positivity)) (by positivity)
    _ = exp (-2*(N:ℝ)) * (((1+x)*(ξ/x))^b * (ξ/x)^2) := by
      rw [pow_add,mul_pow]; ring
    _ ≤ exp (-2*(N:ℝ)) * (2^b * (ξ/x)^2) := by gcongr
    _ = _ := by ring

theorem mesh_series {x₀ h ξ : ℝ} (hξ : 0 < ξ) (hh : 0 < h)
    (hhξ : h ≤ ξ) (hx₀ : ξ ≤ x₀) :
    Summable (fun n : ℕ => h * (ξ/(x₀+n*h))^2) ∧
      ∑' n : ℕ, h * (ξ/(x₀+n*h))^2 ≤ 2*ξ := by
  let U (n : ℕ) := ξ/(x₀+n*h)
  have hpos := hξ.trans_le hx₀
  have hstep (n : ℕ) :
      h * (ξ/(x₀+n*h))^2 ≤ 2*ξ * (U n - U (n+1)) := by
    have hx : h ≤ x₀+n*h := (hhξ.trans hx₀).trans (le_add_of_nonneg_right (by positivity))
    have hp := hh.trans_le hx
    dsimp only [U]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    field_simp
    nlinarith
  have hs (N : ℕ) : ∑ n ∈ range N, h * (ξ/(x₀+n*h))^2 ≤ 2*ξ := by
    calc
      _ ≤ ∑ n ∈ range N, 2*ξ * (U n - U (n+1)) := sum_le_sum fun n _ => hstep n
      _ = 2*ξ*(U 0 - U N) := by rw [← mul_sum, sum_range_sub']
      _ ≤ _ := by
        have hu : U 0 ≤ 1 := by simpa [U] using (div_le_one hpos).mpr hx₀
        have hn : 0 ≤ U N := by unfold U; positivity
        exact mul_le_of_le_one_right (by positivity) (by linarith)
  exact ⟨summable_of_sum_range_le (fun _ => by positivity) hs,
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) hs⟩

def latticeTail (ξ h a : ℝ) (b N n : ℕ) : ℝ :=
  let x := (⌈ξ/h⌉₊ : ℝ)*h + n*h
  h * ((1+x)^b * (a/x)^N)

/-- Tail on one ray, starting at the actual first lattice point.
The two rays cost twice the right hand side. -/
theorem lattice_tail {ξ h a : ℝ} {b N : ℕ} (hξ : 0 < ξ) (h₁ : ξ ≤ 1)
    (hh : 0 < h) (hhξ : h ≤ ξ) (ha : 0 ≤ a) (haξ : a ≤ exp (-2)*ξ)
    (hN : b+2 ≤ N) :
    Summable (latticeTail ξ h a b N) ∧
    ∑' n, latticeTail ξ h a b N n ≤ 2^b * exp (-2*(N:ℝ)) * (2*ξ) := by
  let x₀ := (⌈ξ/h⌉₊ : ℝ)*h
  have hx : ξ ≤ x₀ := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hp := hξ.trans_le hx
  obtain ⟨hs,hv⟩ := mesh_series hξ hh hhξ hx
  let C := 2^b * exp (-2*(N:ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  have hmaj (n : ℕ) : latticeTail ξ h a b N n ≤ C * (h * (ξ/(x₀+n*h))^2) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (filtered_mode hξ h₁
      (hx.trans (le_add_of_nonneg_right (by positivity))) ha haξ hN) hh.le
  have hn (n : ℕ) : 0 ≤ latticeTail ξ h a b N n := by unfold latticeTail; positivity
  have hm := hs.mul_left C
  have ht := Summable.of_nonneg_of_le hn hmaj hm
  refine ⟨ht, (ht.tsum_le_tsum hmaj hm).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hv hC

/-- Harmonic costs after taking the supremum over time. The independent
zero coefficient costs one mesh step. -/
theorem low_lattice {ξ h : ℝ} {F : ℕ → ℝ} (hξ : 0 ≤ ξ) (h₀ : F 0 ≤ h)
    (hf : ∀ n : ℕ, 1 ≤ n → F n ≤ 4*ξ * (n:ℝ)⁻¹) (K : ℕ) :
    F 0 + ∑ n ∈ Icc 1 K, F n ≤ h + 4*ξ * (1 + log K) := by
  refine add_le_add h₀ ?_
  have hh := harmonic_le_one_add_log K
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  calc
    _ ≤ ∑ n ∈ Icc 1 K, 4*ξ * (n:ℝ)⁻¹ := sum_le_sum fun n hn => hf n (mem_Icc.mp hn).1
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem mode_mesh {B ξ lam : ℝ} {n : ℕ} (_hB : 0 < B) (hn : 1 ≤ n)
    (hsupport : lam * ((n:ℝ)/B) ≤ 2*ξ) :
    lam / B ≤ 2*ξ * (n:ℝ)⁻¹ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  rw [← div_eq_mul_inv, le_div_iff₀ hp, div_mul_eq_mul_div, mul_div_assoc]
  exact hsupport
end GsqgSingular.PacketBudget
