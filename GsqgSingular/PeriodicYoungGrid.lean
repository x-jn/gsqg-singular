/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungMode

@[expose] public section

/-!
# The weighted cost of the entire fractional lattice

The horizontal label is j/N for every integer j. The exact mass of
the exponential majorant counts the zero harmonic once.
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.PeriodicYoung

variable {l a δ : ℝ} {N : ℕ}

def reserve (δ : ℝ) (j : ℤ) := exp (|(j:ℝ)| * (-(δ/32)))

def weight (m N : ℕ) (l : ℝ) (j : ℤ) :=
  (1+|(j:ℝ)/N|)^m * exp (l/16 * |(j:ℝ)/N|)

def cost (a : ℝ) (m : ℕ) := (m.factorial:ℝ) * exp (a/32) / (a/32)^m

theorem cost_pos (ha : 0 < a) (m : ℕ) : 0 < cost a m := by
  unfold cost
  positivity

theorem reserve_sum (hδ : 0 < δ) :
    HasSum (reserve δ) ((1-exp (-(δ/32)))⁻¹ + (1-exp (-(δ/32)))⁻¹ - 1) := by
  have h : exp (-(δ/32)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hg := hasSum_geometric_of_lt_one (exp_pos _).le h
  have h₁ : HasSum (fun n : ℕ => reserve δ n) ((1-exp (-(δ/32)))⁻¹) := by
    simpa [reserve,← exp_natCast_mul] using hg
  have h₂ : HasSum (fun n : ℕ => reserve δ (-n)) ((1-exp (-(δ/32)))⁻¹) := by
    simpa [reserve,← exp_natCast_mul] using hg
  have he : reserve δ 0 = 1 := by simp [reserve]
  simpa only [he] using HasSum.of_nat_of_neg (f:=reserve δ) h₁ h₂

theorem reserve_le (hδ : 0 < δ) (hd : δ ≤ 1) : (∑' j, reserve δ j) ≤ 66 / δ := by
  rw [(reserve_sum hδ).tsum_eq]
  have hp : 0 < 1-exp (-(δ/32)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have he : (1-exp (-(δ/32)))⁻¹ ≤ 33/δ := by
    rw [inv_le_iff_one_le_mul₀ hp,exp_neg]
    have h := add_one_le_exp (δ/32)
    have hu : 0 < exp (δ/32) := exp_pos _
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (one_le_exp (by linarith : 0 ≤ δ/32)))]
  rw [show (66:ℝ)/δ = 33/δ + 33/δ by ring]
  linarith

theorem cost_le (ha : 0 < a) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1+x)^m ≤ cost a m * exp (a/32*x) := by
  have h := pow_div_factorial_le_exp _ (by positivity : 0 ≤ a/32*(1+x)) m
  rw [mul_pow,mul_add,mul_one,exp_add,div_le_iff₀ (by positivity)] at h
  rw [cost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  convert h using 1 <;> ring

theorem weighted_decay (ha : 0 < a) (hl : a ≤ l) (hn : 0 < N)
    (he : δ * N = l) (m : ℕ) (j : ℤ) :
    weight m N l j * decay δ j ≤ cost a m * reserve δ j := by
  have hN : (N:ℝ) ≠ 0 := by positivity
  have hx : l * |(j:ℝ)/N| = δ*|(j:ℝ)| := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),← he]
    field_simp
  rw [weight,decay,reserve,mul_assoc,← exp_add]
  refine (mul_le_mul_of_nonneg_right (cost_le ha m (abs_nonneg _)) (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (cost_pos ha m).le
  apply exp_le_exp.mpr
  linarith only [hx,mul_le_mul_of_nonneg_right hl (abs_nonneg ((j:ℝ)/N))]

theorem grid_cost (ha : 0 < a) (hl : a ≤ l) (hn : 0 < N)
    (he : δ * N = l) (hδ : 0 < δ) (hd : δ ≤ 1) (m : ℕ) :
    Summable (fun j => weight m N l j * decay δ j) ∧
      (∑' j, weight m N l j * decay δ j) ≤ cost a m * (66 / δ) := by
  have hs := (reserve_sum hδ).summable.mul_left (cost a m)
  have ht := weighted_decay ha hl hn he m
  have hu : Summable (fun j => weight m N l j * decay δ j) :=
    hs.of_nonneg_of_le (fun _ => by unfold weight decay; positivity) ht
  refine ⟨hu,(hu.tsum_le_tsum ht hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (reserve_le hδ hd) (cost_pos ha m).le

end GsqgSingular.PeriodicYoung
