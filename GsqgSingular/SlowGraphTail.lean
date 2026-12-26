/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphFourier

@[expose] public section

/-!
# Uniform lattice tails for paths and their Picard iterates

The counting measure is unnormalized. Its exponential sum may depend on
the chosen fixed grid. The estimates below are used only for convergence
at fixed scales.
-/

noncomputable section
open Set Filter
open scoped ENNReal
namespace GsqgSingular.SlowGraph
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T r : ℝ} {G : Grid} {C : Clock T} {m : ℕ}
    {E : Set ℝ} [CompactSpace E] {U : Weights (Time T)}

def tail (G : Grid) (r : ℝ) (j : ℤ) := Real.exp (-|G.freq j|) * r

theorem tail_nonneg (hr : 0 ≤ r) (j : ℤ) : 0 ≤ tail G r j :=
  mul_nonneg (Real.exp_pos _).le hr

theorem tail_summable (G : Grid) (r : ℝ) : Summable (tail G r) := by
  have hG : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  have hs : Summable (fun j : ℕ => Real.exp (-|G.freq j|)) := by
    have hg := summable_geometric_of_lt_one (Real.exp_pos (-(G.N:ℝ)⁻¹)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hG)))
    refine hg.congr fun j => ?_
    rw [← Real.exp_natCast_mul, Grid.freq,Int.cast_natCast,abs_of_nonneg (by positivity),
      div_eq_mul_inv,mul_neg]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [tail,Grid.freq_neg,abs_neg] using hs.mul_right r

theorem single_le (u : Space G ∞ U E m) (j : ℤ) :
    weight U ∞ (G.freq j) (coeff u j) ≤ ‖u‖ :=
  ((hasSum_weight u).summable.le_tsum j (fun _ _ => weight_nonneg _ _ _ _)).trans
    (hasSum_weight u).tsum_eq.le

theorem single_norm (hw : ∀ t, U.w t = 1) (u : Space G ∞ U E m) (j : ℤ) :
    ‖coeff u j‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
  refine (norm_coeff u j t).trans ?_
  rw [hw,one_mul]
  exact single_le u j

theorem weighted_tail {R : ℝ} {p : ℕ} (h : C.Reserve (R+1) p)
    {u : C.Paths G E m} (hu : ‖u‖ ≤ r) (j : ℤ) (t : Time T) :
    Real.exp (R * |G.freq j|) * P (C.scale t) (G.freq j)^p * ‖coeff u j t‖ ≤
      tail G r j := by
  have he := (C.moment_le h (G.freq j) (coeff u j) t).trans ((single_le u j).trans hu)
  unfold tail
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add,
    show -|G.freq j| + (R+1)*|G.freq j| = R*|G.freq j| by ring]

theorem moving_tail (h : C.Reserve 1 m) {u : C.Paths G E m} (hu : ‖u‖ ≤ r)
    (j : ℤ) (t : Time T) :
    A (C.scale t) (G.freq j) (coeff u j t) ≤ tail G r j := by
  have he := weighted_tail (R := 0) (p := m) (by simpa only [zero_add] using h) hu j t
  rw [zero_mul,Real.exp_zero,one_mul] at he
  exact (A_le (C.pos t).le _ _).trans he

theorem floor_tail (h : C.Reserve 1 m) {u : C.Paths G E m} (hu : ‖u‖ ≤ r)
    (j : ℤ) (t : Time T) :
    A (C.weights.ω t) (G.freq j) (coeff u j t) ≤ tail G r j :=
  (A_mono (C.floor_pos t).le (C.floor_le t) _ _).trans (moving_tail h hu j t)

end GsqgSingular.SlowGraph
