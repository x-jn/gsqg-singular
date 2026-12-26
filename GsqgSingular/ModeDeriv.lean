module

public import GsqgSingular.GalerkinDefs
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Time differentiation of the singular bilinear convolution

On rapidly decreasing sequences the operator costs at most one spatial
weight in each factor for α ≤ 2. This module uses absolute convergence for
the spatial sums and dominated convergence of difference quotients for the
time derivative, also at the closed time faces.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace GsqgSingular.Galerkin
open Decay

variable {α S : ℝ} {a b da db : Orbit}

/-- Four extra powers of the elementary lattice weight give a summable
majorant, uniformly on the time slab. -/
theorem Rapid.uniformSeries (hr : Rapid S a) : UniformSeries S a := by
  intro m
  obtain ⟨C, hC⟩ := hr (m + 4)
  refine ⟨_, summable_plane.mul_left C, fun k t ht => ?_⟩
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (weight_pos k) _)]
  calc
    _ = weight k ^ (m + 4) * ‖a t k‖ := by rw [pow_add]; ring
    _ ≤ C := hC t ht k

theorem Rapid.moments (hr : Rapid S a) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Synthesis.Moments (a t) := by
  intro m
  obtain ⟨B, hB, hb⟩ := hr.uniformSeries m
  exact hB.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (weight_pos k).le _) (norm_nonneg _))
    (fun k => hb k t ht)

theorem Rapid.add (ha : Rapid S a) (hb : Rapid S b) :
    Rapid S (fun t k => a t k + b t k) := by
  intro m
  obtain ⟨A, hA⟩ := ha m
  obtain ⟨B, hB⟩ := hb m
  refine ⟨A + B, fun t ht k => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (weight_pos k).le m)).trans ?_
  rw [mul_add]
  exact add_le_add (hA t ht k) (hB t ht k)

private theorem weight_submult (p q : Mode) : weight (p + q) ≤ weight p * weight q := by
  simp only [weight, Prod.fst_add, Prod.snd_add, Int.cast_add]
  linarith only [abs_add_le (p.1 : ℝ) q.1, abs_add_le (p.2 : ℝ) q.2,
    mul_nonneg (add_nonneg (abs_nonneg (p.1 : ℝ)) (abs_nonneg (p.2 : ℝ)))
      (add_nonneg (abs_nonneg (q.1 : ℝ)) (abs_nonneg (q.2 : ℝ)))]

private theorem wedge_weight (p q : Mode) : |wedge p q| ≤ weight p * weight q := by
  unfold wedge
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hx : |(q.1 : ℝ)| ≤ weight q := by
    unfold weight
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hy : |(q.2 : ℝ)| ≤ weight q := le_add_of_nonneg_left (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold weight; linarith) (weight_pos q).le

/-- An absolute, non-cyclic estimate for an individual interaction. -/
theorem rhsTerm_bound (hu : α ≤ 2) (m : ℕ) (a b : Coeff) (p q : Mode) :
    weight (p + q) ^ m * ‖rhsTerm α a b p q‖ ≤
      weight p ^ (m + 1) * ‖a p‖ * (weight q ^ (m + 1) * ‖b q‖) := by
  have hs : |wedge p q| * |symbol α p| ≤ weight p * weight q :=
    (mul_le_of_le_one_right (abs_nonneg _) (Synthesis.symbol_bound _ hu _)).trans
      (wedge_weight _ _)
  simp only [rhsTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (weight p * weight q) ^ m * (weight p * weight q * ‖a p‖ * ‖b q‖) := by
      exact mul_le_mul (pow_le_pow_left₀ (weight_pos _).le (weight_submult _ _) m)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
          (norm_nonneg _)) (by positivity)
        (pow_nonneg (mul_nonneg (weight_pos p).le (weight_pos q).le) _)
    _ = _ := by rw [mul_pow, pow_succ, pow_succ]; ring

/-- The summable majorant here is independent of the output frequency. -/
theorem Rapid.rhs_majorant (ha : Rapid S a) (hb : Rapid S b) (hu : α ≤ 2) (m : ℕ) :
    ∃ B : Mode → ℝ, Summable B ∧ ∀ t ∈ Icc 0 S, ∀ k p : Mode,
      weight k ^ m * ‖rhsTerm α (a t) (b t) p (k - p)‖ ≤ B p := by
  obtain ⟨A, hA, ha'⟩ := ha.uniformSeries (m + 1)
  obtain ⟨C, hc⟩ := hb (m + 1)
  refine ⟨_, hA.mul_right C, fun t ht k p => ?_⟩
  have h₁ := ha' p t ht
  have h₂ := hc t ht (k - p)
  have hA₀ := (mul_nonneg (pow_nonneg (weight_pos p).le _) (norm_nonneg _)).trans h₁
  have h := rhsTerm_bound hu m (a t) (b t) p (k - p)
  rw [add_sub_cancel] at h
  exact h.trans (mul_le_mul h₁ h₂
    (mul_nonneg (pow_nonneg (weight_pos _).le _) (norm_nonneg _)) hA₀)

theorem Rapid.rhs_majorant_zero (ha : Rapid S a) (hb : Rapid S b) (hu : α ≤ 2) :
    ∃ B : Mode → ℝ, Summable B ∧ ∀ t ∈ Icc 0 S, ∀ k p : Mode,
      ‖rhsTerm α (a t) (b t) p (k - p)‖ ≤ B p := by
  simpa only [pow_zero, one_mul] using ha.rhs_majorant hb hu 0

theorem Rapid.rhs_summable (ha : Rapid S a) (hb : Rapid S b) (hu : α ≤ 2)
    {t : ℝ} (ht : t ∈ Icc 0 S) (k : Mode) :
    Summable fun p => ‖rhsTerm α (a t) (b t) p (k - p)‖ := by
  obtain ⟨B, hB, hb⟩ := ha.rhs_majorant_zero hb hu
  exact hB.of_nonneg_of_le (fun _ => norm_nonneg _) (hb t ht k)

/-- Closure under the bilinear operation in the coefficient equation. -/
theorem Rapid.bilinear (ha : Rapid S a) (hb : Rapid S b) (hu : α ≤ 2) :
    Rapid S (fun t => rhs α (a t) (b t)) := by
  intro m
  obtain ⟨B, hB, h⟩ := ha.rhs_majorant hb hu m
  refine ⟨∑' p, B p, fun t ht k => ?_⟩
  have hs := ha.rhs_summable hb hu ht k
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs)
    (pow_nonneg (weight_pos k).le m)).trans ?_
  rw [← tsum_mul_left]
  exact (hs.mul_left _).tsum_le_tsum (h t ht k) hB

/-- Difference quotients of a series on a closed interval. A summable
derivative bound dominates all slopes between two points of that interval. -/
private theorem deriv_tsum_closed {F D : ℝ → Mode → ℂ} {B : Mode → ℝ}
    (hF : ∀ t ∈ Icc 0 S, Summable (F t))
    (hD : ∀ p t, t ∈ Icc 0 S → HasDerivWithinAt (fun r => F r p) (D t p) (Icc 0 S) t)
    (hB : Summable B) (hb : ∀ p t, t ∈ Icc 0 S → ‖D t p‖ ≤ B p)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => ∑' p, F r p) (∑' p, D t p) (Icc 0 S) t := by
  let L := 𝓝[Icc 0 S \ {t}] t
  have ev : ∀ᶠ r in L, r ∈ Icc 0 S ∧ r ≠ t := eventually_mem_nhdsWithin
  have hsl : Tendsto (fun r => ∑' p, slope (fun s => F s p) t r) L (𝓝 (∑' p, D t p)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun r p => slope (fun s => F s p) t r) hB
      (fun p => hasDerivWithinAt_iff_tendsto_slope.mp (hD p t ht)) ?_
    filter_upwards [ev] with r hr
    intro p
    have hsub := (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hD p) (hb p) ht hr.1
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr hr.2)), mul_comm]
    exact hsub
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply hsl.congr'
  filter_upwards [ev] with r hr
  simp only [slope_def_module]
  rw [((hF r hr.1).sub (hF t ht)).tsum_const_smul, (hF r hr.1).tsum_sub (hF t ht)]

/-- Coordinatewise derivative on all of the closed interval. -/
def ModeDeriv (S : ℝ) (a da : Orbit) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ k, HasDerivWithinAt (fun r => a r k) (da t k) (Icc 0 S) t

theorem ModeDeriv.add (ha : ModeDeriv S a da) (hb : ModeDeriv S b db) :
    ModeDeriv S (fun t k => a t k + b t k) (fun t k => da t k + db t k) :=
  fun t ht k => (ha t ht k).add (hb t ht k)

/-- Leibniz rule without taking a time derivative outside the interval. -/
theorem ModeDeriv.bilinear (ha : ModeDeriv S a da) (hb : ModeDeriv S b db)
    (ra : Rapid S a) (rb : Rapid S b) (rda : Rapid S da) (rdb : Rapid S db) (hu : α ≤ 2) :
    ModeDeriv S (fun t => rhs α (a t) (b t))
      (fun t k => rhs α (da t) (b t) k + rhs α (a t) (db t) k) := by
  intro t ht k
  obtain ⟨A, hA, ha'⟩ := rda.rhs_majorant_zero rb hu
  obtain ⟨B, hB, hb'⟩ := ra.rhs_majorant_zero rdb hu
  dsimp only [rhs]
  rw [← (rda.rhs_summable rb hu ht k).of_norm.tsum_add (ra.rhs_summable rdb hu ht k).of_norm]
  refine deriv_tsum_closed
    (F := fun s p => rhsTerm α (a s) (b s) p (k - p))
    (D := fun s p => rhsTerm α (da s) (b s) p (k - p) +
      rhsTerm α (a s) (db s) p (k - p))
    (fun _ hs => (ra.rhs_summable rb hu hs k).of_norm) ?_ (hA.add hB) ?_ ht
  · intro p s hs
    exact ((ha s hs p).const_mul ((wedge p (k - p) : ℂ) * (symbol α p : ℂ))).mul
      (hb s hs (k - p))
  · intro p s hs
    exact (norm_add_le _ _).trans (add_le_add (ha' s hs k p) (hb' s hs k p))

end GsqgSingular.Galerkin
