/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SharpTriad
public import GsqgSingular.ActualBound

@[expose] public section

/-!
# Summing the sharp cubic estimate

The permutation argument follows TriadBound and RateSum. The two
larger weights are separated only after applying the angular estimate.
-/

noncomputable section
namespace GsqgSingular
namespace Cubic
open Triad

theorem least_first {α : ℝ} (hα : 1 < α) (hu : α ≤ 2)
    {p q r : Mode} (h : p + q + r = 0) (hpq : freq p ≤ freq q) (hpr : freq p ≤ freq r) :
    |cycle α 3 p q r| ≤
      3 * (freq p ^ α * Real.sqrt (hsWeight 3 q) * Real.sqrt (hsWeight 3 r)) := by
  have aux (q r : Mode) (he : p + q + r = 0) (h₁ : freq p ≤ freq q) (h₂ : freq q ≤ freq r) :
      |cycle α 3 p q r| ≤
        3 * (freq p ^ α * Real.sqrt (hsWeight 3 q) * Real.sqrt (hsWeight 3 r)) := by
    exact sorted hα hu he h₁ h₂
  rcases le_total (freq q) (freq r) with hqr | hrq
  · exact aux q r h hpq hqr
  · have he : q + p + r = 0 := by rwa [add_comm q p]
    have he' : p + r + q = 0 := by rwa [add_right_comm]
    rw [cycle_swap, cycle_rot α 3 he]
    exact (aux r q he' hpr hrq).trans_eq (by ring)

/-- Symmetric coefficient bound without a choice of ordering. -/
theorem cycle_bound {α : ℝ} (hα : 1 < α) (hu : α ≤ 2)
    {p q r : Mode} (h : p + q + r = 0) :
    |cycle α 3 p q r| ≤ 3 *
      (freq p ^ α * Real.sqrt (hsWeight 3 q) * Real.sqrt (hsWeight 3 r) +
       freq q ^ α * Real.sqrt (hsWeight 3 r) * Real.sqrt (hsWeight 3 p) +
       freq r ^ α * Real.sqrt (hsWeight 3 p) * Real.sqrt (hsWeight 3 q)) := by
  have h' : q + r + p = 0 := by rwa [add_comm _ p, ← add_assoc]
  have h'' : r + p + q = 0 := by rwa [add_assoc, add_comm r]
  have hnonneg (a b c : Mode) :
      0 ≤ freq a ^ α * Real.sqrt (hsWeight 3 b) * Real.sqrt (hsWeight 3 c) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (freq_nonneg a) α)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hp := hnonneg p q r
  have hq := hnonneg q r p
  have hr := hnonneg r p q
  have hh : 0 ≤ (3 : ℝ) := by positivity
  have cases : (freq p ≤ freq q ∧ freq p ≤ freq r) ∨
      (freq q ≤ freq r ∧ freq q ≤ freq p) ∨ (freq r ≤ freq p ∧ freq r ≤ freq q) := by
    rcases le_total (freq p) (freq q) with hpq | hqp
    · rcases le_total (freq p) (freq r) with hpr | hrp
      · exact .inl ⟨hpq, hpr⟩
      · exact .inr (.inr ⟨hrp, hrp.trans hpq⟩)
    · rcases le_total (freq q) (freq r) with hqr | hrq
      · exact .inr (.inl ⟨hqr, hqp⟩)
      · exact .inr (.inr ⟨hrq.trans hqp, hrq⟩)
  rcases cases with ⟨hpq, hpr⟩ | ⟨hqr, hqp⟩ | ⟨hrp, hrq⟩
  · exact (least_first hα hu h hpq hpr).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hq, hr]) hh)
  · rw [Triad.cycle_rot α 3 h]
    exact (least_first hα hu h' hqr hqp).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hp, hr]) hh)
  · rw [Triad.cycle_rot α 3 h, Triad.cycle_rot α 3 h']
    exact (least_first hα hu h'' hrp hrq).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hp, hq]) hh)

private theorem young_slot (α : ℝ) (a : Mode → ℂ) (p q r : Mode) :
    (freq p ^ α * Real.sqrt (hsWeight 3 q) * Real.sqrt (hsWeight 3 r)) *
      (‖a p‖ * ‖a q‖ * ‖a r‖) ≤
        freq p ^ α * ‖a p‖ * (hsWeight 3 q * ‖a q‖^2 + hsWeight 3 r * ‖a r‖^2) / 2 := by
  have hy := sq_nonneg (Real.sqrt (hsWeight 3 q) * ‖a q‖ - Real.sqrt (hsWeight 3 r) * ‖a r‖)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (weight_nonneg _ _),
    Real.sq_sqrt (weight_nonneg _ _)] at hy
  linarith only [mul_nonneg (mul_nonneg (Real.rpow_nonneg (freq_nonneg p) α)
    (norm_nonneg (a p))) hy]

/-- The three low-high pairs have separated nonnegative majorants suitable
for summing on the entire resonance plane, including Galerkin cutoffs. -/
theorem cycle_bound_product {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (a : Mode → ℂ)
    {p q r : Mode} (h : p + q + r = 0) :
    |cycle α 3 p q r| * ‖a p‖ * ‖a q‖ * ‖a r‖ ≤ (3 / 2) *
      (freq p ^ α * ‖a p‖ * (hsWeight 3 q * ‖a q‖^2 + hsWeight 3 r * ‖a r‖^2) +
       freq q ^ α * ‖a q‖ * (hsWeight 3 r * ‖a r‖^2 + hsWeight 3 p * ‖a p‖^2) +
       freq r ^ α * ‖a r‖ * (hsWeight 3 p * ‖a p‖^2 + hsWeight 3 q * ‖a q‖^2)) := by
  have h₀ := mul_le_mul_of_nonneg_right (cycle_bound hα hu h)
    (show 0 ≤ ‖a p‖ * ‖a q‖ * ‖a r‖ by positivity)
  have h₁ := add_le_add (add_le_add (young_slot α a p q r)
    (young_slot α a q r p)) (young_slot α a r p q)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (3 : ℝ) by positivity)
  linarith only [h₀, h₂]

end Cubic

namespace Galerkin.Rate

theorem separated_three {b c : Mode → ℝ} {B C : ℝ}
    (hb : HasSum b B) (hc : HasSum c C) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c) :
    HasSum (fun x : Mode × Mode =>
      let p := x.1
      let q := x.2
      let r := third p q
      (3 / 2) * (b p * (c q + c r) + b q * (c r + c p) + b r * (c p + c q)))
        (3 * (3 * B * C)) := by
  have hs := hb.mul hc (hb.summable.mul_of_nonneg hc.summable hb₀ hc₀)
  have h := (permute (F := fun p q _ => b p * c q) hs).mul_left ((3:ℝ) / 2)
  rw [show (3:ℝ) / 2 * (6 * (B * C)) = 3 * (3 * B * C) by ring] at h
  exact h.congr_fun fun x => by dsimp only; ring

end Galerkin.Rate

open Galerkin
namespace Cubic
theorem abs_energyRate_le {α : ℝ} (hα : 1 < α) (hu : α ≤ 2)
    {a : Coeff} (ha : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    |energyRate α 3 a| ≤ 3 * control α a * hsEnergy 3 a := by
  have hb : HasSum (fun k => freq k ^ α * ‖a k‖) (control α a) :=
    (Rate.summable_control hα hu ha).hasSum
  have hc : HasSum (fun k => hsWeight 3 k * ‖a k‖ ^ 2) (hsEnergy 3 a) :=
    (Rate.summable_hs 3 ha).hasSum
  have H := Rate.separated_three hb hc
    (fun k => mul_nonneg (Real.rpow_nonneg (freq_nonneg _) _) (norm_nonneg _))
    (fun k => mul_nonneg (Triad.weight_nonneg 3 k) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 3), ← abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3),
    ← Real.norm_eq_abs]
  refine (Rate.hasSum_cycle hu 3 ha hs).norm_le_of_bounded H ?_
  rintro ⟨p,q⟩
  simp only [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
  rw [norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  exact cycle_bound_product hα hu a (Rate.resonance p q)

end Cubic

theorem Solves.hs_rate_three {α S t : ℝ} {f : Field} {θ : Path} {u : Velocity}
    (h : Solves α f S θ u) (hα : 1 < α) (hu : α ≤ 2)
    (ht : t ∈ Set.Icc 0 S) :
    |energyRate α 3 (fourier (θ t))| ≤
      3 * (wiener α (θ t)).toReal * hsEnergy 3 (fourier (θ t)) := by
  have hf := Lifetime.slice h ht
  rw [← Wiener.tsum_eq hα hu hf]
  exact Cubic.abs_energyRate_le hα hu (Synthesis.moments hf) (Synthesis.fourier_symmetric _)

end GsqgSingular
