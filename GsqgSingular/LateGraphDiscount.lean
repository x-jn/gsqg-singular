/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphCost
public import GsqgSingular.PropagatorSum

@[expose] public section

/-!
# The moving energy discount and frequency translations

The ramp has width μ=L⁻⁴⁰ and minimum L⁻⁵. Its relative variation
costs L⁴⁵ times the first moment, independently of the period.
-/

noncomputable section
open Real
namespace GsqgSingular.LateGraph
open Horizontal.Capped (Grid)
open PacketBudget Propagator

def ramp (x : ℝ) := min 1 (max 0 x)

theorem ramp_range (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem ramp_shift {x y d : ℝ} (hd : 0 ≤ d) (h : x ≤ y+d) :
    ramp x ≤ ramp y+d := by
  unfold ramp
  rw [← min_add_add_right,← max_add_add_right]
  exact min_le_min (le_add_of_nonneg_right hd) (max_le_max (le_add_of_nonneg_right hd) h)

def discount (L k : ℝ) :=
  1/L^5 + (1-1/L^5) * ramp ((abs (|k|-1) - 1/L^40)*L^40)

variable {L k : ℝ}

theorem discount_near (h : abs (|k|-1) ≤ 1/L^40) : discount L k = 1/L^5 := by
  have hs := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (show 0 ≤ L^40 by positivity)
  rw [discount,ramp,max_eq_left hs,min_eq_right zero_le_one,mul_zero,add_zero]

theorem discount_far (hL : 1 ≤ L) (h : 2/L^40 ≤ abs (|k|-1)) :
    discount L k = 1 := by
  have hp := zero_lt_one.trans_le hL
  have h₀ : 1 ≤ (abs (|k|-1) - 1/L^40)*L^40 := by
    rw [← div_le_iff₀ (by positivity)]
    rw [show (2:ℝ)/L^40=1/L^40+1/L^40 by ring] at h
    linarith
  rw [discount,ramp,min_eq_left (h₀.trans (le_max_right _ _)),mul_one]
  ring

theorem discount_range (hL : 1 ≤ L) (k : ℝ) : 1/L^5 ≤ discount L k ∧ discount L k ≤ 1 := by
  have h₀ := (discount_bounds hL k).1.trans (discount_bounds hL k).2
  obtain ⟨h₁,h₂⟩ := ramp_range ((abs (|k|-1)-1/L^40)*L^40)
  unfold discount
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h₀) h₁),
    by linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₀)]⟩

theorem discount_le (hL : 1 ≤ L) (k : ℝ) : discount L k ≤ energyDiscount L k := by
  unfold energyDiscount
  split
  · exact (discount_near (by assumption)).le
  · exact (discount_range hL k).2

theorem discount_pos (hL : 1 ≤ L) (k : ℝ) : 0 < discount L k := by
  have hp := zero_lt_one.trans_le hL
  exact lt_of_lt_of_le (by positivity) (discount_range hL k).1

theorem discount_inc (hL : 1 ≤ L) (k l : ℝ) :
    discount L k ≤ discount L l + L^40 * |k-l| := by
  have hk : abs (|k|-1) - abs (|l|-1) ≤ |k-l| := by
    refine (abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have hd : 0 ≤ L^40 * |k-l| := by positivity
  have h₁ := ramp_shift (x := (abs (|k|-1)-1/L^40)*L^40)
    (y := (abs (|l|-1)-1/L^40)*L^40) hd
    (by linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ L^40 by positivity)])
  have hp := zero_lt_one.trans_le hL
  have h₀ := (discount_range hL k).1.trans (discount_range hL k).2
  unfold discount
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₀),
    mul_nonneg (show 0 ≤ 1/L^5 by positivity) hd]

theorem discount_shift (hL : 1 ≤ L) (k ξ : ℝ) :
    discount L k ≤ discount L (k-ξ) * (1+L^45 * |ξ|) := by
  have ht := discount_inc hL k (k-ξ)
  rw [sub_sub_cancel] at ht
  apply ht.trans
  have hp := zero_lt_one.trans_le hL
  rw [mul_add,mul_one]
  refine add_le_add le_rfl (le_trans ?_
    (mul_le_mul_of_nonneg_right (discount_range hL (k-ξ)).1 (by positivity)))
  exact le_of_eq (by field_simp)

def shiftedCost (G : Grid) (a : ℕ) (K ρ L : ℝ) (C : ℤ → ℂ) (j : ℤ) :=
  (1+L^45 * |G.freq j|) * windowCost G a K ρ C j

theorem CutBound.shifted {G : Grid} {Δ K ρ B c : ℝ} {i a : ℕ}
    (h : CutBound G Δ i a K ρ B c) (hL : 1 ≤ L) :
    Summable (shiftedCost G a K ρ L (etaCoeff G Δ i)) ∧
      ∑' j, shiftedCost G a K ρ L (etaCoeff G Δ i) j ≤
        B * log ((i:ℝ)+2) + L^45 * (B/Δ) := by
  have hp := zero_lt_one.trans_le hL
  have he : shiftedCost G a K ρ L (etaCoeff G Δ i) = fun j =>
      windowCost G a K ρ (etaCoeff G Δ i) j +
        L^45 * derivativeCost G a K ρ (etaCoeff G Δ i) j := by
    funext j
    rw [shiftedCost,derivativeCost,add_mul,one_mul,mul_assoc]
  have hs := h.derivative.mul_left (L^45)
  rw [he]
  refine ⟨h.summable.add hs,?_⟩
  rw [h.summable.tsum_add hs,tsum_mul_left]
  exact add_le_add h.total (mul_le_mul_of_nonneg_left h.first (by positivity))

end GsqgSingular.LateGraph
