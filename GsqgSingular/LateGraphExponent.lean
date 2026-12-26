/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphCost

@[expose] public section

/-!
# Cutoff sums with an arbitrary real polynomial exponent

Taking the ceiling in the polynomial weight leaves the constants
independent of the period, index and scale threshold.
-/

noncomputable section
open Real Filter
namespace GsqgSingular.LateGraph
open Horizontal.Capped (Grid)
open PacketBudget

def modeCost (G : Grid) (a K ρ : ℝ) (C : ℤ → ℂ) (j : ℤ) :=
  (1+|G.freq j|)^a * exp (ρ * min |G.freq j| K) * ‖C j‖

def RealCutBound (G : Grid) (Δ : ℝ) (i : ℕ) (a K ρ B c : ℝ) : Prop :=
  let f := modeCost G a K ρ (etaCoeff G Δ i)
  let g := fun j => |G.freq j| * f j
  let h := fun j => if 1/4 ≤ |G.freq j| then f j else 0
  Fits G Δ i ∧ Summable f ∧ ∑' j, f j ≤ B * log ((i:ℝ)+2) ∧
    Summable g ∧ ∑' j, g j ≤ B/Δ ∧
    Summable h ∧ ∑' j, h j ≤ B * exp (-c * √Δ)

theorem CutBound.of_ceil {G : Grid} {Δ a K ρ B c : ℝ} {i : ℕ}
    (hb : CutBound G Δ i ⌈a⌉₊ K ρ B c) :
    RealCutBound G Δ i a K ρ B c := by
  let C := etaCoeff G Δ i
  let f := modeCost G a K ρ C
  let g := fun j => |G.freq j| * f j
  let h := fun j => if 1/4 ≤ |G.freq j| then f j else 0
  have hf (j : ℤ) : 0 ≤ f j := by unfold f modeCost; positivity
  have hm (j : ℤ) : f j ≤ windowCost G ⌈a⌉₊ K ρ C j := by
    unfold f modeCost windowCost gridWeight multiplier
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _))
        (Nat.le_ceil a)) (exp_pos _).le) (norm_nonneg _)
  have hg (j : ℤ) : g j ≤ derivativeCost G ⌈a⌉₊ K ρ C j :=
    mul_le_mul_of_nonneg_left (hm j) (abs_nonneg _)
  have hh (j : ℤ) : h j ≤ highCost G ⌈a⌉₊ K ρ C j := by
    unfold h highCost
    split
    · exact hm j
    exact le_rfl
  have h₀ (j : ℤ) : 0 ≤ h j := by
    unfold h
    split
    · exact hf j
    exact le_rfl
  have h₁ := Summable.of_nonneg_of_le hf hm hb.summable
  have h₂ := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (abs_nonneg (G.freq j)) (hf j)) hg hb.derivative
  have h₃ := Summable.of_nonneg_of_le h₀ hh hb.high
  exact ⟨hb.fits,h₁,(h₁.tsum_le_tsum hm hb.summable).trans hb.total,
    h₂,(h₂.tsum_le_tsum hg hb.derivative).trans hb.first,
    h₃,(h₃.tsum_le_tsum hh hb.high).trans hb.tail⟩

theorem pk_cut_real {α H C ρ : ℝ} (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hρ : 0 < ρ) :
    ∃ (B : ℝ → ℝ) (c : ℝ), (∀ a, 0 < B a) ∧ 0 < c ∧
      ∀ᶠ l : ℝ in atTop, ∀ (a : ℝ) (i : ℕ), i ≤ rounds (mass C l) →
        RealCutBound (grid H l) (radius α 30 l) i a (cap C l) ρ (B a) c := by
  obtain ⟨B,c,hB,hc,h⟩ := pk_cut ha hu hH hC hρ
  refine ⟨fun a => B ⌈a⌉₊,c,fun _ => hB _,hc,?_⟩
  filter_upwards [h] with l hl a i hi
  exact (hl ⌈a⌉₊ i hi).of_ceil

end GsqgSingular.LateGraph
