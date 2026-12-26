/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCutoff
public import GsqgSingular.Horizontal.Capped

@[expose] public section

/-!
# The horizontal lattice with the capped exponential weight
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal.Capped

def gridWeight (G : Grid) (a : ℕ) (K ρ : ℝ) (n : ℤ) :=
  multiplier a K ρ (G.freq n)

theorem gridWeight_pos (G : Grid) (a : ℕ) (K ρ : ℝ) (n : ℤ) :
    0 < gridWeight G a K ρ n := by
  unfold gridWeight multiplier
  positivity

def windowCost (G : Grid) (a : ℕ) (K ρ : ℝ) (C : ℤ → ℂ) (n : ℤ) :=
  gridWeight G a K ρ n * ‖C n‖

theorem gridWeight_add (G : Grid) (a : ℕ) {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (i j : ℤ) :
    gridWeight G a K ρ (i+j) ≤ gridWeight G a K ρ i * gridWeight G a K ρ j := by
  unfold gridWeight
  rw [G.freq_add]
  exact multiplier_submultiplicative hK hρ a _ _

theorem windowCost_nonneg (G : Grid) (a : ℕ) (K ρ : ℝ) (C : ℤ → ℂ) (n : ℤ) :
    0 ≤ windowCost G a K ρ C n :=
  mul_nonneg (gridWeight_pos _ _ _ _ _).le (norm_nonneg _)

end GsqgSingular.PacketBudget
