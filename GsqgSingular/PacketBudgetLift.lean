/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSpread
public import GsqgSingular.PacketBudgetWave
public import GsqgSingular.PacketBudgetGrid

@[expose] public section

/-!
# Lifting integer harmonics to the actual horizontal lattice

A window with a prescribed absolute Fourier bound may be different in
every amplitude degree. The grid is arbitrary. No displacement of a
carrier frequency incurs a loss in the reciprocal mesh.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped

variable {U T E : Type*} [Nonempty T] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    {G : Grid} {a : ℕ} {K ρ : ℝ}

theorem carrier_weight (G : Grid) (a : ℕ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (k n : ℤ) :
    gridWeight G a K ρ n ≤ gridWeight G a K ρ (n-k*G.N) * spatial ρ a k := by
  have h : multiplier a K ρ k ≤ spatial ρ a k := by
    unfold multiplier spatial P
    rw [one_mul,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hρ)) (by positivity)
  have he : G.freq n = G.freq (n-k*G.N) + k := by
    rw [← G.harmonic k,← G.freq_add,sub_add_cancel]
  unfold gridWeight
  calc
    _ = multiplier a K ρ (G.freq (n-k*G.N) + k) :=
      congrArg (multiplier a K ρ) he
    _ ≤ _ := (multiplier_submultiplicative hK hρ a _ _).trans
      (mul_le_mul_of_nonneg_left h (gridWeight_pos G a K ρ _).le)

def shifted (G : Grid) (pitch : U → ℤ) (C : U → ℤ → ℂ) (X : U → T → E)
    (w : U) (n : ℤ) (s : T) :=
  C w (n-pitch w*G.N) • X w s

theorem lift_bound (G : Grid) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (pitch : U → ℤ)
    {C : U → ℤ → ℂ} {X : U → T → E} {M D : U → ℝ}
    (hX : ∀ w s, spatial ρ a (pitch w) * ‖X w s‖ ≤ M w)
    (hc : ∀ w, Summable (windowCost G a K ρ (C w)))
    (hD : ∀ w, ∑' n, windowCost G a K ρ (C w) n ≤ D w)
    (hm : Summable (fun w => D w * M w)) :
    let F := shifted G pitch C X
    (∀ n t, Summable (fun w => ‖F w n t‖) ∧ Summable (fun w => F w n t)) ∧
    (∀ n, BddAbove (Set.range fun t => ‖∑' w, F w n t‖)) ∧
    Summable (spreadPeak (gridWeight G a K ρ) F) ∧
    ∑' n, spreadPeak (gridWeight G a K ρ) F n ≤ ∑' w, D w * M w := by
  intro F
  let W := fun w n => windowCost G a K ρ (C w) (n-pitch w*G.N) * M w
  have hM (w) : 0 ≤ M w := by
    obtain ⟨s⟩ := ‹Nonempty T›
    exact (mul_nonneg (spatial_nonneg _ _ _) (norm_nonneg _)).trans (hX w s)
  have hcost (w n) : 0 ≤ windowCost G a K ρ (C w) n :=
    mul_nonneg (gridWeight_pos _ _ _ _ _).le (norm_nonneg _)
  have hw (w) := shift_sum (hc w) (pitch w*G.N) (M w)
  refine vector_spread (W := W) hm (gridWeight_pos G a K ρ)
    (fun w n => mul_nonneg (hcost w _) (hM w)) (fun w => (hw w).1)
    (fun w => (hw w).2.trans_le (mul_le_mul_of_nonneg_right (hD w) (hM w))) ?_
  intro w n s
  unfold F shifted
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_right (carrier_weight G a hK hρ (pitch w) n)
    (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (hX w s) (hcost w _)

end GsqgSingular.PacketBudget
