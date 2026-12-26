/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldCoefficient
public import GsqgSingular.Horizontal.LatticeInverse

@[expose] public section

/-!
# The graph-coordinate polynomial and its genuine Fourier coefficients

The identities use the same lattice, phase and cell as the slow graph.
A scalar finite Fourier inversion suffices, even with complex height.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open Horizontal

variable {N : ℕ} {Ξ lam : ℝ}

def mesh (A : Capped.Grid) (lam : ℝ) : ℝ := lam / A.N

theorem grid_pos (A : Capped.Grid) : (0:ℝ) < A.N := by exact_mod_cast A.positive

theorem mesh_pos (A : Capped.Grid) (hl : 0 < lam) : 0 < mesh A lam := div_pos hl (grid_pos A)

theorem mesh_freq (A : Capped.Grid) (lam : ℝ) (n : ℤ) :
    mesh A lam * n = lam * A.freq n := by
  rw [mesh,Capped.Grid.freq, div_mul_eq_mul_div,mul_div_assoc]

theorem graph_phase (A : Capped.Grid) (hl : 0 < lam) (n : ℤ) (x : ℝ) :
    phase (mesh A lam) n (x/lam) = Capped.phase A n x := by
  rw [phase,Capped.phase,mesh_freq,
    show lam*A.freq n*(x/lam) = A.freq n*x by field_simp]

def moving (A : Capped.Grid) (N : ℕ) (Ξ lam : ℝ) (G : Jets) (x : ℝ) (z : ℂ) : ℂ :=
  sharp N Ξ (mesh A lam) G (x/lam) z

theorem moving_plane (A : Capped.Grid) (N : ℕ) (Ξ lam : ℝ) (φ : Field) (x y : ℝ) :
    moving A N Ξ lam (evalJets φ) x y =
      (plane N Ξ (mesh A lam) φ (x/lam,y) : ℂ) :=
  (plane_repr _ _ _ _ _ _).symm

theorem moving_sum (A : Capped.Grid) (N : ℕ) (hΞ : 0 < Ξ) (hl : 0 < lam)
    (G : Jets) (x : ℝ) (z : ℂ) :
    moving A N Ξ lam G x z =
      ∑ n ∈ modes Ξ (mesh A lam), sharpHat N Ξ (mesh A lam) G n z * Capped.phase A n x := by
  rw [moving,sharp_eq_sum hΞ (mesh_pos A hl) le_rfl]
  simp_rw [graph_phase A hl]

theorem moving_periodic (A : Capped.Grid) (N : ℕ) (hΞ : 0 < Ξ) (hl : 0 < lam)
    (G : Jets) (z : ℂ) :
    Function.Periodic (fun x => moving A N Ξ lam G x z) A.period := by
  intro x
  simp only [moving_sum A N hΞ hl,Capped.phase_period]

theorem grid_support (A : Capped.Grid) (N : ℕ) (hΞ : 0 < Ξ) (lam : ℝ)
    (G : Jets) (j : ℤ) (hj : 2*Ξ ≤ |lam * A.freq j|) :
    sharpHat N Ξ (mesh A lam) G j = 0 :=
  sharpHat_zero hΞ (by rwa [mesh_freq])

theorem moving_integral (A : Capped.Grid) (N : ℕ) (hΞ : 0 < Ξ) (hl : 0 < lam)
    (G : Jets) (j : ℤ) (z : ℂ) :
    (∫ x in A.cell, Capped.phase A (-j) x * moving A N Ξ lam G x z) =
      (A.period:ℂ) * sharpHat N Ξ (mesh A lam) G j z := by
  let f := fun (n : ℤ) x => Capped.phase A (n-j) x * sharpHat N Ξ (mesh A lam) G n z
  have hi (n : ℤ) : IntegrableOn (f n) A.cell := by
    have hc : Continuous (f n) := by unfold f Capped.phase; fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have he (x : ℝ) : Capped.phase A (-j) x * moving A N Ξ lam G x z =
      ∑ n ∈ modes Ξ (mesh A lam), f n x := by
    rw [moving_sum A N hΞ hl,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_comm (sharpHat _ _ _ _ _ _),← mul_assoc,Capped.phase_product]
  simp_rw [he]
  rw [integral_finsetSum _ (fun n _ => hi n), Finset.sum_eq_single j]
  · simp only [f,sub_self,integral_mul_const,Capped.integral_phase_zero]
  · intro n _ hnj
    unfold f
    rw [integral_mul_const,Capped.integral_phase_ne_zero A (sub_ne_zero.mpr hnj),zero_mul]
  · intro hj
    have hs := not_le.mp (fun hb => hj (mem_modes (mesh_pos A hl) le_rfl hb))
    simp [f,sharpHat_zero hΞ hs.le]

theorem moving_inverse (A : Capped.Grid) (N : ℕ) (hΞ : 0 < Ξ) (hl : 0 < lam)
    (G : Jets) (j : ℤ) (z : ℂ) :
    sharpHat N Ξ (mesh A lam) G j z = (A.period:ℂ)⁻¹ *
      ∫ x in A.cell, Capped.phase A (-j) x * moving A N Ξ lam G x z := by
  rw [moving_integral A N hΞ hl,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr A.period_pos.ne')]

end GsqgSingular.PreparedOld
