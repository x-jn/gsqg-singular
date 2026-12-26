/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetPrescribed

@[expose] public section

/-!
# Direct use of the commutator in a residual

The work norm is a norm of coefficients. To apply it to an expression
formed in physical space, equality of the zeroth observations suffices.
For a graph increment one can use the same reference potential on both
sides. Neither unperturbed potential needs to have small work norm.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet StripTimes
open LateGraph (Moving)
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 580000

variable {P : Moving} {m p : ℕ} {l α ε H C : ℝ}
    {φ χ lam : ℝ → ℝ} {Z : Carrier.Coeff}

abbrev LayerWork (P : Moving) (l H C ε : ℝ) (m : ℕ) :=
  P.Paths (LateGraph.grid H l) (cap C l) (domain ε) m

def layerError (P : Moving) (l α H : ℝ) (p : ℕ) (φ χ lam : ℝ → ℝ) (Z : Carrier.Coeff)
    (t : P.Time) (x y : ℝ) :=
  packetError χ (radius α 20 l) α φ (lam t) Z p (P.r t)
    (LateGraph.eta (LateGraph.grid H l) (radius α 30 l) 0) x y

theorem MovingCommutator.bound
    (h : MovingCommutator P l α ε H C m p φ χ lam Z) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (V : LayerWork P l H C ε m)
    (he : ∀ t x (y : domain ε), workValue V x t y = (layerError P l α H p φ χ lam Z t x y:ℂ)) :
    ‖V‖ ≤ 2 * epsilon l^3 ∧ P.workMass V ≤ 4 * epsilon l^3 := by
  obtain ⟨U,hU,hW,hv⟩ := h
  have hi : V = U := Capped.ext fun n => ContinuousMap.ext fun t =>
    work_coeff_eq h₀ hε (fun x y => (he t x y).trans (hv t x y).symm) n
  exact hi.symm ▸ And.intro hU hW

theorem MovingCommutator.difference
    (h : MovingCommutator P l α ε H C m p φ χ lam Z) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (V U : LayerWork P l H C ε m)
    (he : ∀ t x (y : domain ε),
      workValue V x t y - workValue U x t y = (layerError P l α H p φ χ lam Z t x y:ℂ)) :
    ‖V-U‖ ≤ 2 * epsilon l^3 ∧ P.workMass (V-U) ≤ 4 * epsilon l^3 := by
  apply h.bound h₀ hε
  intro t x y
  rw [workValue,map_sub,map_sub]
  exact he t x y

theorem MovingCommutator.pointwise
    (h : MovingCommutator P l α ε H C m p φ χ lam Z)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    |layerError P l α H p φ χ lam Z t x y| ≤ P.allowance t * (2 * epsilon l^3) := by
  obtain ⟨U,hU,_,hv⟩ := h
  let G := LateGraph.grid H l
  let V := synth G (ENNReal.ofReal (cap C l)) P.W (domain ε) m x t U
  have hi : ‖V‖ ≤ P.allowance t * ‖U‖ := wave_sum_bound U x t
  have he : workValue U x t y = (layerError P l α H p φ χ lam Z t x y:ℂ) := hv t x y
  rw [← Real.norm_eq_abs,← Complex.norm_real,← he,workValue,coordCLM_apply]
  exact ((coord (domain ε) m 0 V).norm_coe_le_norm y).trans
    ((norm_coord_le _ _ _ _).trans (hi.trans
      (mul_le_mul_of_nonneg_left hU (P.allowance_pos t).le)))

end GsqgSingular.PacketBudget
