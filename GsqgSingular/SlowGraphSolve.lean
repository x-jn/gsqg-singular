/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphDuhamel
public import GsqgSingular.SlowGraphPicard

@[expose] public section

/-!
# Solving the integrated slow graph equation

The forcing is the horizontal derivative of the base exterior potential.
The Volterra bound is used before the contraction, so the solution stays
in the original complete path space.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 720000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T r M : ℝ} {C : Clock T} {G : Grid} {E : Set ℝ} [CompactSpace E] {m : ℕ}

def step (F : C.Paths G E m) (P : C.Paths G E m → C.Paths G E m) (u : C.Paths G E m) :=
  C.primitive G E m F + C.duhamel G E m (P u)

variable {F : C.Paths G E m} {P : C.Paths G E m → C.Paths G E m}

theorem step_contract (hr : 0 ≤ r) (hF : T * ‖F‖ ≤ r/2) (hp : P 0 = 0)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖P x - P y‖ ≤ M * ‖x-y‖)
    (hM : C.cost * M ≤ 1/2) : HalfStep (step F P) r := by
  refine ⟨hr, ?_, fun x y hx hy => ?_⟩
  · rw [step, hp, map_zero, add_zero]
    exact (primitive_bound F).trans hF
  · rw [step, step, add_sub_add_left_eq_sub, ← map_sub]
    refine (duhamel_bound _).trans ((mul_le_mul_of_nonneg_left
      (hl x y hx hy) C.cost_pos.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)

structure Solves (F : C.Paths G E m) (P : C.Paths G E m → C.Paths G E m)
    (r : ℝ) (x : C.Paths G E m) : Prop where
  small : ‖x‖ ≤ r
  equation : x = C.primitive G E m F + C.duhamel G E m (P x)

theorem exists_unique_of_step (h : HalfStep (step F P) r) :
    ∃! x, Solves F P r x := by
  refine ⟨h.solution, ⟨h.norm_solution, h.fixed.symm⟩, fun y hy => ?_⟩
  exact h.unique hy.small h.norm_solution hy.equation.symm h.fixed

namespace Solves

variable {x : C.Paths G E m} (s : Solves F P r x)
include s

theorem initial (j : ℤ) : coeff x j C.start = 0 := initial_of_eq s.equation j

theorem derivative (j : ℤ) (t : Time T) :
    HasDerivWithinAt (fun u => coeff x j (C.clip u))
      (coeff F j t + (Complex.I * ↑(C.scale t * G.freq j)) • coeff (P x) j t)
      (Icc 0 T) t.val :=
  derivative_of_eq s.equation j t


theorem identity (j : ℤ) (t : Time T) :
    coeff x j t = (∫ u in (0:ℝ)..t.val, coeff F j (C.clip u)) +
      ∫ u in (0:ℝ)..t.val, (Complex.I * ↑(C.scale (C.clip u) * G.freq j)) •
          coeff (P x) j (C.clip u) := by
  have h := congrArg (fun z => coeff z j t) s.equation
  simpa only [coeff_add, add_apply, primitive_eq, duhamel_eq] using h

theorem mean_zero (hf : coeff F 0 = 0) : coeff x 0 = 0 := by
  have h := congrArg (fun z => coeff z 0) s.equation
  simpa only [coeff_add, primitive_coeff, duhamel_zero_mode, hf, map_zero, add_zero] using h

theorem tendsto (h : HalfStep (step F P) r) :
    Tendsto (fun n => (step F P)^[n] 0) atTop (𝓝 x) := by
  have he := h.unique s.small h.norm_solution (show step F P x = x from s.equation.symm)
    h.fixed
  rw [he]
  exact h.tendsto

theorem norm_bound (h : HalfStep (step F P) r) (hp : P 0 = 0) :
    ‖x‖ ≤ 2 * (T * ‖F‖) := by
  have he := h.unique s.small h.norm_solution (show step F P x = x from s.equation.symm)
    h.fixed
  rw [he]
  refine h.solution_le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [step, hp, map_zero, add_zero]
  exact primitive_bound F

end Solves
end GsqgSingular.SlowGraph.Clock
