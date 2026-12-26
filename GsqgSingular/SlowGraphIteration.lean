/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphNonlinear
public import GsqgSingular.SlowGraphProduct
public import GsqgSingular.SlowGraphSolve
public import GsqgSingular.SlowGraphMoment

@[expose] public section

/-!
# Solving the slow graph equation on the whole horizontal lattice

Rows are the coefficients of the finite Taylor expansion in the
displacement, with both shear terms included. The force is the horizontal
derivative of the base exterior potential. The contraction criterion
involves only the data and four scalar inequalities.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Filter
open scoped Topology ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T ε r B a R : ℝ} {m : ℕ} {C : Clock T} {G : Grid}

structure Rows (C : Clock T) (G : Grid) (ε : ℝ) (m : ℕ) where
  force : C.Paths G (domain ε) m
  degree : ℕ
  row : ℕ → C.Paths G (domain ε) m

variable (D : KernelData ε m) (ν : C(Time T, ℂ)) (V : Rows C G ε m)

def increment (u : C.Paths G (domain ε) m) : C.Paths G (domain ε) m :=
  selfPart D ν u + polynomial (domain_geometry D.small D.upper).1
    (domain_geometry D.small D.upper).2 C.weights_one V.degree V.row u

theorem increment_zero : increment D ν V 0 = 0 := by
  rw [increment, selfPart_zero, polynomial_zero, add_zero]

def iterate := step V.force (increment D ν V)

def Solved (r : ℝ) (u : C.Paths G (domain ε) m) :=
  Solves V.force (increment D ν V) r u

/-- Bounds for prescribed data, before imposing the smallness conditions. -/
structure Rows.Control (a B : ℝ) : Prop where
  base : 0 ≤ a
  size : 0 ≤ B
  coefficients : ∀ i < V.degree, ‖V.row i‖ ≤ B*a^i

/-- These scalar inequalities suffice, without any a priori estimate on a solution. -/
structure Budget (r a B : ℝ) : Prop extends V.Control a B where
  radius : 0 ≤ r
  distorted : C.distortion^m*r ≤ 1/32
  exterior : 2*productCost m*a*r ≤ 1
  linear : T * ‖V.force‖ ≤ r/2
  contraction : C.cost * (selfCost D ν C + 4*productCost m*B) ≤ 1/2

namespace Budget
variable {D ν V} (h : Budget D ν V r a B)
include h

theorem increment_bound {x y : C.Paths G (domain ε) m} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖increment D ν V x - increment D ν V y‖ ≤
      (selfCost D ν C + 4*productCost m*B) * ‖x-y‖ := by
  rw [increment, increment, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (selfPart_lipschitz D ν h.distorted hx hy)
    (polynomial_lipschitz _ _ _ h.base h.radius h.exterior h.size h.coefficients hx hy))

theorem contract : HalfStep (iterate D ν V) r :=
  step_contract h.radius h.linear (increment_zero D ν V)
    (fun _ _ => h.increment_bound) h.contraction

theorem unique : ∃! x, Solved D ν V r x := exists_unique_of_step h.contract

def solution := h.contract.solution

theorem solves : Solves V.force (increment D ν V) r h.solution :=
  ⟨h.contract.norm_solution,h.contract.fixed.symm⟩

theorem limit : Tendsto (fun n => (iterate D ν V)^[n] 0) atTop (𝓝 h.solution) :=
  h.contract.tendsto

theorem solution_bound : ‖h.solution‖ ≤ 2 * (T * ‖V.force‖) :=
  h.solves.norm_bound h.contract (increment_zero D ν V)

theorem iterates_moment {p : ℕ} (hR : C.Reserve R p) (n : ℕ) :
    (∑' j : ℤ, C.moment R p (G.freq j) (coeff ((iterate D ν V)^[n] 0) j)) ≤ r :=
  (physical_moment hR _).trans (h.contract.bounded n)

theorem solution_moment {p : ℕ} (hR : C.Reserve R p) :
    (∑' j : ℤ, ⨆ t, Real.exp (R * |G.freq j|) * P (C.scale t) (G.freq j)^p *
        ‖coeff h.solution j t‖) ≤ r :=
  (physical_moment hR _).trans h.solves.small

end Budget
end GsqgSingular.SlowGraph.Clock
