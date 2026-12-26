/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphUnique
public import GsqgSingular.Horizontal.LatticeDiff

@[expose] public section

/-!
# Agreement of the slow graph at all available vertical orders

Only the larger and smaller constructions at their own fixed orders
are compared. No common asymptotic threshold over all orders is taken.
The comparison uses their physical equations and the Fourier inverse.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T ε r a B a' B' : ℝ} {C : Clock T} {G : Grid} {m n : ℕ}
    {κ : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {Ψ : Time T → Field} {β ν : Scalar T}
    {D : KernelData ε m} {V : Rows C G ε m} {u : C.Paths G (domain ε) m}
    {D' : KernelData ε n} {V' : Rows C G ε n}

def restrictOrder (hn : n ≤ m) (u : C.Paths G (domain ε) m) : C.Paths G (domain ε) n :=
  (Capped.diff G ∞ C.weights (domain ε) (show 0+n+0 ≤ m by omega)).map u

theorem restrict_bound (hn : n ≤ m) (u : C.Paths G (domain ε) m) :
    ‖restrictOrder hn u‖ ≤ ‖u‖ :=
  Capped.diff_contract (show 0+n+0 ≤ m by omega) u

theorem restrict_coeff (hn : n ≤ m) (u : C.Paths G (domain ε) m) (j : ℤ) (t : Time T) :
    coeff (restrictOrder hn u) j t =
      derivativeCLM (domain ε) m (show 0+n ≤ m by omega) (coeff u j t) := by
  rw [restrictOrder, Capped.diff_coeff, pow_zero, one_smul]

theorem restrict_eval (hn : n ≤ m) (u : C.Paths G (domain ε) m)
    (x : ℝ) (t : Time T) (y : domain ε) :
    evaluation G C.weights n x t y (restrictOrder hn u) = evaluation G C.weights m x t y u := by
  have h₁ := (coordCLM (domain ε) n 0 y).hasSum (synth_hasSum (restrictOrder hn u) x t)
  have h₂ := (coordCLM (domain ε) m 0 y).hasSum (synth_hasSum u x t)
  refine h₁.unique (h₂.congr_fun fun j => ?_)
  rw [wave, wave, map_smul, map_smul, restrict_coeff, coordCLM_apply,
    coordCLM_apply, coord_derivativeCLM]
  rfl


theorem RealOdd.restrict (h : RealOdd u) (hn : n ≤ m) : RealOdd (restrictOrder hn u) := by
  intro t x y
  rw [restrict_eval, restrict_eval]
  exact h t x y

theorem restrict_plane (hn : n ≤ m) (u : C.Paths G (domain ε) m) (t : Time T) :
    plane (restrictOrder hn u) t = plane u t := by
  funext z
  rcases z with ⟨x,y⟩
  by_cases hy : y ∈ domain ε
  · rw [plane_mem _ _ _ hy, plane_mem _ _ _ hy, restrict_eval]
  · rw [plane_out _ _ _ hy, plane_out _ _ _ hy]

theorem restrict_graphPath (hn : n ≤ m) (u : C.Paths G (domain ε) m) :
    graphPath (restrictOrder hn u) = graphPath u := by
  funext z
  rw [graphPath, graphPath, restrict_plane]

theorem PhysicalEquation.restrict (h : PhysicalEquation κ q ν β Ψ u) (hn : n ≤ m) :
    PhysicalEquation κ q ν β Ψ (restrictOrder hn u) := by
  unfold PhysicalEquation
  rw [restrict_graphPath]
  exact h

/-- In particular the order-one graph is the restriction of every fixed
higher-order graph whenever both constructions are available. -/
theorem Budget.compatible (h : Budget D (complexify ν) V r a B)
    (h' : Budget D' (complexify ν) V' r a' B') (hn : n ≤ m)
    (hk : Kernel D κ q) (hk' : Kernel D' κ q)
    (hm : V.Models β Ψ) (hm' : V'.Models β Ψ) :
    restrictOrder hn h.solution = h'.solution := by
  refine h'.unique_physical hk' hm' ((restrict_bound hn h.solution).trans h.solves.small)
    ((h.realOdd hk hm).restrict hn) ?_ ((h.physical hk hm).restrict hn)
  rw [restrict_graphPath]
  exact h.initial

theorem Budget.graphPath_eq (h : Budget D (complexify ν) V r a B)
    (h' : Budget D' (complexify ν) V' r a' B') (hn : n ≤ m)
    (hk : Kernel D κ q) (hk' : Kernel D' κ q)
    (hm : V.Models β Ψ) (hm' : V'.Models β Ψ) :
    graphPath h.solution = graphPath h'.solution := by
  rw [← h.compatible h' hn hk hk' hm hm',restrict_graphPath]

end GsqgSingular.SlowGraph.Clock
