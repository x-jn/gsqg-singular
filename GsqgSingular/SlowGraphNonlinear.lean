/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphScale
public import GsqgSingular.Horizontal.LatticeGraph
public import GsqgSingular.Horizontal.LatticeTime

@[expose] public section

/-!
# The nonlinear self-induced potential for the slow equation

The kernel is evaluated at the physical scale and uses the complete
integer lattice. The only loss for estimating it in the running-minimum
norm is a power of the scale distortion on each input. After summation
the Lipschitz constant contains just one such power.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T ε r : ℝ} {m : ℕ} {C : Clock T} {G : Grid}

theorem promote_ball (hs : C.distortion^m*r ≤ 1/32) {E : Set ℝ} [CompactSpace E]
    {x : C.Paths G E m} (hx : ‖x‖ ≤ r) : ‖up x‖ ≤ 1/32 :=
  (norm_up x).trans ((mul_le_mul_of_nonneg_left hx (pow_nonneg C.distortion_pos.le _)).trans hs)

theorem up_sub {E : Set ℝ} [CompactSpace E] (x y : C.Paths G E m) :
    up (x-y) = up x - up y := map_sub (C.promote G E m).map x y

theorem down_sub {E : Set ℝ} [CompactSpace E] (x y : C.PhysicalPaths G E m) :
    down (x-y) = down x - down y := map_sub (C.reduce G E m).map x y

def geometric (m : ℕ) : ℝ :=
  Series.majorant (m+1) ((2:ℝ)^m * 8) 8 (1/32)

theorem geometric_nonneg (m : ℕ) : 0 ≤ geometric m := by
  unfold geometric Series.majorant
  exact tsum_nonneg fun _ => by positivity

theorem geometric_eq (b : ℝ) (m : ℕ) :
    Series.majorant (m+1) (b*2^m*8) 8 (1/32) = b * geometric m := by
  unfold geometric Series.majorant
  rw [← tsum_mul_left]
  exact tsum_congr fun _ => by ring

variable (D : KernelData ε m) (ν : C(Time T, ℂ))

def selfCost (C : Clock T) := ‖ν‖ * (D.cost * geometric m) * C.distortion^m

theorem selfCost_nonneg (C : Clock T) : 0 ≤ selfCost D ν C :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg D.cost_nonneg (geometric_nonneg _)))
    (pow_nonneg C.distortion_pos.le _)

def selfPart (u : C.Paths G (domain ε) m) : C.Paths G (domain ε) m :=
  down ((clock G ∞ C.physical (domain ε) m ν).map
    (((graph G C.physical D (fun _ => le_rfl)).series ∞).sum (up u)))

@[simp] theorem selfPart_zero :
    selfPart D ν (0 : C.Paths G (domain ε) m) = 0 := by
  unfold selfPart up down
  rw [map_zero, Series.sum_zero (by rfl), map_zero, map_zero]

theorem selfPart_lipschitz (hs : C.distortion^m*r ≤ 1/32)
    {x y : C.Paths G (domain ε) m} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖selfPart D ν x - selfPart D ν y‖ ≤ selfCost D ν C * ‖x-y‖ := by
  let M := clock G ∞ C.physical (domain ε) m ν
  have h := (graph G C.physical D (fun _ => le_rfl)).lipschitz
    (by norm_num : (8:ℝ)*(1/32) < 1) (promote_ball hs hx) (promote_ball hs hy)
  rw [geometric_eq, ← up_sub] at h
  unfold selfPart
  rw [← down_sub, ← map_sub]
  refine (norm_down _).trans ((M.bound_apply _).trans ?_)
  have h' := h.trans (mul_le_mul_of_nonneg_left (norm_up (x-y))
    (mul_nonneg D.cost_nonneg (geometric_nonneg m)))
  refine (mul_le_mul_of_nonneg_left h' (norm_nonneg ν)).trans_eq ?_
  rw [selfCost]
  ring

end GsqgSingular.SlowGraph.Clock
