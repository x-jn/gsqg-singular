/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphIteration
public import GsqgSingular.Horizontal.LatticePhysical

@[expose] public section

/-!
# Physical identification of the self-induced potential

The plane graph kernel from the singular integral expansion is evaluated
on the same Fourier series that occurs in the Picard iteration. Only the
values on the vertical domain enter the identity.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T ε r : ℝ} {m : ℕ} {C : Clock T} {G : Grid} {E : Set ℝ} [CompactSpace E]
    {q : ℝ → ℝ} {f : Field} {t : Time T} {κ : ℝ → ℝ → ℝ}
    {u : C.Paths G (domain ε) m}

theorem synth_clock {W : Weights (Time T)} (ν : C(Time T, ℂ))
    (v : Space G ∞ W E m) (x : ℝ) (t : Time T) :
    synth G ∞ W E m x t ((clock G ∞ W E m ν).map v) =
      ν t • synth G ∞ W E m x t v := by
  rw [← (synth_hasSum ((clock G ∞ W E m ν).map v) x t).tsum_eq,
    ← (synth_hasSum v x t).tsum_eq, ← (synth_hasSum v x t).summable.tsum_const_smul]
  refine tsum_congr fun j => ?_
  rw [wave, wave, clock_coeff, smul_comm _ (ν t)]

theorem represents_up (h : Represents u t f) : Represents (up u) t f := by
  intro x hx
  rw [synth_up]
  exact h x hx

theorem evaluation_eq (v : C.Paths G (domain ε) m) (t : Time T)
    (x : ℝ) (y : domain ε) :
    evaluation G C.weights m x t y v =
      value 0 (synth G ∞ C.weights (domain ε) m x t v) y.val := by
  rw [value, Horizontal.Compactness.rep_of_mem _ y.property, component_eq _ _ (Nat.zero_le m)]
  rfl

theorem eval_represents (h : Represents u t f) (x : Point) (hx : x.2 ∈ domain ε) :
    evaluation G C.weights m x.1 t ⟨x.2,hx⟩ u = (f x : ℂ) := by
  rw [evaluation_eq]
  exact h x hx


theorem selfPart_eval (D : KernelData ε m) (ν : C(Time T, ℂ))
    (hq : D.q = fun y => (q y : ℂ)) (hκ : GraphKernel.Agrees κ D.α D.c D.χ)
    (hs : C.distortion^m*r ≤ 1/32) (hu : ‖u‖ ≤ r)
    (hf : Measurable f) (hrep : Represents u t f) (x : Point) (hx : x.2 ∈ domain ε) :
    evaluation G C.weights m x.1 t ⟨x.2,hx⟩ (selfPart D ν u) =
      ν t * ((GraphLevel.graphPotential κ (C.scale t) q f x -
        GraphLevel.graphPotential κ (C.scale t) q 0 x : ℝ) : ℂ) := by
  have h := graph_physical D hq hκ (fun _ => le_rfl) (promote_ball hs hu)
    hf (represents_up hrep) x hx
  rw [selfPart, evaluation, ContinuousLinearMap.comp_apply, synth_down,
    synth_clock, map_smul, smul_eq_mul]
  exact congrArg (ν t * ·) h

theorem increment_eval (D : KernelData ε m) (ν : C(Time T, ℂ)) (V : Rows C G ε m)
    (hq : D.q = fun y => (q y : ℂ)) (hκ : GraphKernel.Agrees κ D.α D.c D.χ)
    (hs : C.distortion^m*r ≤ 1/32) (hu : ‖u‖ ≤ r)
    (hf : Measurable f) (hrep : Represents u t f) (x : Point) (hx : x.2 ∈ domain ε) :
    evaluation G C.weights m x.1 t ⟨x.2,hx⟩ (increment D ν V u) =
      ν t * ((GraphLevel.graphPotential κ (C.scale t) q f x -
        GraphLevel.graphPotential κ (C.scale t) q 0 x : ℝ) : ℂ) +
      ∑ i ∈ Finset.range V.degree, evaluation G C.weights m x.1 t ⟨x.2,hx⟩ (V.row i) *
        (f x : ℂ) ^ (i+1) := by
  rw [increment, map_add, selfPart_eval D ν hq hκ hs hu hf hrep x hx,
    evaluation_polynomial]
  simp only [eval_represents hrep x hx]

end GsqgSingular.SlowGraph.Clock
