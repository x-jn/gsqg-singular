/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateMoving

@[expose] public section

/-!
# Exact agreement on overlaps of moving time windows
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped MeasureTheory
open PreparedYoung (packetGrid)
open PacketBudget (cap)
open LateGraph (Moving)
open scoped ComplexConjugate Real

namespace Late

variable {ε α C H l T D D' : ℝ} {m : ℕ}

section
variable {Y Y' : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Y'] [CompactSpace Y']
    {G : Grid} {K K' : ℝ≥0∞}
    {W : Weights Y} {W' : Weights Y'}
    {u : Space G K W (domain ε) m} {v : Space G K' W' (domain ε) m}
    {s : Y} {t : Y'} {y : domain ε}

/-- The time domains, radii, caps and allowances may be different. -/
theorem eval_eq_of_atoms (h : ∀ j, atom u s y j = atom v t y j) (x : ℝ) :
    eval G K W m x s y u = eval G K' W' m x t y v := by
  rw [← (eval_hasSum u s y x).tsum_eq,← (eval_hasSum v t y x).tsum_eq]
  exact tsum_congr fun j => by rw [h]

theorem atoms_eq_of_cell (h : ∀ x, |x| ≤ π*G.N →
    eval G K W m x s y u = eval G K' W' m x t y v) (j : ℤ) :
    atom u s y j = atom v t y j := by
  rw [eval_inverse,eval_inverse]
  refine congrArg ((G.period : ℂ)⁻¹ * ·) (setIntegral_congr_fun measurableSet_Icc ?_)
  intro x hx
  have hh : |x| ≤ G.period / 2 := abs_le.mpr hx
  have hf : G.period/2 = π*G.N := by unfold Grid.period; ring
  exact congrArg (phase G (-j) x * ·) (h x (hh.trans_eq hf))

theorem coeff_eq_of_atoms (he : 0 < ε) (he' : ε ≤ 1/10)
    (h : ∀ y j, atom u s y j = atom v t y j) (j : ℤ) :
    coeff u j s = coeff v j t :=
  coord_zero_injective _ _ (domain_geometry he he').1 (domain_geometry he he').2
    (ContinuousMap.ext (fun y => h y j))

end

namespace MovingEstimates

variable {X : Type*} [TopologicalSpace X] {P Q : Moving} {a : X → Path} {z : X}
    {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
    {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m}
    {τ' : X → Q.Time → Icc 0 T} {L' U' : X → Q.Time → ℝ}
    {g' : X → Graph Q.W ε C H l m → Graph Q.W ε C H l m}
    (h : MovingEstimates P ε α C H l D m a τ L U g)
    (h' : MovingEstimates Q ε α C H l D' m a τ' L' U' g')
    {u : Graph P.W ε C H l m} {v : Graph Q.W ε C H l m}
    (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32)
    (hv : ‖plain Q.W ε C H l m v‖ ≤ 1/32)
    {s : P.Time} {t : Q.Time}
    (ht : τ z s = τ' z t) (hL : L z s = L' z t) (hU : U z s = U' z t)

include h h' hu hv ht hL hU

/-- Local reality of the first input suffices. Equality of the resulting
atoms follows from the true trace on one complete Fourier cell. -/
theorem atom_compatible (y : domain ε) (hr : ∀ j, atom u s y (-j) = conj (atom u s y j))
    (he : ∀ j, atom u s y j = atom v t y j) (j : ℤ) :
    atom (g z u) s y j = atom (g' z v) t y j := by
  have hr' : ∀ j, atom v t y (-j) = conj (atom v t y j) :=
    fun j => by rw [← he,← he,hr]
  refine atoms_eq_of_cell ?_ j
  intro x hx
  have e := (h.2.2.2.2.2 z u hu s y hr).2 x hx
  have e' := (h'.2.2.2.2.2 z v hv t y hr').2 x hx
  dsimp only at e e'
  rw [e,e',ht,hL,hU,eval_eq_of_atoms he]

/-- Uniqueness extends to all jets by unique differentiability on the
two closed bands. There is no extension ambiguity at their endpoints. -/
theorem coeff_compatible (he : 0 < ε) (he' : ε ≤ 1/10)
    (hr : ∀ y j, atom u s y (-j) = conj (atom u s y j))
    (hv' : ∀ j, coeff u j s = coeff v j t) (j : ℤ) :
    coeff (g z u) j s = coeff (g' z v) j t := by
  refine coeff_eq_of_atoms he he' (fun y =>
    h.atom_compatible h' hu hv ht hL hU y (hr y) ?_) j
  intro i
  rw [atom,atom,hv']

end MovingEstimates
end Late
end GsqgSingular.YoungStrip

