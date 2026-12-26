/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateWeighted
public import GsqgSingular.LateIterationSpace
public import GsqgSingular.LateGraphCost

@[expose] public section

/-!
# The old exterior term on the full moving lattice

The relevant estimate is for a difference of two compositions.
A time multiplier is placed on the difference before taking norms.
In particular the minimum graph allowance does not occur in the bound.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

open Set Filter
open scoped ENNReal
namespace GsqgSingular.PreparedOld.Late
open Horizontal Horizontal.VerticalJet
open LateGraph (Moving Observation)
open scoped GsqgSingular.LateGraph.Moving
open LateIteration (Parity Tracked)
open YoungStrip.Late (plain)
open StripTimes (epsilon nextScale)

abbrev Graph (P : Moving) (ε C H l : ℝ) (m : ℕ) :=
  YoungStrip.Late.Graph P.W ε C H l m

def Control (P : Moving) (ε C H l : ℝ) (m : ℕ)
    (g : Graph P ε C H l m → Graph P ε C H l m) : Prop :=
  (∀ u, ‖plain P.W ε C H l m u‖ ≤ 1/32 → Parity (-1) u → Parity 1 (g u)) ∧
  ∃ D : ℝ, 0 ≤ D ∧ D ≤ epsilon l ^ 2 ∧ P.yCost m * D ≤ epsilon l ^ 2 ∧
    P.yCost m * D * P.jetCost m ≤ epsilon l ^ 2 ∧
    ∀ u v, ‖plain P.W ε C H l m u‖ ≤ 1/32 → ‖plain P.W ε C H l m v‖ ≤ 1/32 →
      ‖g u - g v‖ ≤ D * ‖u-v‖

def ContinuousFamily {A : Type*} [TopologicalSpace A] (I : Set ℝ) [CompactSpace I]
    (Q : A → Moving) (ε C H l : ℝ) (m : ℕ)
    (g : ∀ a, Graph (Q a) ε C H l m → Graph (Q a) ε C H l m) : Prop :=
  ∀ v : ∀ a, Graph (Q a) ε C H l m, Tracked I (Q := Q) v →
    (∀ a, ‖plain (Q a).W ε C H l m (v a)‖ ≤ 1/32) →
      Tracked I (Q := Q) (fun a => g a (v a))

theorem ContinuousFamily.tracked {A : Type*} [TopologicalSpace A]
    {I : Set ℝ} [CompactSpace I] {Q : A → Moving} {ε C H l : ℝ} {m : ℕ}
    {g : ∀ a, Graph (Q a) ε C H l m → Graph (Q a) ε C H l m}
    (h : ContinuousFamily I Q ε C H l m g)
    {v : ∀ a, Graph (Q a) ε C H l m} (hv : Tracked I (Q := Q) v)
    (hu : ∀ a, ‖plain (Q a).W ε C H l m (v a)‖ ≤ 1/32) :
    Tracked I (Q := Q) (fun a => g a (v a)) := h v hv hu

namespace Control
variable {P : Moving} {ε C H l δ : ℝ} {m : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : Graph P ε C H l m → Graph P ε C H l m} (h : Control P ε C H l m g)
    (O : Observation (domain ε) m F)
    {u v : Graph P ε C H l m} (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32)
    (hv : ‖plain P.W ε C H l m v‖ ≤ 1/32)

include h hu
theorem parity (hr : Parity (-1) u) : Parity 1 (g u) := h.1 _ hu hr

include hv
theorem norm_le : ‖g u - g v‖ ≤ epsilon l ^ 2 * ‖u-v‖ := by
  obtain ⟨D,_,hs,_,_,hg⟩ := h.2
  exact (hg u v hu hv).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

theorem initial : P.Y O (g u - g v) ≤ epsilon l ^ 2 * ‖u-v‖ := by
  obtain ⟨D,_,_,hs,_,hg⟩ := h.2
  refine (P.Y_upper O _).trans ((mul_le_mul_of_nonneg_left (hg u v hu hv)
    (P.yCost_pos m).le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem difference : P.Y O (g u - g v) ≤ epsilon l ^ 2 * (P.Z O).mass (u-v) := by
  obtain ⟨D,hD,_,_,hs,hg⟩ := h.2
  refine (P.Y_upper O _).trans ((mul_le_mul_of_nonneg_left
    ((hg u v hu hv).trans (mul_le_mul_of_nonneg_left (P.Z_compare O _).2 hD))
    (P.yCost_pos m).le).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs ((P.Z O).mass_nonneg _)

omit hu hv in
theorem lip (hδ : epsilon l ^ 2 ≤ δ / nextScale l)
    (hu' : ‖plain P.W ε C H l m u‖ ≤ 1/32) (hv' : ‖plain P.W ε C H l m v‖ ≤ 1/32) :
    P.Y O (g u - g v) ≤ δ / nextScale l * (P.Z O).mass (u-v) :=
  (h.difference O hu' hv').trans (mul_le_mul_of_nonneg_right hδ ((P.Z O).mass_nonneg _))

omit hu hv in
theorem start {f w : Graph P ε C H l m}
    (hf : ‖plain P.W ε C H l m f‖ ≤ 1/32)
    (hfw : ‖plain P.W ε C H l m (f+w)‖ ≤ 1/32)
    (hw : ‖w‖ ≤ (epsilon l)⁻¹) :
    P.Y O (g (f+w) - g f) ≤ epsilon l := by
  refine (h.initial O hfw hf).trans ?_
  rw [add_sub_cancel_left]
  have hp : 0 < epsilon l := Real.exp_pos _
  refine (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq ?_
  rw [sq,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]

end Control
end GsqgSingular.PreparedOld.Late
