/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationIntervals
public import GsqgSingular.LateIterationRegular
public import GsqgSingular.LateIterationQuiet
public import GsqgSingular.LateIterationAllTraces
public import GsqgSingular.PacketBudgetCarrierMoving

@[expose] public section

/-!
# An application with shear and no exterior increments

The chosen carrier and the intrinsic nonlinearities remain in the iteration.
The zero entries are the separate slow background and exterior fields.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.TrialChoice.Responses
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open MeasureTheory Propagator LateIteration StripTimes PacketBudget
open Band (density)
open scoped ComplexConjugate

variable {α ε R c₀ d l M J : ℝ} {φ χ : ℝ → ℝ}
  {H : ℕ → ℝ} {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
  [IsProbabilityMeasure (density φ)]
  {I : Type} [TopologicalSpace I] {Z : Program w σ c₀ d H}
  {W : Z.Cell l} {D : I → Motion (nextScale l) (clockPower α)}
  (v : Responses W D)

open LateIteration.Example

variable {B : ℕ → ℝ} {t : ℝ} {n : ℕ}

set_option maxHeartbeats 2200000 in
theorem isolated (hs : Stage Z taper_window M J B t n l) :
    let BH := fun i => (D i).shearPath
    let e : exterior D ε M J := fun _ _ => 0
    let f : input D ε M J := fun _ => 0
    let S := v.iteration taper_window BH e e f
    let r := v.initial taper_window BH e e f
    let rows := v.row taper_window BH e e f
    Standard Z D M J B t n ∧
    (∀ i, Controlled (S i) (observation w σ 14) (r i) (ballPower α 14) (chargeFactor Z M B l)) ∧
    ∀ j ≤ rounds (mass M l),
      TrackedRows (Icc (-(q l ^ 2)) 0) (Q := fun i => clockAt (D i)) (rows j) ∧
      ∀ i, (rows j i).Reflects ∧ (rows j i).Derivatives ∧
        LateAnalytic.Safe (stretchAt (D i)) (f i + (rows j i).v) := by
  intro BH e f S r rows
  have hb (i : I) : ‖(D i).shearPath - BH i‖ ≤ epsilon l ^ 2 := by
    simpa only [BH,sub_self,norm_zero] using sq_nonneg (epsilon l)
  have hf (i : I) :
      ‖YoungStrip.Late.plain (clockAt (D i)).W ε M J l 14 (f i)‖ ≤ epsilon l ^ 2 := by
    have hz : YoungStrip.Late.plain (clockAt (D i)).W ε M J l 14 (f i) = 0 :=
      map_zero (YoungStrip.Late.plain (clockAt (D i)).W ε M J l 14)
    rw [hz,norm_zero]
    exact sq_nonneg _
  have hstr (i : I) := quiet_strong (clockAt (D i)) (stretchAt (D i))
    (grid J l) (cap M l) ε l 14
  have h₀ (i : I) := quiet_old (clockAt (D i)) ε M J l 14
  have h₁ : Tail w σ D M J e :=
    fun i x _ => quiet_young _ _ α l (D i).positive x
  have hB : LateAnalytic.RealTracked (P' := fun i => clockAt (D i)) (Icc (-(q l ^ 2)) 0) BH :=
    Motion.track_clock (P := fun i => clockAt (D i)) (fun i => (D i).B)
      BH (fun _ _ => rfl) v.params.shear
  obtain ⟨hstd,_,_,_,hball⟩ := hs v BH e e f hb hf hstr h₀ h₁
  refine ⟨hstd,hball,?_⟩
  exact hs.regular v BH e e f hb hf hstr h₀ h₁
    (quiet_old_tracked (fun i => clockAt (D i)) (Icc (-(q l ^ 2)) 0) ε M J l 14)
    (quiet_preserves (fun i => clockAt (D i)) ε M J l 14) hB
    (fun _ => PreparedYoung.Packet.parity_zero _) PreparedYoung.Packet.tracked_zero

end GsqgSingular.TrialChoice.Responses
