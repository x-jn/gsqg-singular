/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceClock
public import GsqgSingular.LateGraphParametric

@[expose] public section

/-! # Joint parameter limits of the two motion coefficients -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open Scales FrameChain
open StripTimes (nextScale q exponent)
open TimeChange (Late clock physical transverse)
open FirstScale (duration)
open Propagator (extendLeft)
open LateGraph (Motion)
open ClockContinuity (Coefficients pull ratio lam vel first oldTime)
open OldFlow (Crossing)

variable {α c₀ b f C : ℝ} {i : ℕ} {X : Type*} [TopologicalSpace X]
  {Y : X → Stage b} {a : X → ℝ}

variable (h : timed α c₀ f C i Y a) (hL : 1 ≤ nextScale (L b i))
  (hr : c₀ ∈ Ioc (0:ℝ) 1) (hf : 0 < f)

theorem timed.parametric
    (hc : Coefficients α (q (L b i)*H b i) f (q (L b i))
      (fun x => (Y x).F) (fun x => (Y x).ref) a) :
    Continuous a ∧ Continuous (fun x => (h.graph hL hr hf x).s) ∧
    Motion.Parametric (h.graph hL hr hf) (-(q (L b i)^2)) := by
  refine ⟨hc.change.start,?_,fun x => (h.graph hL hr hf x).start,?_,?_⟩
  · have hi := hc.change.initial
    rw [coeff_speed] at hi
    exact hi
  · intro x
    simp only [h.scale hL hr hf]
    exact ClockContinuity.uniform_time (u := pull α (q (L b i)*H b i)
      (fun x => (Y x).F) a (lam f (fun x => (Y x).F))) hc.frequency
      (show Tendsto (fun z : X => z) (𝓝 x) (𝓝 x) from tendsto_id)
  · intro x
    simp only [h.shear hL hr hf]
    exact ClockContinuity.uniform_time (u := ratio α (q (L b i)*H b i)
      (fun x => (Y x).F) a (fun x => (Y x).ref)) hc.B
      (show Tendsto (fun z : X => z) (𝓝 x) (𝓝 x) from tendsto_id)

end GsqgSingular.TrialChoice
