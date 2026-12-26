/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotionValue
public import GsqgSingular.PacketBudgetMotionTracked

@[expose] public section

/-!
# Norm, uniqueness and continuous dependence of the extracted error

The norm bound concerns all coefficients, including the zero mode.
Continuity holds on the common domain after extending each shorter
path at its initial trace.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Set
open LateIteration (Tracked)
open Horizontal Horizontal.Capped Horizontal.VerticalJet StripTimes Filter
open LateGraph (Motion Moving eta)
open LateGraph.Moving.Stretch (finiteKernel)
open PreparedYoung.Packet (series)
open Carrier.Lift.Allowance (shellPath)
open LateStart (localized pureWave pureTail)
open PV.Convolution (taper)
open Propagator (StripProfile signedProfile)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

variable {l α ε H C E c Q Ω δ : ℝ} {m p : ℕ} {φ : ℝ → ℝ}
    {Z : Carrier.Coeff} {D : coefficientData}

variable {ω a : ℝ} {w : StripProfile α ε φ} {hm : 0 < m}
    {hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q}
    {hZ : ∀ i k, Carrier.Regular ε (Z i k)}

def ResidualAt (w : StripProfile α ε φ) (hm : 0 < m)
    (hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (l H C E c ω : ℝ) (p : ℕ) (hZ : ∀ i k, Carrier.Regular ε (Z i k)) : Prop :=
  ∀ A : Motion (nextScale l) E, A.f = ω → c ≤ A.c₀ →
    ∀ (b j : ℕ) (t : (A.clock α b j).Time) x y,
      residualValue w hm hQ H C p hZ A b j t x y =
        trailingError taper (radius α 20 l) α φ (A.lam t) Z p ((A.clock α b j).r t)
          (eta (LateGraph.grid H l) (radius α 30 l) 0) x y

def IsResidual (w : StripProfile α ε φ) (hm : 0 < m)
    (hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (H C : ℝ) (p : ℕ) (hZ : ∀ i k, Carrier.Regular ε (Z i k))
    (A : Motion (nextScale l) E) (b j : ℕ)
    (U : LayerWork (A.clock α b j) l H C ε m) : Prop :=
  ‖U‖ ≤ 2 * epsilon l^3 ∧ (A.clock α b j).workMass U ≤ 4 * epsilon l^3 ∧
  ∀ t x y, workValue U x t y = residualValue w hm hQ H C p hZ A b j t x y

theorem residual_unique {A : Motion (nextScale l) E} {b j : ℕ}
    {U V : LayerWork (A.clock α b j) l H C ε m}
    (h : ∀ t x y, workValue U x t y = residualValue w hm hQ H C p hZ A b j t x y)
    (h' : ∀ t x y, workValue V x t y = residualValue w hm hQ H C p hZ A b j t x y) :
    U = V := by
  refine Capped.ext fun n => ContinuousMap.ext fun t => ?_
  exact work_coeff_eq w.width w.thin (U := U) (V := V) (t := t)
    (fun x y => (h t x y).trans (h' t x y).symm) n

theorem ResidualAt.estimate
    (hr : ResidualAt w hm hQ l H C E c ω p hZ)
    (he : EveryClock l α ε H C E c ω m p φ Z)
    (A : Motion (nextScale l) E) (hf : A.f = ω) (hc : c ≤ A.c₀) (b j : ℕ) :
    ∃! U, IsResidual w hm hQ H C p hZ A b j U := by
  obtain ⟨U,hu,hmass,hU⟩ := (he.motion A hf hc b j).2
  have hi : IsResidual w hm hQ H C p hZ A b j U :=
    ⟨hu,hmass,fun t x y => (hU t x y).trans (hr A hf hc b j t x y).symm⟩
  exact ⟨U,hi,fun _ h => residual_unique h.2.2 hi.2.2⟩

universe u
variable {F : Type u} [TopologicalSpace F] {M : F → Motion (nextScale l) E}

theorem ResidualAt.tracked
    (hr : ResidualAt w hm hQ l H C E c ω p hZ)
    (ht : TrackedAt.{u} l α ε H C E c ω m p φ taper Z)
    (h : Motion.Parametric M a) (hf : ∀ x, (M x).f = ω) (hc : ∀ x, c ≤ (M x).c₀)
    (b j : ℕ) :
    ∃ U : ∀ x, LayerWork ((M x).clock α b j) l H C ε m,
      Tracked (Icc a 0) U ∧ ∀ x, IsResidual w hm hQ H C p hZ (M x) b j (U x) := by
  obtain ⟨U,hcont,hU⟩ := (ht.motion h hf hc b j).2
  refine ⟨U,hcont,fun x => ?_⟩
  obtain ⟨hu,hMass,hu'⟩ := hU x
  exact ⟨hu,hMass,fun t X y => (hu' t X y).trans (hr (M x) (hf x) (hc x) b j t X y).symm⟩

end GsqgSingular.PacketBudget
