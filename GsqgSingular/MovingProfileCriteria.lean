/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileSplice
public import GsqgSingular.MovingProfileStage
public import GsqgSingular.OldFlowData
public import GsqgSingular.TrialChoiceApply

@[expose] public section

/-!
# Simultaneous physical profiles on a trial domain

The interval cut and both normalized profiles vary with the point in
the trial domain. Hypotheses on the scalar and graph are pointwise
except for this joint continuity. No continuity assumptions on the
central matrices or their derivatives are imposed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open TimeChange (freq longitudinal transverse)
open StripTimes (epsilon nextScale)
open PacketBudget (radius)
open GraphLevel (signedDensity scalarPath Admissible Event)
open OldFlow (Crossing NextGraph)
open OldField (strip)
open TrialInitial (High Bounded)
open StripMollify (Slice)
open TrialUpdate (Domain)
open TrialChoice (Unscaled central Selects)

variable {α R e lo hi κ K b first c C τ c₀ C₀ c₁ m D M f a : ℝ} {φ : ℝ → ℝ}
  {i : ℕ} {p : Stage b} {J H' cap : ℕ → ℝ} {U E Wb : Path}

def Before (α l a M : ℝ) (φ : ℝ → ℝ) (J H' : ℕ → ℝ) (E Wb : Path) : Prop :=
  (∀ t ∈ Icc 0 a, ∀ z, |E t z-Wb t z| ≤ epsilon l^2) ∧
  (∀ t ∈ Icc 0 a, ∀ z : Point, |z.1| ≤ radius α 20 l →
    |Wb t z-strip φ z| ≤ epsilon l^2) ∧
  (∀ t ∈ Icc 0 a, Slice (E t)) ∧ Bounded 9 (E 0) J ∧ High l H' J (E 0) ∧
  (∀ t ∈ Icc 0 a, ContDiff ℝ (4:ℕ) (E t)) ∧
  ∀ t ∈ Icc 0 a, ∀ z, ‖fderiv ℝ (E t) z‖ ≤ M

def After (α e κ K c₀ C C₀ c₁ m D f a : ℝ) (φ : ℝ → ℝ) (i : ℕ) (p : Stage b)
    (O : ℝ → PreparedOld.Input α C₀ (L b i)) (θ U : Path) : Prop :=
  let l := L b i
  let v := p.speed α i
  let lam := TimeChange.freq f (T b) p.F.g
  let S := FirstScale.duration c₀ f (nextScale l)
  let I := Icc a (T b)
  ∃ (μ : ℝ) (u : ℝ → ℂ) (Z : Event → ℝ) (F : Path),
    Band.SmoothWave e φ (α-1) f μ u ∧ Band.JetBound e u 1 K ∧
    (∀ x ∈ Band.I e, κ ≤ (u x).re) ∧
    Admissible e I (signedDensity φ) Z ∧ EqOn U (scalarPath (signedDensity φ) lam Z) I ∧
    globalPacket e D l a (T b) S f v lam Z ∧ packetLocal α e l a (T b) S f v lam Z u ∧
    (∀ t ∈ I, Integrable (θ t) ∧
      PreparedYoung.size (θ t) ≤ PreparedYoung.sourceMass c₁ l) ∧
    lateResidual α l a (T b) m v (longitudinal p.F) (transverse p.F)
      (fields α m C₀ C l lam O θ) U F ∧
    (∀ t ∈ I, Slice (U t)) ∧ ∀ t ∈ I, ContDiff ℝ (4:ℕ) (U t)

def OnRows (α b first c C τ e κ K c₀ C₀ c₁ m D M : ℝ)
    (φ : ℝ → ℝ) (cap J H' : ℕ → ℝ)
    (r : ℕ → Domain α b first c C cap → Stage b → ℝ → Path → Prop)
    (i : ℕ) (lo hi : ℝ) : Prop :=
  let X := Domain α b first c C cap
  ∀ y : X → Stage b, Family y → (∀ x, (y x).admissible c C τ i) →
    ∃ (f : ℝ) (a : X → ℝ) (E U : X → Path),
      f ∈ Icc lo hi ∧ Continuous a ∧ (∀ x, Crossing α τ f i (y x) (a x)) ∧
      (∀ x, E x (a x) = U x (a x)) ∧
      Joint 1 (fun x t => E x (a x*t)) ∧
      Joint 1 (fun x t => U x (a x+(T b-a x)*t)) ∧
      ∀ x, let W := splice (a x) (E x) (U x)
           ∃ (O : ℝ → PreparedOld.Input α C₀ (L b i)) (θ Wb : Path),
             Before α (L b i) (a x) M φ J H' (E x) Wb ∧
             After α e κ K c₀ C C₀ c₁ m D f (a x) φ i (y x) O θ (U x) ∧
             (Swept α b i (y x) W → NextGraph α (T b) e K κ c₀ f φ (y x) i W →
                r i x (y x) f W)

end GsqgSingular.MovingProfile
end
