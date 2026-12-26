/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileJoin
public import GsqgSingular.EarlyEnergySelected
public import GsqgSingular.TrialChoiceJoined
public import GsqgSingular.TrialChoiceEnd
public import GsqgSingular.LateProfileShift

@[expose] public section

/-!
# The overlap with the trial tests

The late residual is tested only where the prepared old velocity
agrees with the measured one to the specified accuracy. The time of
observation in this condition is physical time.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters FrameData Selected project youngPath)
open TrialUpdate (Domain)
open TrialChoice (finiteField packet joined)
open UniformDecay (time)
open GlobalEnergy (shifted)
open LateProfile.Plane (rate)
open BareGlue (Track)
open OldField (strip)

variable {b first c C₀ : ℝ} {cap : ℕ → ℝ}

def LateTrace (a : Parameters) (B β : ℝ) (n l i : ℕ)
    (x : Domain a.α b first c a.H cap) (p : Stage b)
    (F : FrameData (a.tune 8) a.H a.lo a.hi (L b i))
    (P : ℝ → PreparedOld.Input a.α C₀ (L b i)) (Wb U : Path) : Prop :=
  let L' := shifted F.S U
  let Q' := shifted F.S (rate F.S (T b) U)
  Track (T b-F.S) 6 L' Q' ∧
  (∀ t ∈ Icc 0 (T b-F.S), finiteField a.α b β i Wb (t+F.S) (L' t)) ∧
  ∀ t ∈ Icc 0 (T b-F.S),
    F.Close P (FrameData.measured (a.tune 8) B n x (fun _ => p) i) 8 (t+F.S) →
    packet a.lower a.upper B n x p i l (t+F.S) (L' t) (Q' t)

def Joins (a : Parameters) (c C' C₀ τ β : ℝ) (φ : ℝ → ℝ) (l m : ℕ) (A : ℝ) : Prop :=
  ∀ᶠ b : ℝ in atTop, ∀ {first B : ℝ} {cap : ℕ → ℝ} {n i : ℕ}
    {Y : Domain a.α b first c a.H cap → Stage b}
    {P : C(Domain a.α b first c a.H cap × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))},
    0 < first → first ≤ 1 → L b 0 ^ (-TrialChoice.price a.α) ≤ first ^ a.α →
    0 < B → i < n →
    (∀ x, (Y x).admissible c a.H τ i) →
    Selected a C' τ B n i m Y P →
    ∀ (x : Domain a.α b first c a.H cap)
      (F : FrameData (a.tune 8) a.H a.lo a.hi (L b i)) (Wb E U : Path),
      let s := F.packet (project P x) (youngPath a B n i Y x) Wb
      let W := splice F.S E U
      F.Fitted (Y x) → 0 < F.S → F.S < T b →
      E F.S = U F.S → Wb 0 = strip φ →
      (∀ t ∈ Icc 0 (T b), EarlyEnergy.Cb 40 (Wb t) A) →
      s.Slow (a.tune 8) (L b i) (T b) →
      Track (T b) 6 Wb (time (T b) Wb) →
      s.Solution (a.tune 8) (L b i) F.S (U F.S) E →
      s.EarlyBounds (a.tune 8) (L b i) F.S E 8 →
      LateTrace a B β n l i x (Y x) F (project P x) Wb U →
      Swept a.α b i (Y x) W →
      joined a.lower a.upper B C' β φ n l i x (Y x) F.f W

end GsqgSingular.MovingProfile
end
