/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileLateInput
public import GsqgSingular.MovingProfileTime
public import GsqgSingular.MovingProfileInitial
public import GsqgSingular.SlowGraphSamples
public import GsqgSingular.TrialChoiceEnd

@[expose] public section

/-!
# Late graph inputs relative to a selected projection

The trace estimates, when available above an order-dependent threshold,
must hold for the same terminal scalar and the same slow profile. The
domain of the actual trial is quantified only after the scale.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters Selected order project youngPath)
open EarlyEnergy.Stream.Joining (Initial InitialBounds)
open TrialUpdate (Domain packetRate)
open TimeChange (freq longitudinal transverse)
open StripTimes (nextScale)
open GraphLevel (signedDensity scalarPath Admissible Event)
open SlowGraph (Profile Prepared continuous_slice)
open LateProfile (halfPeriod)
open LateProfile.Plane (Samples Overlap copy)

variable {e b c first : ℝ} {cap : ℕ → ℝ} {N : ℕ}

def Raw (a : Parameters) (c C' τ e κ K : ℝ) (φ : ℝ → ℝ) (m : ℕ)
    (P₀ : Profile a.α e N) (A : ℕ → ℝ) : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ (Dg Q₀ R : ℝ) (j : ℕ) (B₀ r : ℕ → ℝ),
    1 ≤ Dg ∧ 1 ≤ Q₀ ∧ 1 ≤ R ∧ N ≤ j ∧ (∀ k, 0 ≤ B₀ k) ∧
    ∀ᶠ b : ℝ in atTop, ∀ {first B : ℝ} {cap : ℕ → ℝ} {n i : ℕ}
      {Y : Domain a.α b first c a.H cap → Stage b}
      {P : C(Domain a.α b first c a.H cap × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))},
      0 < first → first ≤ 1 → L b 0 ^ (-TrialChoice.price a.α) ≤ first ^ a.α →
      0 < B → i < n → FrameChain.Family Y → (∀ x, (Y x).admissible c a.H τ i) →
      Selected a C' τ B n i m Y P →
      ∀ h : Prepared P₀ a.C a.H C₀ a.lo a.hi R j (L b i),
      let X := Domain a.α b first c a.H cap
      ∃ f ∈ Icc a.lo a.hi, ∀ F : RowFamily a b i X, F.f = f →
        Timed a C₀ c τ b m i Y (youngPath a B n i Y) P F →
        let hP := EarlyEnergy.project_cont P
        let Wb := h.family F (T_pos b) hP
        let Zb := fun x => h.sheet (F.frame x) (T_pos b) (continuous_slice hP x)
        let lam := fun x => TimeChange.freq F.f (T b) (Y x).F.g
        let size := halfPeriod a.H (L b i)
        ∃ Z : X → Event → ℝ,
          Samples e (fun z : X × Icc (0:ℝ) 1 => lam z.1)
            (sampleTime F) (fun z => Z z.1) ∧
          ∀ x, let U := scalarPath (signedDensity φ) (lam x) (copy size (Z x) (Zb x))
               LateInput a e κ K C₀ c Dg Q₀ F.f (F.S x) φ i (Y x) (project P x)
                 (youngPath a B n i Y x) (Z x) (Zb x) ∧
               InitialInput a e (L b i) (F.S x) φ A B₀ r (Wb x) U

end GsqgSingular.MovingProfile
end
