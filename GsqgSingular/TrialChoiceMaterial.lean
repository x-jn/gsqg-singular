/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceCoupled
public import GsqgSingular.TrialChoiceLattice
public import GsqgSingular.MovingProfileResponses

@[expose] public section

/-! # Physical estimates on the actual selected path -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open MeasureTheory Scales FrameChain Propagator
open TrialUpdate (Domain box packetRate)
open EarlyEnergy (Parameters Selected project project_cont youngPath)
open EarlyEnergy.Stream.Joining (SheetEstimate Run)
open SlowGraph (Profile Prepared continuous_slice)
open MovingProfile (Timed RowFamily LateInput LatticeRows)
open PreparedYoung (spanBox)
open PacketBudget (mass rounds ballPower taper_window)
open LateIteration (Controlled TrackedRows PlainSmall)
open Responses (clockAt stretchAt chargeFactor)
open StripTimes (epsilon q nextScale)
open Band (density)
open LateGraph (observation)
open scoped ENNReal GsqgSingular.LateGraph.Moving

set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3800000

variable {a : Parameters} {b c C₀ C' τ e R t κ K η : ℝ}
  {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile a.α e φ} {σ : Band.Scales (a.α-1) R e}
  {J B : ℕ → ℝ} {Z : Program w σ a.c η J} {n' : ℕ}

def material (a : Parameters) (w : StripProfile a.α e φ) (σ : Band.Scales (a.α-1) R e)
    (Z : Program w σ a.c η J) (c C' τ κ K : ℝ) (hr : a.c ≤ 1)
    (B : ℕ → ℝ) (t : ℝ) (n' : ℕ) : Prop :=
  let Φ := slowProfile a.lower a.upper σ w.bump
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ (Dg Q₀ R₁ : ℝ) (j : ℕ),
    1 ≤ Dg ∧ 1 ≤ Q₀ ∧ 1 ≤ R₁ ∧ PreparedYoung.Slow.reserve a.hi 14 ≤ R₁ ∧ 15 ≤ j ∧
    ∀ᶠ b : ℝ in atTop, ∀ {first B₀ : ℝ} {cap : ℕ → ℝ} {n i : ℕ}
      {Y : Domain a.α b first c a.H cap → Stage b}
      {P : C(Domain a.α b first c a.H cap × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))},
      0 < first → first ≤ 1 → L b 0 ^ (-price a.α) ≤ first ^ a.α →
      0 < B₀ → i < n → FrameChain.Family Y → ∀ had : ∀ x, (Y x).admissible c a.H τ i,
      Selected a C' τ B₀ n i 8 Y P →
      ∀ (bg : Prepared Φ a.C a.H C₀ a.lo a.hi R₁ j (L b i))
        (W : Z.Cell (L b i))
        (F : RowFamily a b i (Domain a.α b first c a.H cap)),
        F.f = W.l → ∀ (hf : F.f ∈ Icc a.lo a.hi)
        (h : Timed a C₀ c τ b 8 i Y (youngPath a B₀ n i Y) P F) (hb : admissibleTimes a c τ b)
        (u : Components hb had hf h hr bg (energyOrder a.α) (jetOrder a.α))
        (v : Responses W (hb.motion had hf h hr)),
        let D := hb.motion had hf h hr
        let Bh := hb.shearHat had hf h hr
        let tc := fun x => TimeChange.clock (T b) ((Y x).speed a.α i)
        let y := fun x => v.run x a.H a.C (tc x) (u.f x) (Bh x) (u.E₀ x) (u.E₁ x)
        let Zb := fun x => bg.sheet (F.frame x) (T_pos b) (continuous_slice (project_cont P) x)
        Responses.Standard Z D a.C a.H B t n' →
        (∀ x, PlainSmall (stretchAt (D x)) (u.f x) (1/128)) →
        (∀ x, Controlled (y x).scheme (observation w σ 14) (y x).row
          (ballPower a.α 14) (chargeFactor Z a.C B (L b i))) →
        (∀ z ≤ rounds (mass a.C (L b i)),
          TrackedRows (spanBox (L b i)) (Q := fun x => clockAt (D x))
            (fun x => (y x).scheme.run (y x).row z) ∧
          ∀ x, ((y x).scheme.run (y x).row z).Reflects ∧
            ((y x).scheme.run (y x).row z).Derivatives ∧
            LateAnalytic.Safe (stretchAt (D x)) (u.f x + ((y x).scheme.run (y x).row z).v)) →
        ∀ x, LateInput a e κ K C₀ c Dg Q₀ F.f (F.S x) φ i (Y x) (project P x)
          (youngPath a B₀ n i Y x) ((y x).graph (Zb x)) (Zb x)

end GsqgSingular.TrialChoice
