/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileRunSeed

@[expose] public section

/-!
# The common family used by both halves of the strip

The control and transport estimates are read on the same selected
lattice paths. The terminal high-order thresholds are chosen before
the trial family, as in the joining estimate.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.MovingProfile

open Propagator LateGraph LateIteration
open StripTimes (q nextScale)
open Band (density)
open PacketBudget (mass rounds ballPower)
open EarlyEnergy (Parameters project project_cont)
open EarlyEnergy.Stream.Joining (SheetEstimate Run)
open TimeChange (clock Change)
open Scales FrameChain
open SlowGraph (Profile Prepared continuous_slice)
open TrialChoice (Program Responses clockPower truncation energyOrder jetOrder admissibleTimes)
open TrialChoice.Responses (Column)

set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

variable {a : Parameters} {e R K b τ δ gain c κ C₀ η R₁ Dg Q₀ : ℝ}
  {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {m n j i n₁ : ℕ} {w : StripProfile a.α e φ} {σ : Band.Scales (a.α-1) R e}
  {B u J : ℕ → ℝ} {P₀ : Profile a.α e n}
  {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
  {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
  {F : RowFamily a b i X}
  {Z : Program w σ a.c η J} {W : Z.Cell (L b i)}
  {D : X → Motion (nextScale (L b i)) (clockPower a.α)}

theorem Timed.runs (ht : Timed a C₀ c τ b m i Y θ P F)
    (htime : ∀ x, Change (F.S x) (T b) ((Y x).speed a.α i))
    (he : SheetEstimate a P₀ C₀ φ R (truncation a.α) Z.D Z.A u (L b i))
    (hφ : P₀.φ = φ) (hT : Z.Trace (L b i))
    (bg : Prepared P₀ a.C a.H C₀ a.lo a.hi R₁ j (L b i))
    (v : Responses W D)
    (hs : ∀ x, (D x).s = clock (T b) ((Y x).speed a.α i) (F.S x))
    (f : ∀ x, Column a.α e (D x) a.H a.C)
    (Bhat : ∀ x, C(((D x).clock a.α (energyOrder a.α) (jetOrder a.α)).Time,ℝ))
    (E₀ E₁ : ∀ x, Column a.α e (D x) a.H a.C → Column a.α e (D x) a.H a.C)
    (hstd : ∀ x, (D x).Standard w (by decide : 0 < (14:ℕ)) Z.profile (energyOrder a.α)
      (jetOrder a.α) a.H a.C (Motion.price φ a.α 14 Z.C) B δ n₁) :
    let t := fun x => clock (T b) ((Y x).speed a.α i)
    let y := fun x => v.run x a.H a.C (t x) (f x) (Bhat x) (E₀ x) (E₁ x)
    let hP := project_cont P
    let Wb := bg.family F (T_pos b) hP
    let Zb := fun x => bg.sheet (F.frame x) (T_pos b) (continuous_slice (p := a.tune 8) (X := EarlyEnergy.project P) hP x)
    let lam := fun x => TimeChange.freq F.f (T b) (Y x).F.g
    (∀ x, Controlled (y x).scheme (observation w σ 14) (y x).row (ballPower a.α 14) gain) →
    (∀ z ≤ rounds (mass a.C (L b i)),
      TrackedRows (Icc (-(q (L b i)^2)) 0)
        (Q := fun x => (D x).clock a.α (energyOrder a.α) (jetOrder a.α)) (fun x => (y x).scheme.run (y x).row z) ∧
      ∀ x, ((y x).scheme.run (y x).row z).Reflects ∧
        ((y x).scheme.run (y x).row z).Derivatives ∧
        LateAnalytic.Safe ((D x).stretch a.α (energyOrder a.α) (jetOrder a.α))
          (f x + ((y x).scheme.run (y x).row z).v)) →
    (∀ x, LateInput a e κ K C₀ c Dg Q₀ F.f (F.S x) φ i (Y x)
      (project P x) (θ x) ((y x).graph (Zb x)) (Zb x)) →
    ∃ s : ∀ x : X, Run a.α e a.C a.H (L b i)
        ((D x).clock a.α (energyOrder a.α) (jetOrder a.α)) 14 (truncation a.α),
      (∀ x, (s x).clock = t x) ∧
      Tracked (Icc (-(q (L b i)^2)) 0)
        (Q := fun x => (D x).clock a.α (energyOrder a.α) (jetOrder a.α)) (fun x => (atEnd (s x)).v) ∧
      ∀ x, (atEnd (s x)).Derivatives ∧
           LateInput a e κ K C₀ c Dg Q₀ F.f (F.S x) φ i (Y x) (project P x)
             (θ x) ((s x).graph (Zb x)) (Zb x) ∧
           InitialInput a e (L b i) (F.S x) φ Z.A (fun _ => 1) u (Wb x)
             ((s x).profile (Zb x) φ (lam x)) := by
  intro t y hP Wb Zb lam hctrl hdy hlate
  obtain ⟨htr,hr⟩ := dynamics_tests (a := a) D y f hdy
  refine ⟨y,fun _ => rfl,htr,?_⟩
  intro x
  exact ⟨(hr x).1,hlate x,ht.initial_run x (htime x) he hφ hT bg v (hs x) (f x)
    (Bhat x) (E₀ x) (E₁ x) (hstd x) (hr x).2.1 (hctrl x) (hlate x)⟩

end GsqgSingular.MovingProfile
end
