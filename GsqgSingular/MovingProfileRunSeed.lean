/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileSeed
public import GsqgSingular.MovingProfileFrozen
public import GsqgSingular.TrialChoiceRun

@[expose] public section

/-! # The selected packet with its actual principal and harmonic paths -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.MovingProfile

open Propagator LateGraph LateIteration
open StripTimes (nextScale)
open Band (density)
open PacketBudget (mass rounds ballPower)
open EarlyEnergy (Parameters project project_cont)
open EarlyEnergy.Stream.Joining (SheetEstimate)
open TimeChange (clock Change freq)
open Scales FrameChain
open SlowGraph (Profile Prepared continuous_slice)
open TrialChoice (Program Responses clockPower truncation energyOrder jetOrder admissibleTimes)
open TrialChoice.Responses (Column)

set_option synthInstance.maxHeartbeats 220000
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

theorem Timed.initial_run (ht : Timed a C₀ c τ b m i Y θ P F) (x : X)
    (htime : Change (F.S x) (T b) ((Y x).speed a.α i))
    (he : SheetEstimate a P₀ C₀ φ R (truncation a.α) Z.D Z.A u (L b i))
    (hφ : P₀.φ = φ) (hT : Z.Trace (L b i))
    (bg : Prepared P₀ a.C a.H C₀ a.lo a.hi R₁ j (L b i))
    (v : Responses W D)
    (hs : (D x).s = clock (T b) ((Y x).speed a.α i) (F.S x))
    (f : Column a.α e (D x) a.H a.C)
    (Bhat : C(((D x).clock a.α (energyOrder a.α) (jetOrder a.α)).Time,ℝ))
    (E₀ E₁ : Column a.α e (D x) a.H a.C → Column a.α e (D x) a.H a.C)
    (hstd : (D x).Standard w (by decide : 0 < (14:ℕ)) Z.profile (energyOrder a.α)
      (jetOrder a.α) a.H a.C (Motion.price φ a.α 14 Z.C) B δ n₁) :
    let y := v.run x a.H a.C (clock (T b) ((Y x).speed a.α i)) f Bhat E₀ E₁
    let hP := project_cont P
    let Wb := bg.family F (T_pos b) hP x
    let Zb := bg.sheet (F.frame x) (T_pos b) (continuous_slice (p := a.tune 8) (X := EarlyEnergy.project P) hP x)
    let lam := TimeChange.freq F.f (T b) (Y x).F.g
    (∀ z ≤ rounds (mass a.C (L b i)), (y.scheme.run y.row z).Reflects) →
    Controlled y.scheme (observation w σ 14) y.row (ballPower a.α 14) gain →
    LateInput a e κ K C₀ c Dg Q₀ F.f (F.S x) φ i (Y x)
      (project P x) (θ x) (y.graph Zb) Zb →
    InitialInput a e (L b i) (F.S x) φ Z.A (fun _ => 1) u Wb (y.profile Zb φ lam) := by
  intro y hP Wb Zb lam hres hctrl hlate
  have hcoeff : y.coeff = Carrier.prim a.α e W.l (nextScale (L b i)^(-40:ℝ))
      φ (truncation a.α) W.Z := by
    change Carrier.prim a.α e (D x).f (nextScale (L b i)^(-40:ℝ)) φ (truncation a.α) W.Z = _
    rw [v.freq]
  exact ht.seed x htime he hφ hT bg (D x) (v.rate_eq x).symm.le (v.interval x)
    (v.solver x) y hs rfl (fun _ => rfl) hstd hres rfl
    (v.tail x a.H a.C (clock (T b) ((Y x).speed a.α i)) f Bhat E₀ E₁)
    (v.leading x a.H a.C (clock (T b) ((Y x).speed a.α i)) f Bhat E₀ E₁)
    (by linarith only [PacketBudget.ballPower_ge a.α 14]) hctrl W.wave hcoeff hlate

end GsqgSingular.MovingProfile
end
