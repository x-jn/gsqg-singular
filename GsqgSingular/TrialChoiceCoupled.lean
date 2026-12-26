/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceExteriors
public import GsqgSingular.TrialChoiceRun
public import GsqgSingular.LateIterationRegular

@[expose] public section

/-! # Simultaneous control and regularity for the corrected physical packet -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open Scales FrameChain
open EarlyEnergy (Parameters youngPath)
open MovingProfile (RowFamily Timed)
open PreparedYoung (spanBox)
open PreparedYoung.Window (clock inverse original)
open TrialUpdate (Domain box packetRate)
open PacketBudget (cap radius)
open LateGraph (grid)
open Horizontal.VerticalJet (domain)
open scoped ENNReal GsqgSingular.LateGraph.Moving

set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

variable {a : Parameters} {b c C₀ τ ε R : ℝ} {m i j : ℕ}
    {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X}
    {Φ : SlowGraph.Profile a.α ε 15}

open MeasureTheory Propagator
open PacketBudget (mass rounds ballPower taper_window)
open LateIteration (Controlled TrackedRows PlainSmall)
open Responses (clockAt stretchAt chargeFactor)
open StripTimes (epsilon)
open Band (density)
open LateGraph (observation)

variable {hb : admissibleTimes a c τ b} {hy : ∀ x, (Y x).admissible c a.H τ i}
    {hf : F.f ∈ Icc a.lo a.hi} {h : Timed a C₀ c τ b m i Y θ P F} {hr : a.c ≤ 1}
    {bg : SlowGraph.Prepared Φ a.C a.H C₀ a.lo a.hi R j (L b i)}
    {η R₀ t : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    {w : StripProfile a.α ε φ} {σ : Band.Scales (a.α-1) R₀ ε}
    {J B : ℕ → ℝ} {Z : Program w σ a.c η J} {W : Z.Cell (L b i)} {n : ℕ}
    (u : Components hb hy hf h hr bg (energyOrder a.α) (jetOrder a.α))
    (v : Responses W (hb.motion hy hf h hr))


theorem Components.plain (he : epsilon (L b i) ≤ 1) (x : X) :
    ‖YoungStrip.Late.plain (clockAt (hb.motion hy hf h hr x)).W ε a.C a.H
      (L b i) 14 (u.f x)‖ ≤ epsilon (L b i)^2 :=
  (u.attached x).ordinary.trans
    (pow_le_pow_of_le_one (StripTimes.epsilon_pos _).le he (by decide : 2 ≤ 3))

include u in
omit [IsProbabilityMeasure (density φ)] in
theorem Components.tail (w : StripProfile a.α ε φ) (σ : Band.Scales (a.α-1) R₀ ε) :
    Responses.Tail w σ (hb.motion hy hf h hr) a.C a.H u.E₁ :=
  fun x => (u.young x).bound (observation w σ 14)

set_option maxHeartbeats 3500000 in
theorem Components.evolution (he : epsilon (L b i) ≤ 1)
    (hs : Responses.Stage Z taper_window a.C a.H B t n (L b i)) :
    let D := hb.motion hy hf h hr
    let Bh := hb.shearHat hy hf h hr
    let tc := fun x => TimeChange.clock (T b) ((Y x).speed a.α i)
    let y := fun x => v.run x a.H a.C (tc x) (u.f x) (Bh x) (u.E₀ x) (u.E₁ x)
    Responses.Standard Z D a.C a.H B t n ∧
      (∀ x, PlainSmall (stretchAt (D x)) (u.f x) (1/128)) ∧
      (∀ x, Controlled (y x).scheme (observation w σ 14) (y x).row
        (ballPower a.α 14) (chargeFactor Z a.C B (L b i))) ∧
      ∀ z ≤ rounds (mass a.C (L b i)),
        TrackedRows (spanBox (L b i)) (Q := fun x => clockAt (D x))
          (fun x => (y x).scheme.run (y x).row z) ∧
        ∀ x, ((y x).scheme.run (y x).row z).Reflects ∧
          ((y x).scheme.run (y x).row z).Derivatives ∧
          LateAnalytic.Safe (stretchAt (D x)) (u.f x + ((y x).scheme.run (y x).row z).v) := by
  intro D Bh tc y
  have hdiff := hb.hat_difference hy hf h hr
  have hg := u.tail w σ
  have hm := u.plain he
  have hstrong (x : X) := (u.attached x).strong
  have hcontrol (x : X) := (u.old.2 x).1
  obtain ⟨std,_,hsmall,_,hball⟩ := hs v Bh u.E₀ u.E₁ u.f hdiff hm hstrong hcontrol hg
  exact ⟨std,hsmall,hball,hs.regular v Bh u.E₀ u.E₁ u.f hdiff hm hstrong hcontrol hg
    u.old.1 u.preserves (hb.hat_tracked hy hf h hr _ _) (fun x => (u.attached x).reflected)
    u.tracked⟩

end GsqgSingular.TrialChoice
