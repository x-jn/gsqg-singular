/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLateClock
public import GsqgSingular.OldFieldClock

@[expose] public section

/-!
# The projected old field at a genuine moving stage

The conversion and growth costs are discharged at the selected
stage. Its time variable is the physical inverse of the same speed
that defines the starting clock of the moving graph.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

open Real Set Filter
open scoped ENNReal Topology ContDiff
namespace GsqgSingular.PreparedOld.Late
open Horizontal Horizontal.VerticalJet
open StripTimes (q q_pos epsilon nextScale)
open PacketBudget (boxSize cap)
open PeriodicYoung (target)
open YoungStrip.Late (Family price)

variable {α C₀ C H ε l lo A : ℝ} {m : ℕ}
open GsqgSingular.Scales FrameChain
open FirstScale (growth duration)
open PreparedYoung (ClockCertificate)
open StripTimes (exponent)
open MovingFrame (Frame)
open LateGraph (Moving)
open OldField (MovingMatch)
open TrialUpdate (Trials)
open ClockContinuity (lam vel)
open Causal.Exterior

variable {b first c c₀ τ hi f Γ B D : ℝ} {N i : ℕ}
    {X : Type*} [TopologicalSpace X] {y : X → Stage b}
    {Q : X → Moving} {t : X → ℝ}

theorem slope_time {p : Stage b} {s : ℝ} {P : Moving}
    (h : MovingMatch α H c₀ f Γ B D i p s P) :
    P.h * P.S = c₀ * nextScale (L b i) := by
  have hf := P.fpos.trans_eq h.terminal
  have hl := P.Lpos.trans_eq h.large
  have hg : 0 < growth f (nextScale (L b i)) := div_pos hf (pow_pos hl _)
  rw [h.slope,h.span,duration,mul_div_cancel₀ _ hg.ne']

theorem Ready.at_stage (h : Ready α C C₀ H lo (exponent α) c₀ (L b i) N m)
    (hε : 0 < ε) (hε' : ε ≤ 1/10)
    {R : X → Icc 0 (T b) → Input α C₀ (L b i)} (hR : Continuous (Function.uncurry R))
    (hc : ClockCertificate α (q (L b i)*GsqgSingular.Scales.H b i) f (L b i) (exponent α)
      (fun x => (y x).F) t)
    (hf : lo ≤ f) (ha : Continuous fun x => (Q x).a)
    (hx : ∀ x, MovingMatch α H c₀ f Γ B D i (y x) (t x) (Q x))
    (hB : B ≤ q (L b i) ^ N) (hD : D ≤ q (L b i) ^ N) :
    OnClock Q ε C H (L b i) m R (q (L b i)*GsqgSingular.Scales.H b i) f
      (fun x => (y x).F) t (fun x => (hx x).number) :=
  h.clock hε hε' hR hc hf ha (fun x => (hx x).number)
    (fun x => (hx x).terminal.le) (fun x => (hx x).amp)
    (fun x => (slope_time (hx x)).le) (fun x => (hx x).step)
    (fun x => (hx x).constants.2.1.le.trans hB)
    (fun x => (hx x).constants.2.2.le.trans hD)

/-- The representative on the actual time interval uses the physical
inverse with no clamping. -/
def inverseAt (α : ℝ) (i : ℕ) (p : Stage b) (t : ℝ) (s : ℝ) :=
  TimeChange.physical t (T b) (p.speed α i) s

def Physical (Q : X → Moving) (ε α C H : ℝ) (i m : ℕ)
    (R : X → Icc 0 (T b) → Input α C₀ (L b i))
    (y : X → Stage b) (t : X → ℝ) (f : ℝ) : Prop :=
  ∃ (σ : ∀ x, (Q x).Time → Icc 0 (T b))
    (g : ∀ x, Graph (Q x) ε C H (L b i) m → Graph (Q x) ε C H (L b i) m),
    (∀ x s, (σ x s:ℝ) = inverseAt α i (y x) (t x) s ∧
      (σ x s:ℝ) ∈ Icc (t x) (T b) ∧ TimeChange.clock (T b) ((y x).speed α i) (σ x s) = s) ∧
    Prepared Q ε C H (L b i) m (fun x s => R x (σ x s))
      (fun x s => TimeChange.freq f (T b) (y x).F.g (σ x s))
      (fun x s => ((y x).speed α i (σ x s))⁻¹) g

theorem OnClock.physical
    {R : X → Icc 0 (T b) → Input α C₀ (L b i)}
    {hQ : ∀ x, (Q x).Q = q (L b i)}
    (h : OnClock Q ε C H (L b i) m R (q (L b i)*GsqgSingular.Scales.H b i) f
      (fun x => (y x).F) t hQ)
    (hx : ∀ x, MovingMatch α H c₀ f Γ B D i (y x) (t x) (Q x)) :
    Physical Q ε α C H i m R y t f := by
  obtain ⟨σ,g,hσ,_,hg⟩ := h
  let τ := restrict hQ σ
  refine ⟨τ,g,?_,?_⟩
  · intro x s
    rw [show (τ x s:ℝ) = _ from hσ x (YoungStrip.Late.embed _ (hQ x) s)]
    exact (hx x).physical s
  · have hL : (fun x s => TimeChange.freq f (T b) (y x).F.g (τ x s)) =
        restrict hQ (PreparedYoung.rate α (q (L b i)*GsqgSingular.Scales.H b i) f
          (L b i) (fun x => (y x).F) t) := by
      funext x s
      rw [show (τ x s:ℝ) = _ from hσ x (YoungStrip.Late.embed _ (hQ x) s)]
      rfl
    have hU : (fun x s => ((y x).speed α i (τ x s))⁻¹) =
        restrict hQ (PreparedYoung.lapse α (q (L b i)*GsqgSingular.Scales.H b i)
          (L b i) (fun x => (y x).F) t) := by
      funext x s
      rw [show (τ x s:ℝ) = _ from hσ x (YoungStrip.Late.embed _ (hQ x) s),
        OldField.stage_rate]
      rfl
    rw [hL,hU]
    exact hg

end GsqgSingular.PreparedOld.Late
