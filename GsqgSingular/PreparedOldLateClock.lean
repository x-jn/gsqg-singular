/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLateFamily
public import GsqgSingular.PreparedYoungLate

@[expose] public section

/-!
# Inverse physical clock and full old-field operator

The threshold is uniform over the parameter space, the old field,
the moving problem and its terminal frequency. At a fixed l, the
degree, spacing and cutoff are exactly those in the early velocity.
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
open MovingFrame (Frame Mat)
open PreparedYoung (spanBox ClockCertificate rate lapse)
open LateGraph (Moving)
open ClockContinuity (oldTime)
open Propagator (jetRatio)

def Ready (α C C₀ H lo A r l : ℝ) (N m : ℕ) : Prop :=
  Platform α C C₀ H lo l ∧ q l ^ A ≤ exp ((2*H+1)*l) ∧
  ∀ P : Moving, P.r₀ = 1 / nextScale l ^ 78 → P.h * P.S ≤ r * nextScale l →
    P.η = jetRatio α (nextScale l) → P.B ≤ q l ^ N → P.D ≤ q l ^ N →
      Affordable P α C lo A l m

theorem ready (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hc : 1 ≤ C₀) (hlo : 0 < lo) (A r : ℝ) (N m : ℕ) :
    ∀ᶠ l : ℝ in atTop, Ready α C C₀ H lo A r l N m := by
  filter_upwards [platform ha hu hH hC hc hlo,clock_fits ha hu hH A,
    affordable_exact ha hlo C A r N m] with l hp h₁ h₂
  exact ⟨hp,h₁,h₂⟩

variable {T J f r : ℝ} {N : ℕ}
    {X : Type*} [TopologicalSpace X] {M : X → ℝ → Mat}
    {F : ∀ x, Frame T (M x)} {t : X → ℝ} {Q : X → Moving}

/-- Every old-field parameter is the value at the physical inverse,
also at the joint and at the terminal endpoint. -/
def OnClock (Q : X → Moving) (ε C H l : ℝ) (m : ℕ)
    (R : X → Icc 0 T → Input α C₀ l)
    (J f : ℝ) (F : ∀ x, Frame T (M x)) (t : X → ℝ)
    (hQ : ∀ x, (Q x).Q = q l) : Prop :=
  ∃ (σ : X → spanBox l → Icc 0 T) (g : ∀ x,
      Graph (Q x) ε C H l m → Graph (Q x) ε C H l m),
    (∀ x s, (σ x s:ℝ) = oldTime α J F t x s) ∧ Continuous (Function.uncurry σ) ∧
      Prepared Q ε C H l m (restrict hQ fun x s => R x (σ x s))
        (restrict hQ (rate α J f l F t)) (restrict hQ (lapse α J l F t)) g

theorem Ready.clock (h : Ready α C C₀ H lo A r l N m)
    (hε : 0 < ε) (hε' : ε ≤ 1/10)
    {R : X → Icc 0 T → Input α C₀ l} (hR : Continuous (Function.uncurry R))
    (hc : ClockCertificate α J f l A F t) (hf : lo ≤ f)
    (ha : Continuous fun x => (Q x).a) (hQ : ∀ x, (Q x).Q = q l)
    (ht : ∀ x, (Q x).f ≤ f)
    (hr : ∀ x, (Q x).r₀ = 1 / nextScale l ^ 78)
    (hs : ∀ x, (Q x).h * (Q x).S ≤ r * nextScale l)
    (hη : ∀ x, (Q x).η = jetRatio α (nextScale l))
    (hB : ∀ x, (Q x).B ≤ q l ^ N) (hD : ∀ x, (Q x).D ≤ q l ^ N) :
    OnClock Q ε C H l m R J f F t hQ := by
  obtain ⟨σ,hσ,hj,hL,hU,hw⟩ := hc
  have hF : Continuous (Function.uncurry fun x s => R x (σ x s)) :=
    hR.comp (continuous_fst.prodMk hj)
  have h₄ (x : X) (s : spanBox l) : (Q x).base ≤ rate α J f l F t x s :=
    ((div_le_self (Q x).fpos.le (by norm_num : (1:ℝ) ≤ 16)).trans (ht x)).trans (hw x s).1
  obtain ⟨g,hg⟩ := h.1.family m hε hε' ha hQ hF hL hU (fun x s => hf.trans (hw x s).1)
    (fun x s => (hw x s).2.2.1.trans h.2.1) (fun x s => (hw x s).2.2.2) h₄
    (fun x => h.2.2 _ (hr x) (hs x) (hη x) (hB x) (hD x))
  exact ⟨σ,g,hσ,hj,hg⟩

end GsqgSingular.PreparedOld.Late
