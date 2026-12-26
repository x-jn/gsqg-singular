/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowData
public import GsqgSingular.OldFlowSeed
public import GsqgSingular.OldFlowMovingTrial

@[expose] public section

/-!
# Measurements used to close the comparison

The number j counts the rows under observation. The case j=n suffices
to improve closed supports. The case j=n+1 also controls the last row
when building one further layer.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale FiniteHistory
open TrialUpdate (Trials)
open FirstProfile (GraphData scalar)
open GraphLevel (signedDensity Event)
open FirstStretch (trivialFrame)
open FirstScale (waveCount)
open Causal.Observed (comparison)
set_option maxRecDepth 4096

variable {α b first B c C S c₀ K : ℝ} {ha : 1 < α} {hu : α < 2}
    {n j p : ℕ} {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C}
    {y : ℕ → Stage b} {f : ℕ → ℝ}

def MeasuredRows (ha : 1 < α) (hu : α < 2) (B S c₀ K : ℝ) (n j : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (f : ℕ → ℝ) (p : ℕ) : Prop :=
  (0 < j → Measured ha hu B S K n z y 0 (trivialFrame (T b))
    first 0 (f 0) (fun t => t-T b) (fun _ => 1)) ∧
  ∀ i, i+1 < j → Measured ha hu B S K n z y (i+1) (y i).F
    (w b i) (lateEntry α c₀ (f (i+1)) i (y i)) (f (i+1))
      (TimeChange.clock (T b) ((y i).speed α i)) ((y i).speed α i) ∧
    CommonGrowth (samples (OldField.rowVelocity ha hu B n z y (i+1))
      (Causal.Observed.speed ha hu.le B (T_pos b) n z (i+1))
      (narrow (y i).F (w b i) (L b (i+1)) (Q b (i+1)^(p+1))))
      (y (i+1)).F.g 0 S (Q b (i+2)^5)

theorem MeasuredRows.locals (h : MeasuredRows ha hu B S c₀ K n j z y f p) (hn : n ≤ j) :
    Locals ha hu B S c₀ K n z y f :=
  ⟨fun h₀ => (h.1 (h₀.trans_le hn)).1,fun i hi => (h.2 i (hi.trans_le hn)).1.1⟩

end GsqgSingular.OldFlow
end
