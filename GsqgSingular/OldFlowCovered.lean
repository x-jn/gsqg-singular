/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowMeasuredRows
public import GsqgSingular.OldFlowCover

@[expose] public section

/-!
# The travelling support estimates on every observed row
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain
open TrialUpdate (Trials)
open BareTangent (previousStage previousWidth)
open Causal.Observed (speed)
open OldField (rowVelocity)
set_option maxRecDepth 4096

variable {α b first B c C S c₀ τ K P : ℝ} {ha : 1 < α} {hu : α < 2}
    {n j i p : ℕ} {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C}
    {y : ℕ → Stage b} {d : WaveBounds}

variable {X E : Type*} [TopologicalSpace X] {o : ℕ → Output X E b}
  {init : (X → Wave) → E → Prop}
  {step : ℕ → (X → Stage b) → (X → Wave) → E → Prop}

theorem PathBounds.covered (h : PathBounds d α b c C τ c₀ K P)
    (hc : C ≤ K) (hk : 8 ≤ K) (hs : S ∈ Icc 0 (T b)) (hf : L b 0 ^ (-P) ≤ first)
    (ho : chain init step d α c C τ c₀ n o) (x : X) (hj : j ≤ n+1)
    (hl : MeasuredRows ha hu B S c₀ K n j z (fun i => (o i).y x)
      (fun i => ((o i).wave x).f) p) (hi : i < j) :
    Covered ha hu B S n z (fun i => (o i).y x) i := by
  cases i with
  | zero =>
    have h₀ := hl.1 hi
    exact ⟨0,h₀.supports (h.1.seed ho x) (h.2.2 0).1 (h.2.2 0).2.1 hc hk hs
      ((rpow_pos_of_pos (L_pos _ _) _).trans_le hf) (h.2.1 _ hf),h₀.2⟩
  | succ i =>
    have h₁ := (hl.2 i hi).1
    have hi' : i+1 ≤ n := by omega
    exact ⟨_,h₁.supports (h.1.next ho x hi') (h.2.2 (i+1)).1 (h.2.2 (i+1)).2.1
      hc hk hs (w_pos _ _) (h.2.2 i).2.2,h₁.2⟩

end GsqgSingular.OldFlow
end
