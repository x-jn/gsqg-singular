/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticFramed
public import GsqgSingular.LateAnalyticGain

@[expose] public section

/-!
# Arbitrary power savings on the timed family
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.TrialChoice.admissibleTimes

open Scales FrameChain
open StripTimes (epsilon)
open MovingProfile (RowFamily Timed)
open EarlyEnergy (Parameters)

variable {a : Parameters} {b c C₀ τ : ℝ} {m i n : ℕ}
    {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X}
    (hb : admissibleTimes a c τ b)
    (hy : ∀ x, (Y x).admissible c a.H τ i) (hf : F.f ∈ Icc a.lo a.hi)
    (h : Timed a C₀ c τ b m i Y θ P F) (hr : a.c ≤ 1)

theorem hat_difference_pow (hv : HatBudget a.α n b) (ht : 0 < τ) (ht' : τ ≤ 1) (x : X) :
    ‖(hb.motion hy hf h hr x).shearPath - hb.shearHat hy hf h hr x‖ ≤ epsilon (L b i)^n := by
  have h₂ := (OldFlow.row_data hv.1 (hv.2 i).1 ht ht' (hy x)).h2.restrict
    (h.1 x).2.2.1.1.le
  exact (((hb i).2 hy hf h).hat_sharp (hb i).1 ⟨a.decay,hr⟩ (a.positive.trans_le hf.1)
    h.2.2.1 x h₂).trans (hv.2 i).2

end GsqgSingular.TrialChoice.admissibleTimes
