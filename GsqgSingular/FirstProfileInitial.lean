/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileStrip
public import GsqgSingular.GraphLevelResponseAssemble

@[expose] public section

/-!
# Initial spatial jets of the carrier plus correction

The all-order trace is estimated separately from the fixed order used
on the time interval. No summability at positive times is inferred
from this bound.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open GraphLevel GraphLevel.ErrorMode Horizontal Horizontal.VerticalJet
open Horizontal.KernelData (Strip)
open Time (J InitialJet startWeight)

variable {S f e : ℝ} {m N : ℕ} {hN : 0 < N} {W : Weights (J S)}
  {w z : Strip W (Mixed.first N hN) e m} {A B : ℕ → ℝ}

def tracePrice (f : ℝ) (A B : ℕ → ℝ) (i : ℕ) :=
  (2*(1+f))^(i+1) * (|A (i+1)|+|B (i+1)|)

theorem tracePrice_nn (hf : 0 < f) (A B : ℕ → ℝ) (i : ℕ) :
    0 ≤ tracePrice f A B i := by unfold tracePrice; positivity

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

theorem trace_start (h : 0 ≤ S) (he : 0 < e) (he' : e ≤ 1/10) (hf : 0 < f)
    (hw : ∀ a, ∃ g, InitialJet h w a g ∧ Summable (startWeight N a g) ∧
      ∑' i, startWeight N a g i ≤ A a)
    (hz : ∀ a, ∃ g, InitialJet h z a g ∧ Summable (startWeight N a g) ∧
      ∑' i, startWeight N a g i ≤ B a) :
    AtStart e S f (tracePrice f A B) (restored h (w+z)) := by
  intro i
  obtain ⟨v,hv,hs,ha⟩ := hw (i+1)
  obtain ⟨v',hv',hs',hb⟩ := hz (i+1)
  exact Time.initial_sum h he he' hf hv hv' hs (ha.trans (le_abs_self _)) hs'
    (hb.trans (le_abs_self _))

end GsqgSingular.FirstProfile
