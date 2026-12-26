/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyPrefix

@[expose] public section

/-!
# The early packet estimate

The conditional velocity bound used during the bootstrap and the final
sharp support estimate are consequences of the same characteristic
argument. The result holds for every regular solution with the prescribed
trace. In particular it applies to the continuously selected solution.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff NNReal
namespace GsqgSingular.EarlyEnergy
open StripTimes (q q_pos nextScale)
open PacketBudget (radius)
open GlobalEnergy (step)
open EarlyProfile (Margins frequencyExponent)

namespace FrameData
variable {p : Tuning} {H lo hi l : ℝ} {W Wb : Path} {O Y V U : Velocity} {g : Field} {i : ℕ}

theorem conclude (d : FrameData p H lo hi l) (h : ScaleReady p H hi l)
    (hlo : 0 < lo) (hL : cutBound p.m ≤ p.L)
    (a : (d.stream Wb O Y).Physical p l d.S g)
    (b : (d.stream Wb O Y).Solution p l d.S g W)
    (j : (d.stream Wb O Y).Geometry p l d.S W)
    (k : Clock) (hk : k.T = d.S) (hc : (d.stream Wb O Y).Calibrated p l k)
    (hi : i+3 ≤ p.m) (hm : p.ErrorReady i l)
    (hx : (d.stream Wb O Y).Exterior p l d.S V U i) :
    (d.stream Wb O Y).Result p l d.S W V U i := by
  exact (d.conditional h hlo hL a b j k hk hc hi hm).result b.toRegular hx

/-- Estimates for all selected solutions, with one threshold for all
frames, joining profiles and exterior paths at the same order. -/
theorem estimate (hlo : 0 < lo) (hhi : lo ≤ hi) (hH : 1 ≤ H)
    (hG : p.G = ((p.m:ℝ)+1)*(frequencyExponent H hi lo+1))
    (hL : cutBound p.m ≤ p.L) (hi' : i+3 ≤ p.m) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData p H lo hi l, ∀ Wb O Y g W V U,
      (d.stream Wb O Y).Physical p l d.S g →
      (d.stream Wb O Y).Solution p l d.S g W →
      (d.stream Wb O Y).Exterior p l d.S V U i →
      (d.stream Wb O Y).Result p l d.S W V U i := by
  filter_upwards [on_prefix hlo hhi hH hG hL hi'] with l h d Wb O Y g W V U a b hx
  exact (h d Wb O Y g W a b).result b.toRegular hx

/-- Existence and estimates on the same solution. -/
theorem solve (hlo : 0 < lo) (hhi : lo ≤ hi) (hH : 1 ≤ H)
    (hG : p.G = ((p.m:ℝ)+1)*(frequencyExponent H hi lo+1))
    (hL : cutBound p.m ≤ p.L) (hi' : i+3 ≤ p.m) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData p H lo hi l, ∀ Wb O Y g V U,
      (d.stream Wb O Y).Physical p l d.S g →
      (d.stream Wb O Y).Exterior p l d.S V U i →
      ∃ W : Path, (d.stream Wb O Y).Solution p l d.S g W ∧
        (d.stream Wb O Y).Result p l d.S W V U i := by
  filter_upwards [estimate hlo hhi hH hG hL hi',scale_ready p H hi]
    with l h hs d Wb O Y g V U a hx
  obtain ⟨W,b⟩ := d.solution hs hlo a
  exact ⟨W,b,h d Wb O Y g W V U a b hx⟩

end FrameData

end GsqgSingular.EarlyEnergy
