/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungRows
public import GsqgSingular.PreparedOldLateStage

@[expose] public section

/-!
# The old field on the moving inverse used by the graph

The time assigned by the preparation agrees pointwise with the inverse
of the physical clock. This identifies its frequency and the reciprocal
speed simultaneously, also at the switching time.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 640
set_option maxHeartbeats 1600000
open Set Filter

namespace GsqgSingular.PreparedYoung.Window
open FrameChain Scales
open TrialChoice (admissibleTimes)
open EarlyEnergy (Parameters)
open MovingProfile (RowFamily Timed)
open StripTimes (q exponent)

variable {a : Parameters} {b c C₀ τ ε : ℝ} {m n i : ℕ}
    {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X}
    (hb : admissibleTimes a c τ b)
    (hy : ∀ x, (Y x).admissible c a.H τ i) (hf : F.f ∈ Icc a.lo a.hi)
    (h : Timed a C₀ c τ b n i Y θ P F) (hr : a.c ≤ 1) (p r : ℕ)

def OldReady (a : Parameters) (c C₀ τ b : ℝ) (p r m : ℕ) :=
  Ready a c τ b ∧ ∀ i, PreparedOld.Late.Ready a.α a.C C₀ a.H a.lo
    (exponent a.α) a.c (L b i) (exponentCost a p r) m

theorem old_ready (a : Parameters) (hc : 0 < c) (hC : 1 ≤ C₀)
    (ht : 0 < τ) (ht' : τ ≤ 1) (p r m : ℕ) :
    ∀ᶠ b : ℝ in atTop, OldReady a c C₀ τ b p r m :=
  (ready a hc ht ht').and (eventually_all_L (PreparedOld.Late.ready a.lower a.upper
    (zero_le_one.trans a.strain) (zero_lt_one.trans_le a.mass) hC a.positive
    (exponent a.α) a.c (exponentCost a p r) m))

theorem old_clock (hε : 0 < ε) (hε' : ε ≤ 1/10) (hw : OldReady a c C₀ τ b p r m) :
    let Q := clock hb hy hf h hr p r
    let l := L b i
    PreparedOld.Late.OnClock Q ε a.C a.H l m (fun x t => P (x,t))
      (q l * H b i) F.f (fun z => (Y z).F) F.S (fun _ => rfl) := by
  intro Q l
  let R := fun x t => P (x,t)
  have hj : Continuous (Function.uncurry R) := P.continuous
  have hcost := exponents a l p r
  exact (hw.2 i).at_stage hε hε' hj (certified hb hy hf h) hf.1
    (continuous_start hb hy hf h hr p r) (matched hb hy hf h hr p r hw.1)
    hcost.1 hcost.2

theorem old (hε : 0 < ε) (hε' : ε ≤ 1/10) (hw : OldReady a c C₀ τ b p r m) :
    let Q := clock hb hy hf h hr p r
    let σ := inverse hb hy hf h hr p r
    let l := L b i
    ∃ g : ∀ x, PreparedOld.Late.Graph (Q x) ε a.C a.H l m →
          PreparedOld.Late.Graph (Q x) ε a.C a.H l m,
      PreparedOld.Late.Prepared Q ε a.C a.H l m
        (fun x t => P (x,σ x t))
        (fun x t => ((hb.motion hy hf h hr x).stretch a.α p r).lam t)
        (fun x t => ((Y x).speed a.α i (σ x t))⁻¹) g := by
  intro Q σ l
  obtain ⟨σ',g,ht,hg⟩ :=
    (old_clock hb hy hf h hr p r hε hε' hw).physical
      (matched hb hy hf h hr p r hw.1)
  have ht' : σ' = (fun x t => σ x t) := by
    funext x t
    exact Subtype.ext (ht x t).1
  rw [ht'] at hg
  exact ⟨g,hg⟩

end GsqgSingular.PreparedYoung.Window
