/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungRows
public import GsqgSingular.PreparedYoungAttach
public import GsqgSingular.SlowGraphFamily

@[expose] public section

/-!
# The slow graph used in the early interval is the background of the packet

Restriction uses the actual inverse, including the switching time. The
path is continuous after extension to the common interval, in the same
topology used for the packet corrections.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 640
set_option maxHeartbeats 1900000
open Set Filter

namespace GsqgSingular.PreparedYoung.Window
open FrameChain Scales
open TrialChoice (admissibleTimes)
open EarlyEnergy (Parameters)
open MovingProfile (RowFamily Timed)
open StripTimes (q)
open LateIteration (Tracked clamp)
open YoungStrip.Late (embed)
open Horizontal.VerticalJet (domain)

variable {a : Parameters} {b c C₀ τ ε K R : ℝ} {m n i j : ℕ}
    {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X}
    (hb : admissibleTimes a c τ b)
    (hy : ∀ x, (Y x).admissible c a.H τ i) (hf : F.f ∈ Icc a.lo a.hi)
    (h : Timed a C₀ c τ b n i Y θ P F) (hr : a.c ≤ 1) (p r : ℕ)
    (I : Set ℝ) [CompactSpace I]

omit [CompactSpace I] in
theorem inverse_continuous :
    Continuous (fun z => (inverse hb hy hf h hr p r z).comp
      (clamp I (clock hb hy hf h hr p r z))) := by
  let Q := clock hb hy hf h hr p r
  obtain ⟨σ,he,hc,_⟩ := h.2.2.2.2
  let ι := fun z => embed (Q z) (show (Q z).Q = q (L b i) from rfl)
  let U : X → C(spanBox (L b i),Icc 0 (T b)) :=
    fun z => ⟨σ z,hc.comp ((continuous_const (y:=z)).prodMk continuous_id)⟩
  have hi : ∀ z s, (ι z s:ℝ) = (s:ℝ) := fun _ _ => rfl
  have hi' (z : X) : inverse hb hy hf h hr p r z = (U z).comp (ι z) :=
    ContinuousMap.ext (inverse_restrict hb hy hf h hr p r he z)
  simp_rw [hi']
  exact time_tracking (I:=I) (Q:=Q) ι hi (continuous_start hb hy hf h hr p r) U hc

variable {Φ : SlowGraph.Profile a.α ε (m+1)}
    (A : SlowGraph.Prepared Φ a.C a.H C₀ a.lo a.hi R j (L b i))

/-- This is the graph entering the early scalar. -/
abbrev original (F : RowFamily a b i X)
    (P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))) (x : X) :=
  A.graph (p:=a.tune 8) (F.frame x) (T_pos b)
    (SlowGraph.continuous_slice (p:=a.tune 8) (T:=T b) (X:=EarlyEnergy.project P)
      (EarlyEnergy.project_cont P) x)

variable [FirstCountableTopology X]

theorem install (K : ℝ) (hR : Slow.reserve a.hi m ≤ R) (hj : m+1 ≤ j) :
    let Q := clock hb hy hf h hr p r
    let S := fun x => (hb.motion hy hf h hr x).stretch a.α p r
    let σ := inverse hb hy hf h hr p r
    ∃ v : ∀ x, (Q x).Paths (PreparedOld.grid a.H (L b i)) K (domain ε) m,
      Tracked I v ∧ ∀ x, Slow.Attached (L b i) (S x) (σ x) (original A F P x) (v x) := by
  intro Q S σ
  have hd := A.family_inputs (p:=a.tune 8) F (T_pos b)
    (X:=EarlyEnergy.project P) (EarlyEnergy.project_cont P)
  have hu (z : X) : (Q z).base + ((m+1:ℕ):ℝ) ≤ R :=
    (Slow.reserve_clock (Q z) hf.2 m).trans hR
  exact Slow.install hd A I Q σ S K ((Slow.reserve_one _ _).trans hR) hj hu
    (inverse_continuous hb hy hf h hr p r I) (inverse_scale hb hy hf h hr p r)

end GsqgSingular.PreparedYoung.Window
