/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationBall
public import GsqgSingular.LateIterationTracked

@[expose] public section

/-!
# Continuous dependence of the finite nonlinear iteration

Every cutoff is fixed over the parameter space. Nonlinear continuity
is used on the closed ball around the initial derivative alone. The
number of solves is fixed before varying the parameter.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open PacketBudget

variable {X : Type*} [TopologicalSpace X] {Q : X → Moving} {I : Set ℝ} [CompactSpace I]
    {G : Grid} {K Δ B c : ℝ} {hK : 0 ≤ K} {E : Set ℝ} [CompactSpace E]
    {m n i : ℕ}

def TrackedRows (I : Set ℝ) [CompactSpace I] (r : ∀ x, Row (Q x) G K E m) : Prop :=
  Tracked I (fun x => (r x).u) ∧ Tracked I (fun x => (r x).v) ∧
  Tracked I (fun x => (r x).d) ∧ Tracked I (fun x => (r x).f)

theorem tracked_localDx {u v : ∀ x, (Q x).Paths G K E m}
    (hu : Tracked I u) (hv : Tracked I v) (hK : 0 ≤ K)
    (hb : ∀ x, CutBound G Δ i m K (Q x).base B c) :
    Tracked I (fun x => Moving.localDx hK Δ i (u x) (v x)) :=
  (hv.window hK hb).add (hu.window_dx hK hb)

theorem tracked_run (S : ∀ x, Scheme (Q x) G E m hK Δ)
    (r : ∀ x, Row (Q x) G K E m)
    (hinit : TrackedRows I r)
    (hb : ∀ i < n, ∀ x, CutBound G Δ (i+1) m K (Q x).base B c)
    (hsel : ∀ f : ∀ x, (Q x).Paths G K E m, Tracked I f →
      Tracked I (fun x => (S x).V (f x)) ∧ Tracked I (fun x => (S x).X (f x)) ∧
      Tracked I (fun x => (S x).rhs (f x)))
    (hcut : ∀ v : ∀ x, (Q x).Paths G K E m, Tracked I v →
      Tracked I (fun x => (S x).cut.act G K (v x)))
    (hfull : ∀ v : ∀ x, (Q x).Paths G K E m, Tracked I v →
      Tracked I (fun x => (S x).full.act G K (v x)))
    (hNL : ∀ i ≤ n, Tracked I (fun x => ((S x).run (r x) i).v) →
      Tracked I (fun x => (S x).N ((S x).run (r x) i).v)) :
    ∀ i ≤ n, TrackedRows I (fun x => (S x).run (r x) i) := by
  intro i
  induction i with
  | zero => exact fun _ => hinit
  | succ i ih =>
    intro hi
    have hi₀ := Nat.le_of_succ_le hi
    obtain ⟨hu,hv,hd,hf⟩ := ih hi₀
    obtain ⟨hU,hX,hD⟩ := hsel _ hf
    have hη := hb i hi
    have hz : Tracked I (fun x => (S x).correction i ((S x).run (r x) i).f) :=
      tracked_localDx hU hX hK hη
    have hv' : Tracked I (fun x => ((S x).run (r x) (i+1)).v) := hv.add hz
    have h₁ := hNL _ hi hv'
    have h₂ := hNL _ hi₀ hv
    have h₃ : Tracked I (fun x => (S x).commutator i ((S x).run (r x) i).f) :=
      (hcut _ hz).sub ((hfull _ hX).window hK hη)
    exact ⟨hu.add (hU.window hK hη),hv',hd.add (hD.window hK hη),h₃.add (h₁.sub h₂)⟩

end GsqgSingular.LateIteration
