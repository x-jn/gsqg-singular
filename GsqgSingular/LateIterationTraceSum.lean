/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationJet

@[expose] public section

/-!
# Accumulated primitive and graph at the initial time

The seed is subtracted before measuring high derivatives. Only the
fixed cutoffs and the traces of the finitely many selected responses
need regularity above the order of the iteration.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

variable {I : Type*} [TopologicalSpace I] {ε K Δ B c : ℝ} {n m N : ℕ}
  {G : Grid} {P : Moving} {hK : 0 ≤ K}

namespace Scheme

theorem step_trace (S : Scheme P G (domain ε) m hK Δ)
    (r : Row P G K (domain ε) m) {j : ℕ}
    (hb : CutBound G Δ (j+1) m K P.base B c) :
    Capped.field (S.run r (j+1)).u P.left - Capped.field r.u P.left =
      (Capped.field (S.run r j).u P.left - Capped.field r.u P.left) +
      (fun z => eta G Δ (j+1) z.1 * Capped.field (S.V (S.run r j).f) P.left z) := by
  funext z
  rcases z with ⟨x,y⟩
  rw [Pi.sub_apply,Pi.add_apply,Pi.sub_apply,(S.update r j).1,
    LateProfile.Lattice.field_add,LateIteration.window,LateProfile.Lattice.field_mask hK hb]
  exact add_sub_right_comm _ _ _

variable {Q : I → Moving} (S : ∀ i, Scheme (Q i) G (domain ε) m hK Δ)
  (r : ∀ i, Row (Q i) G K (domain ε) m)

theorem sum_trace (he : 0 < ε)
    (hΔ : 1 ≤ Δ) (hr : LateProfile.Primitive.radius Δ N < G.period/2)
    (hb : ∀ j < N, ∀ i, CutBound G Δ (j+1) m K (Q i).base B c)
    (hsel : ∀ j < N, JetContinuous ε n
      (fun i => Capped.field ((S i).V ((S i).run (r i) j).f) (Q i).left)) :
    JetContinuous ε n (fun i =>
      Capped.field ((S i).run (r i) N).u (Q i).left - Capped.field (r i).u (Q i).left) := by
  induction N with
  | zero =>
    simp only [start,sub_self]
    exact JetContinuous.zero
  | succ N ih =>
    have hh : LateProfile.Primitive.radius Δ N < G.period/2 :=
      (LateProfile.Primitive.radius_mono (zero_lt_one.trans_le hΔ) (Nat.le_succ N)).trans_lt hr
    have hprev := ih hh (fun j hj => hb j (Nat.lt_succ_of_lt hj))
      (fun j hj => hsel j (Nat.lt_succ_of_lt hj))
    have hnext := (hsel N (Nat.lt_succ_self N)).cutoff he hΔ hr
    have heq := funext fun i => (S i).step_trace (r i) (hb N (Nat.lt_succ_self N) i)
    rw [heq]
    exact hprev.add hnext he

theorem derivative_trace (he : 0 < ε) (hm : 0 < m)
    (h₀ : ∀ i, (r i).Derivatives)
    (hd : ∀ i, ((S i).run (r i) N).Derivatives)
    (h : JetContinuous ε (n+1) (fun i =>
      Capped.field ((S i).run (r i) N).u (Q i).left - Capped.field (r i).u (Q i).left)) :
    JetContinuous ε n (fun i =>
      Capped.field ((S i).run (r i) N).v (Q i).left - Capped.field (r i).v (Q i).left) := by
  refine h.differentiate he ?_
  intro i x y hy
  exact ((hd i).horizontal hm (Q i).left x hy).sub ((h₀ i).horizontal hm (Q i).left x hy)

end Scheme

end GsqgSingular.LateIteration
