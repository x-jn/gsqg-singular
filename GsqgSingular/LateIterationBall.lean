/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationRow
public import GsqgSingular.LateIterationNorm
public import GsqgSingular.PacketBudget

@[expose] public section

/-!
# Closed-ball induction for the chosen paths

The contraction estimate compares two points in the same closed ball.
The new point enters that ball by the linear correction estimate alone.
Neither the next source nor its high-frequency projection enters the
argument for this inclusion.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration.Scheme
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open scoped LateGraph.Moving

variable {P : Moving} {G : Grid} {K Δ : ℝ} {hK : 0 ≤ K}
  {E : Set ℝ} [CompactSpace E] {m n i : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (S : Scheme P G E m hK Δ) (O : Observation E m H) (r : Row P G K E m)
  {price lip loss u R : ℝ}

def charge (i : ℕ) := P.Y O (S.run r i).f

def offset (i : ℕ) := (P.Z O).mass ((S.run r i).v - r.v)

theorem step_increase
    (h : (P.Z O).mass (S.correction i (S.run r i).f) ≤ price * S.charge O r i) :
    S.offset O r (i+1) ≤ S.offset O r i + price * S.charge O r i := by
  unfold offset
  rw [(S.update r i).2.1,add_sub_right_comm]
  exact ((P.Z O).mass_add _ _).trans (add_le_add le_rfl h)

/-- The Lipschitz bound is required only on the given ball about the
carrier. The norm on the right controls the derivative of the primitive. -/
def LipschitzOnBall (lip R : ℝ) : Prop :=
  ∀ z w : P.Paths G K E m, (P.Z O).mass z ≤ R → (P.Z O).mass w ≤ R →
    P.Y O (S.N (r.v + z) - S.N (r.v + w)) ≤ lip * (P.Z O).mass (z-w)

theorem step_contract
    (hl : 0 ≤ lip) (hsmall : loss + lip * price ≤ 1/2)
    (hlin : (P.Z O).mass (S.correction i (S.run r i).f) ≤ price * S.charge O r i)
    (hcomm : P.Y O (S.commutator i (S.run r i).f) ≤ loss * S.charge O r i)
    (hNL : S.LipschitzOnBall O r lip R)
    (h₁ : S.offset O r i ≤ R) (h₂ : S.offset O r (i+1) ≤ R) :
    S.charge O r (i+1) ≤ S.charge O r i / 2 := by
  have h := hNL ((S.run r (i+1)).v - r.v) ((S.run r i).v - r.v) h₂ h₁
  rw [add_sub_cancel,add_sub_cancel,sub_sub_sub_cancel_right,
    (S.update r i).2.1,add_sub_cancel_left] at h
  have hp : 0 ≤ S.charge O r i := P.Y_nonneg O _
  have hg := h.trans (mul_le_mul_of_nonneg_left hlin hl)
  change P.Y O (S.commutator i (S.run r i).f +
    (S.N ((S.run r i).v + S.correction i (S.run r i).f) - S.N (S.run r i).v)) ≤ _
  refine (P.Y_add O _ _).trans ((add_le_add hcomm hg).trans ?_)
  rw [← mul_assoc,← add_mul]
  exact (mul_le_mul_of_nonneg_right hsmall hp).trans_eq (by ring)

theorem bound
    (hp : 0 ≤ price) (hl : 0 ≤ lip)
    (hroom : 2 * price * u ≤ R) (hsmall : loss + lip * price ≤ 1/2)
    (hinit : P.Y O r.f ≤ u)
    (hlin : ∀ i < n, ∀ f : P.Paths G K E m,
      (P.Z O).mass (S.correction i f) ≤ price * P.Y O f ∧
      P.Y O (S.commutator i f) ≤ loss * P.Y O f)
    (hNL : S.LipschitzOnBall O r lip R) :
    ∀ i ≤ n, S.offset O r i ≤ R ∧ S.charge O r i ≤ (1/2:ℝ)^i * u ∧
      (∑ k ∈ Finset.range i, S.charge O r k) + 2 * S.charge O r i ≤ 2 * u ∧
      S.offset O r i ≤ price * ∑ k ∈ Finset.range i, S.charge O r k := by
  refine PacketBudget.iteration (n := n) (f := S.charge O r) (z := S.offset O r)
    hp hroom ?_ (fun j _ => P.Y_nonneg O (S.run r j).f)
    hinit ?_ ?_
  · rw [offset,start,sub_self,P.Z_zero O]
  · intro j hj _
    exact S.step_increase O r (hlin j hj _).1
  · intro j hj
    exact S.step_contract O r hl hsmall (hlin j hj _).1 (hlin j hj _).2 hNL

end GsqgSingular.LateIteration.Scheme
