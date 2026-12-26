/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphCompare
public import GsqgSingular.PacketBudgetCarrier
public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# Source bounds on the packet ball

These statements use the source and output norms of the propagator on its
whole time window. The small prefactor is chosen before the large scale.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set Real Filter
open scoped Topology ENNReal GsqgSingular.LateGraph.Moving

namespace GsqgSingular.PreparedYoung
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving Observation)
open StripTimes (epsilon nextScale)
open PacketBudget (ballPower)

variable {G : Grid} {K α l δ : ℝ} {m : ℕ}
    {E : Set ℝ} [CompactSpace E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

structure Controlled (P : Moving) (α l : ℝ) (m : ℕ) (δ : ℝ)
    (O : Observation E m H) (g : P.Paths G K E m → P.Paths G K E m)
    (x : P.Paths G K E m) : Prop where
  initial : P.Y O (g x) ≤ δ * nextScale l ^ (-2 * ballPower α m)
  value : ∀ {u : P.Paths G K E m}, (P.Z O).mass u ≤ nextScale l ^ (-ballPower α m) →
    P.Y O (g (x+u)) ≤ δ * nextScale l ^ (-2 * ballPower α m)
  difference : ∀ {u v : P.Paths G K E m},
    (P.Z O).mass u ≤ nextScale l ^ (-ballPower α m) →
    (P.Z O).mass v ≤ nextScale l ^ (-ballPower α m) →
    P.Y O (g (x+u)-g (x+v)) ≤ (δ / nextScale l) * (P.Z O).mass (u-v)


theorem small_epsilon (d : ℝ) (hδ : 0 < δ) :
    ∀ᶠ l : ℝ in atTop, epsilon l ≤ δ * nextScale l ^ d := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/15)).comp
    PacketBudget.tendsto_next
  filter_upwards [PacketBudget.tendsto_next.eventually_gt_atTop 0,ht.eventually
    (PacketBudget.power_exp_small 1 0 (15*d) zero_lt_one hδ)] with l hL he
  change 1 * ((nextScale l ^ (1/15:ℝ)) ^ (0:ℝ) *
    exp (-1 * nextScale l ^ (1/15:ℝ))) ≤ δ * (nextScale l ^ (1/15:ℝ)) ^ (15*d) at he
  rw [Real.rpow_zero,one_mul,one_mul,neg_one_mul,← Real.rpow_mul hL.le,
    show (1/15:ℝ)*(15*d) = d by ring] at he
  exact he

def Absorb (α l δ : ℝ) (m : ℕ) : Prop :=
  0 < nextScale l ∧ epsilon l ≤ δ * nextScale l ^ (-2 * ballPower α m) ∧
  epsilon l ≤ δ / nextScale l

theorem absorb (α : ℝ) (m : ℕ) (hδ : 0 < δ) : ∀ᶠ l : ℝ in atTop, Absorb α l δ m := by
  filter_upwards [PacketBudget.tendsto_next.eventually_gt_atTop 0,
    small_epsilon (-2 * ballPower α m) hδ,small_epsilon (-1) hδ] with l h₁ h₂ h₃
  rw [Real.rpow_neg_one,← div_eq_mul_inv] at h₃
  exact ⟨h₁,h₂,h₃⟩


theorem Absorb.controlled {P : Moving} {O : Observation E m H}
    {g : P.Paths G K E m → P.Paths G K E m} {x : P.Paths G K E m}
    (h : Absorb α l δ m)
    (hε : ∀ u, (P.Z O).mass u ≤ nextScale l ^ (-ballPower α m) →
      P.Y O (g (x+u)) ≤ epsilon l ∧ ∀ v,
        (P.Z O).mass v ≤ nextScale l ^ (-ballPower α m) →
        P.Y O (g (x+u) - g (x+v)) ≤ epsilon l * (P.Z O).mass (u-v)) :
    Controlled P α l m δ O g x := by
  have hz : (P.Z O).mass (0 : P.Paths G K E m) ≤ nextScale l ^ (-ballPower α m) :=
    ((P.Z O).mass_bound _).trans (by rw [norm_zero,mul_zero]; exact (rpow_pos_of_pos h.1 _).le)
  have hi := (hε _ hz).1
  rw [add_zero] at hi
  exact ⟨hi.trans h.2.1,fun {_} hu => (hε _ hu).1.trans h.2.1,
    fun {_ _} hu hv => ((hε _ hu).2 _ hv).trans
      (mul_le_mul_of_nonneg_right h.2.2 ((P.Z O).mass_nonneg _))⟩

end GsqgSingular.PreparedYoung

