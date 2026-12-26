/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateGain
public import GsqgSingular.PropagatorJetScale

@[expose] public section

/-!
# Absorption on the exact amplitude and vertical jet scales
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Filter
open StripTimes (q q_pos nextScale epsilon)
open scoped GsqgSingular.LateGraph.Moving
open PacketBudget (edge start)
open LateGraph (Observation Moving)
open Propagator (jetRatio singularOrder)
open scoped Real

namespace Late

/-- Constants in the polynomial estimates are fixed before l. -/
def power (α : ℝ) (A m : ℕ) : ℕ :=
  max (max A (40 * singularOrder α)) 78 * (m+2) + 1

/-- Explicit comparison of both conversion factors on the scales
r₀=L⁻⁷⁸ and η=(L⁻⁴⁰)^d₀. -/
theorem prices (α r : ℝ) (A m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving,
      P.r₀ = 1 / nextScale l ^ 78 → P.h * P.S ≤ r * nextScale l →
      P.η = jetRatio α (nextScale l) → P.B ≤ q l ^ A → P.D ≤ q l ^ A →
      edge r l ≤ P.re ∧ P.yCost m ≤ q l ^ power α A m ∧ P.jetCost m ≤ q l ^ power α A m := by
  filter_upwards [StripTimes.power_absorbed 1 (5/4) zero_lt_one,
    PacketBudget.tendsto_next.eventually_ge_atTop 1,
    StripTimes.tendsto_q.eventually_ge_atTop (√2 + ((m:ℝ)+1)),
    StripTimes.tendsto_q.eventually_ge_atTop 2] with l hLQ hL hc hq
  rw [one_mul,Real.rpow_one] at hLQ
  change nextScale l ≤ q l at hLQ
  have hl := zero_lt_one.trans_le hL
  have h₁ := one_le_two.trans hq
  have hp := q_pos l
  intro P h₀ hs hη hB hD
  have he : start l = P.r₀ := by
    rw [h₀,start,Real.rpow_neg hl.le,one_div]
    norm_cast
  have hedge : edge r l ≤ P.re := by
    rw [edge,he]
    exact mul_le_mul_of_nonneg_left (Real.exp_monotone (by linarith only [hs])) P.rpos.le


  let d := max (max A (40 * singularOrder α)) 78
  have hd : 1 ≤ d := le_trans (by norm_num : 1 ≤ 78) (le_max_right _ _)
  have hₐ : A ≤ d := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : (P.η)⁻¹ ≤ q l ^ d := by
    rw [hη,jetRatio,one_div,inv_pow,inv_inv,← pow_mul]
    exact (pow_le_pow_left₀ hl.le hLQ _).trans (pow_le_pow_right₀ h₁
      ((le_max_right _ _).trans (le_max_left _ _)))
  have h₃ : (P.r₀)⁻¹ ≤ q l ^ d := by
    rw [h₀,one_div,inv_inv]
    exact (pow_le_pow_left₀ hl.le hLQ _).trans (pow_le_pow_right₀ h₁ (le_max_right _ _))
  have hm : q l ^ d ≤ q l ^ (d * (m+2)) :=
    pow_le_pow_right₀ h₁ (Nat.le_mul_of_pos_right _ (by omega))
  have hg : q l ^ (d*(m+2)) + q l ^ (d*(m+2)) ≤ q l ^ power α A m := by
    rw [← two_mul,power,pow_succ']
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  have h₄ : √2 + ((m:ℝ)+1) ≤ q l ^ d := by
    refine hc.trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ h₁ hd
  have h₅ : (q l ^ d)^(m+1) ≤ q l ^ (d * (m+2)) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ h₁ (Nat.mul_le_mul_left _ (by omega))
  refine ⟨hedge,?_,?_⟩
  · unfold Moving.yCost
    refine le_trans (add_le_add ?_ ((hD.trans (pow_le_pow_right₀ h₁ hₐ)).trans hm)) hg
    refine (mul_le_mul h₃ h₄ (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h₁ (by rw [Nat.mul_add,Nat.mul_two]; omega)
  · exact (add_le_add
      ((pow_le_pow_left₀ P.Bpos.le (hB.trans (pow_le_pow_right₀ h₁ hₐ)) _).trans h₅)
      ((pow_le_pow_left₀ (inv_pos.mpr P.ηpos).le h₂ _).trans h₅)).trans hg


variable {α : ℝ} {m : ℕ}

/-- Full source and difference bounds in Y and Z, with an arbitrary
power of ε left over and with no remaining assumption on comparison
constants. -/
theorem source_scaled {r : ℝ} (hr : 0 < r) (A : ℕ) (B : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving,
      P.r₀ = 1 / nextScale l ^ 78 → P.h * P.S ≤ r * nextScale l →
      P.η = jetRatio α (nextScale l) → P.B ≤ q l ^ A → P.D ≤ q l ^ A →
      ∀ {X : Type*} [TopologicalSpace X] {ε C H T : ℝ} {a : X → Path}
        {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
        (O : Observation (domain ε) m F)
        {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
        {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m},
        MovingEstimates P ε α C H l (Real.exp (-(7*r*nextScale l))) m a τ L U g →
        ∀ z u, ‖plain P.W ε C H l m u‖ ≤ 1/32 →
          P.Y O (g z u) ≤ epsilon l ^ B ∧
          ∀ v, ‖plain P.W ε C H l m v‖ ≤ 1/32 →
            P.Y O (g z u - g z v) ≤ epsilon l ^ B * (P.Z O).mass (u-v) := by
  filter_upwards [prices α r A m,
    source_small (α:=α) (m:=m) hr (power α A m) B] with l hp h
  intro P h₀ hs hη hB hD
  obtain ⟨h₁,h₂,h₃⟩ := hp P h₀ hs hη hB hD
  rw [Real.rpow_natCast] at h
  exact h P h₁ h₂ h₃

end Late
end GsqgSingular.YoungStrip

