module

public import GsqgSingular.PropagatorCappedSource

@[expose] public section

/-! # Exponential decay of the discarded part of a moving source

We use the lattice estimate for the ordinary total order, after
paying for the source time weights. The time supremum is inside
each frequency summand. Only the input is being estimated.
-/

noncomputable section
namespace GsqgSingular.Propagator

open MeasureTheory Set Filter Horizontal Horizontal.VerticalJet
open WeightedStep (price extend_on)
open Capped (Grid)

variable {ε α L K P Q S f h g i k s D : ℝ} {φ : ℝ → ℝ}
    {b c M : ℕ} {J : ℕ → ℝ} {w : StripProfile α ε φ}
    {N : C(Icc s 0,Jet (domain ε) M)}

structure DiscardScale (L P f Q S h s D : ℝ) : Prop where
  large : 1 ≤ L
  scale : 2 ≤ Q
  ordered : L ≤ Q
  divisor : 1 ≤ P
  early : 1 ≤ D
  frequency : 0 < f
  duration : 0 < S
  growth : 0 ≤ h
  start : s ∈ Icc (-(Q^2)) (-S)

namespace DiscardScale

variable (H : DiscardScale L P f Q S h s D)

include H in
theorem radius (t : Icc s 0) : baseRadius f P / 2 ≤ movingRadius f P Q S t :=
  (movingRadius_bounds H.frequency (zero_lt_one.trans_le H.divisor)
    (zero_lt_one.trans_le (one_le_two.trans H.scale)) H.duration
    (H.start.1.trans H.start.2) (Icc_subset_Icc_left H.start.1 t.property)).1

def weights : Weights (Icc s 0) where
  ω := 1
  ρ := ⟨fun t => movingRadius f P Q S t,(movingRadius_continuous f P Q S).comp
    continuous_subtypeVal⟩
  w := 1
  ω_pos _ := zero_lt_one
  ρ_nonneg t := le_trans (by
    have hf := H.frequency
    have hp := zero_lt_one.trans_le H.divisor
    unfold baseRadius
    positivity) (H.radius t)
  w_pos _ := zero_lt_one

end DiscardScale

theorem CappedSource.weight (hN : CappedSource w K L P f Q S h b c k g i J N)
    (H : DiscardScale L P f Q S h s D) (hK : 0 ≤ K) :
    Capped.weight H.weights (ENNReal.ofReal K) k N ≤
      Q^(discardPower α M b c) * price M L P D k g i J := by
  have hq := zero_lt_one.trans_le (one_le_two.trans H.scale)
  have hp := hN.price_nonneg (zero_lt_one.trans_le H.large)
    (zero_le_one.trans H.divisor) (zero_le_one.trans H.early)
  refine (Capped.atFreq H.weights (ENNReal.ofReal K) k).envelope_le k N
    (mul_nonneg (pow_nonneg hq.le _) hp) ?_
  intro t
  rw [Capped.factor_eq,Capped.height_finite hK]
  change Real.exp (movingRadius f P Q S t * min |k| K) / 1 * A 1 k (N t) ≤ _
  have ht := hN.total H.large H.scale H.ordered H.divisor H.early H.duration H.growth
    H.start.2 t t.property
  rw [extend_on _ t.property] at ht
  rw [div_one]
  exact ht

variable {G : Grid} {F : ℤ → C(Icc s 0,Jet (domain ε) M)}
    {a u : ℤ → ℝ} {A₀ : ℤ → ℕ → ℝ}

def tailMass (G : Grid) (K : ℝ) (F : ℤ → C(Icc s 0,Jet (domain ε) M))
    (j : {j : ℤ // K < |G.freq j|}) :=
  ⨆ t : Icc s 0, A 1 (G.freq j) (F j t)

/-- An arbitrary summable choice of the ev:source controls. -/
theorem ev_discard_controls (H : DiscardScale L P f Q S h s D) (hK : 0 ≤ K)
    (hF : ∀ j, CappedSource w K L P f Q S h b c (G.freq j) (a j) (u j) (A₀ j) (F j))
    (hp : Summable fun j => price M L P D (G.freq j) (a j) (u j) (A₀ j)) :
    Summable (tailMass G K F) ∧
      (∑' j, tailMass G K F j) ≤
      Q^(discardPower α M b c) * Real.exp (-(baseRadius f P / 2 * K)) *
      ∑' j, price M L P D (G.freq j) (a j) (u j) (A₀ j) := by
  let W := H.weights
  let U (j : ℤ) := Capped.weight W (ENNReal.ofReal K) (G.freq j) (F j)
  have h (j : ℤ) := (hF j).weight H hK
  have hm := hp.mul_left (Q^(discardPower α M b c))
  have hu : Summable U := Summable.of_nonneg_of_le
    (fun _ => Capped.weight_nonneg _ _ _ _) h hm
  have hv : Capped.Finite G (ENNReal.ofReal K) W F := hu
  have hb := Capped.discard hK zero_le_one (W := W) H.radius (fun _ => le_rfl) hv.toSpace
  rw [hv.coefficient,hv.norm,one_mul] at hb
  have hs := hu.tsum_le_tsum h hm
  rw [tsum_mul_left] at hs
  refine ⟨hb.1,hb.2.trans ?_⟩
  rw [mul_comm (Q^(discardPower α M b c)),mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

end GsqgSingular.Propagator
