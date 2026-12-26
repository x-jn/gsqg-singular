/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungMoment
public import GsqgSingular.PreparedYoungControl
public import GsqgSingular.LateAnalyticDefs
public import GsqgSingular.YoungStripLateWeighted

@[expose] public section

/-!
# The unit time weight and the initial graph

Removing the allowance before comparing the two polynomial weights
avoids any inverse power of the exponentially small initial amplitude.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Real Filter
open scoped Topology ENNReal

namespace GsqgSingular.PreparedYoung
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving)
open YoungStrip.Late (uniform normalize normalize_coeff)
open StripTimes (epsilon nextScale)

variable {P : Moving} {G : Grid} {E : Set ℝ} [CompactSpace E]
    {K C D l : ℝ} {m : ℕ}

abbrev units (P : Moving) (G : Grid) (K : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  (normalize G (ENNReal.ofReal K) P.W).map E m

theorem unit_plain (S : P.Stretch) (x : P.Paths G K E m) :
    ‖S.toPlain x‖ ≤ S.maxScale^m * ‖units P G K E m x‖ := by
  refine hasSum_le ?_ (hasSum_weight _) ((hasSum_weight _).mul_left (S.maxScale^m))
  intro j
  rw [S.coeff_toPlain,units,normalize_coeff]
  have hp := pow_nonneg S.nonneg m
  refine S.plainWeight_le (mul_nonneg hp (weight_nonneg ..)) fun t => ?_
  have ha := Moving.A_compare S.large (S.pos t).le zero_le_one (show S.lam t ≤ S.maxScale * 1 by
    rw [mul_one]; exact S.upper t) (G.freq j) (Horizontal.Capped.coeff x j t)
  have hw := (atFreq (uniform P.W) (ENNReal.ofReal K) (G.freq j)).le_envelope
    (G.freq j) (Horizontal.Capped.coeff x j) t
  rw [factor_eq,show (uniform P.W).w t = 1 from rfl,div_one] at hw
  unfold LateGraph.Moving.Stretch.plainWork
  refine (mul_le_mul_of_nonneg_left ha (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hw hp

theorem unit_slow (S : P.Stretch) {u : P.Paths G K E m}
    (h : ∀ (W : Weights P.Time) (w : Space G (ENNReal.ofReal K) W E m),
      (∀ i, Horizontal.Capped.coeff w i = Horizontal.Capped.coeff u i) → (∀ t, W.w t = 1) →
      (∀ t, W.ω t ≤ 1) → (∀ t, W.ρ t ≤ P.base) → ‖w‖ ≤ C) :
    ‖units P G K E m u‖ ≤ C ∧ ‖S.toPlain u‖ ≤ S.maxScale^m * C := by
  have hu := h (uniform P.W) (units P G K E m u) (normalize_coeff u)
    (fun _ => rfl) (fun _ => le_rfl) fun t => (P.radius_bounds t).2
  exact ⟨hu,(unit_plain S u).trans (mul_le_mul_of_nonneg_left hu (pow_nonneg S.nonneg _))⟩

theorem unit_fast {u : P.Paths G K E m} (h : Moment C (fun _ => P.r₀) u)
    (hK : 0 ≤ K) : ‖units P G K E m u‖ ≤ C * P.r₀ :=
  h.ordinary (V:=uniform P.W) hK (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => rfl) (normalize_coeff u) P.rpos.le (fun _ => le_rfl)

theorem unit_room (C : ℝ) : ∀ᶠ l : ℝ in atTop,
    epsilon l ^ 3 + C * (1 / nextScale l ^ 78) ≤ 1 / 64 := by
  filter_upwards [PacketBudget.tendsto_next.eventually_gt_atTop 0,
    small_epsilon 0 (by norm_num : (0:ℝ) < 1/128),
    PacketBudget.tendsto_next.eventually
      (PacketBudget.power_small C (by norm_num : (-78:ℝ) < 0)
        (by norm_num : (0:ℝ) < 1/128))] with l hL he hc
  rw [Real.rpow_zero,mul_one] at he
  rw [Real.rpow_zero,mul_one,Real.rpow_neg hL.le,Real.rpow_ofNat,← one_div] at hc
  have hε : 0 < epsilon l := exp_pos _
  have he' : epsilon l ^ 3 ≤ (1/128:ℝ)^3 := pow_le_pow_left₀ hε.le he 3
  linarith only [he',hc]

theorem initial_room {u v : P.Paths G K E m} (hK : 0 ≤ K)
    (h₀ : P.r₀ = 1 / nextScale l ^ 78) (hs : ‖units P G K E m u‖ ≤ epsilon l ^ 3)
    (hv : Moment C (fun _ => P.r₀) v)
    (hr : epsilon l ^ 3 + C * (1 / nextScale l ^ 78) ≤ 1 / 64) :
    ‖units P G K E m (u+v)‖ ≤ 1 / 64 := by
  rw [map_add]
  have h := unit_fast hv hK
  rw [h₀] at h
  exact (norm_add_le ..).trans ((add_le_add hs h).trans hr)

end GsqgSingular.PreparedYoung
