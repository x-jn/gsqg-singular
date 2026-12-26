/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileClockData
public import GsqgSingular.EarlyEnergyGain

@[expose] public section

/-!
# The energy clock from the physical time change

All powers are taken at the same parent scale. Both upper and inverse
weights are bounded through any fixed derivative order.
-/

noncomputable section
open Set Filter Real

namespace GsqgSingular.EarlyProfile

open MovingFrame (Frame Mat)
open TimeChange (speed longitudinal freq)
open FirstStretch (Box)
open StripTimes (exponent nextScale q)
open EarlyEnergy (Clock Caps)

variable {T P c C τ l L Q α f S t lo hi : ℝ} {N : ℝ → Mat} {F : Frame T N} {b : ℝ → ℝ}

variable (hD : TimeChange.Data T P c C τ l L Q F b) (hl : 1 ≤ l) (hf : 0 < f)
  (hS : S ∈ Icc 0 T) (hQ : 1 ≤ Q) (hC : 4*C ≤ Q)
  (hN : ContinuousOn N (Icc 0 T)) (hB : ∀ r ∈ Icc 0 T, Box (N r) (C*P))
  (htime : l^2*(1+2*S) ≤ Q)

def frameClock : Clock where
  T := S
  N := Q^5
  P := l^2
  S := Q^4
  H := Q^3
  p := stretchRatio S f F
  χ := longitudinal F
  time := hS.1
  nOne := one_le_pow₀ hQ
  pOne := one_le_pow₀ hl
  hNonneg := zero_le_one.trans (one_le_pow₀ hQ)
  budget := clock_budget hQ htime
  cont := HasDerivWithinAt.continuousOn (ratio_clock hD hf hS).2.2.1
  chi := strain_continuous F hS.2 hN
  pos := (ratio_clock hD hf hS).2.1
  endp := (ratio_clock hD hf hS).1
  deriv := fun r hr => ((ratio_clock hD hf hS).2.2.1 r
    (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  cost := fun _ ht => strain_bound hD hC (hB _ (Icc_subset_Icc_right hS.2 ht))
    (Icc_subset_Icc_right hS.2 ht)
  ratio := (ratio_clock hD hf hS).2.2.2

theorem clock_gain (ha : 1 < α) (hb : α < 2) (hfQ : f ≤ Q)
    (hjoin : TimeChange.freq f T F.g S = Q ^ StripTimes.exponent α) (ht : t ∈ Icc 0 S) :
    let k := frameClock hD hl hf hS hQ hC hN hB htime
    speed α (Q*P) T F.g t * k.h t ^ (1-α) ≤ Q ^ (-992:ℝ) := by
  let k := frameClock hD hl hf hS hQ hC hN hB htime
  have ht' : t ∈ Icc 0 k.T := ht
  have hg := frame_gain (π₀ := k.aux t) ha hb hD hQ hf hfQ hS hjoin ht
    (k.aux_one ht') (k.K_high ht')
  have hp := mul_pos (zero_lt_one.trans_le k.nOne) (k.aux_pos ht')
  change speed α (Q*P) T F.g t * (k.N * k.aux t)⁻¹ ^ (1-α) ≤ _
  rw [Real.inv_rpow hp.le,← Real.rpow_neg hp.le,neg_sub]
  exact hg


/-- Clock and all its scales at the same threshold. This includes the
derivative weights, their reciprocal bounds, and the signed gain in
the kernel estimate. -/
theorem physical_clock {C hi lo α : ℝ}
    (ha : 1 < α) (hb : α < 2) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hc : 1 ≤ C) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {T P c τ f S : ℝ} {N : ℝ → Mat} {F : Frame T N} {b : ℝ → ℝ},
      TimeChange.Data T P c C τ l (nextScale l) (q l) F b →
      f ∈ Icc lo hi → S ∈ Icc 0 T → TimeChange.freq f T F.g S = q l ^ StripTimes.exponent α →
      ContinuousOn N (Icc 0 T) → (∀ r ∈ Icc 0 T, Box (N r) (C*P)) →
      ∃ k : Clock, k.T = S ∧ k.N = q l ^ 5 ∧ k.P = l^2 ∧ k.S = q l ^ 4 ∧
        k.χ = longitudinal F ∧ k.p = stretchRatio S f F ∧
        ∀ r ∈ Icc 0 S,
          Caps m (k.p r) (k.h r) (exp ((((m:ℝ)+1)*(frequencyExponent C hi lo+1))*l)) ∧
          speed α (q l * P) T F.g r * k.h r ^ (1-α) ≤ q l ^ (-992:ℝ) := by
  have hi' := hlo.trans_le hhi
  have hC' := zero_lt_one.trans_le hc
  have hG : 0 ≤ frequencyExponent C hi lo := by unfold frequencyExponent; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ), StripTimes.tendsto_q.eventually_ge_atTop (4*C),
    StripTimes.tendsto_q.eventually_ge_atTop hi, clock_size, EarlyEnergy.clock_caps hG m]
    with l hl hQ hmax hsize hcap
  intro T P c τ f S N F b hD hf hS hjoin hn hB
  have htime := hsize S (hS.2.trans hD.time)
  have hfp := hlo.trans_le hf.1
  have hq := StripTimes.q_ge_one l
  let k := frameClock hD hl hfp hS hq hQ hn hB htime
  refine ⟨k,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro r hr
  exact ⟨hcap _ _ (k.scale hr)
      (ratio_floor hD hlo hf hc hl hS hq (zero_lt_one.trans ha) hjoin hr),
    clock_gain hD hl hfp hS hq hQ hn hB htime ha hb (hf.2.trans hmax) hjoin hr⟩

end GsqgSingular.EarlyProfile
