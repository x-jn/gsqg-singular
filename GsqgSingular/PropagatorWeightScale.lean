module

public import GsqgSingular.PropagatorWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Admissibility of the prescribed weights at large L

All inequalities needed to compare weights are simultaneous in the
jet index and independent of the frequency and exterior data. The
threshold can depend on the fixed constants c₀, C₆, C₇ and the order.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Filter
open scoped Topology

variable {L c₀ C₆ C₇ : ℝ} {d : ℕ}

/-- A fixed power of Q fits inside the exponential amplitude decay at -S. -/
theorem amplitude_reserve (hc : 0 < c₀) (D : ℝ) :
    ∀ᶠ L in (atTop : Filter ℝ), ∀ r₀ h S : ℝ, 0 ≤ r₀ → h * S = c₀ * L →
      Real.exp ((Real.log L)^2) ^ D * amplitude r₀ h (-S) ≤ r₀ := by
  have hlim : Tendsto (fun L : ℝ => (Real.log L)^2 * D / L) atTop (𝓝 0) := by
    simpa only [Real.rpow_two,Real.rpow_one,zero_mul,div_mul_eq_mul_div] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.mul_const D
  filter_upwards [hlim.eventually (gt_mem_nhds hc),eventually_gt_atTop 0] with L hl hL
  intro r₀ h S hr he
  have hd : (Real.log L)^2 * D < c₀ * L := (div_lt_iff₀ hL).mp hl
  rw [amplitude,mul_neg,he,← Real.exp_mul,mul_left_comm,← Real.exp_add]
  exact mul_le_of_le_one_right hr (Real.exp_le_one_iff.mpr (by linarith only [hd]))

theorem scale_dominates_power (hL : 1 ≤ L) {m : ℕ} (hm : (m : ℝ) ≤ Real.log L) :
    L^m ≤ Real.exp ((Real.log L)^2) := by
  have hp := zero_lt_one.trans_le hL
  rw [← Real.log_le_log_iff (pow_pos hp _) (Real.exp_pos _),Real.log_pow,Real.log_exp,sq]
  exact mul_le_mul_of_nonneg_right hm (Real.log_nonneg hL)

/-- The ratio needed to pay for the loss from the lower jets. -/
theorem ratio_at_scale (hL : 1 ≤ L) (hd : 40 * (d:ℝ) ≤ Real.log L)
    (hC : C₆ + 1 ≤ C₇) :
    let Q := Real.exp ((Real.log L)^2)
    Q^C₆ ≤ (1/L^40)^d * Q^C₇ := by
  let Q := Real.exp ((Real.log L)^2)
  have hQ : 1 ≤ Q := Real.one_le_exp (sq_nonneg _)
  have hq := zero_lt_one.trans_le hQ
  have hL₀ := zero_lt_one.trans_le hL
  have hp : (L^40)^d ≤ Q := by
    rw [← pow_mul]
    exact scale_dominates_power hL (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hd)
  calc
    Q^C₆ ≤ (1/L^40)^d * Q^(C₆+1) := by
      rw [one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),
        Real.rpow_add hq,Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ hC) (by positivity)

/-- At sufficiently large scales the energy and jet weights satisfy
both ratio and square hypotheses of ev:wratio, simultaneously. -/
theorem weights_eventually (hc : 0 < c₀) (h₆ : 0 ≤ C₆) (h₇ : C₆ + 1 ≤ C₇)
    (M d : ℕ) :
    ∀ᶠ L in (atTop : Filter ℝ),
      let Q := Real.exp ((Real.log L)^2)
      let Γ := Q^C₆
      let B := Q^C₇
      let η := (1/L^40)^d
      0 < η ∧ η ≤ 1 ∧ 1 ≤ Γ ∧ 1 ≤ B ∧ Γ ≤ η * B ∧
        ∀ r₀ h S : ℝ, 0 ≤ r₀ → h * S = c₀ * L →
          Γ^2 * amplitude r₀ h (-S) ≤ r₀ ∧
          ∀ j ≤ M, (B^(j+1))^2 * amplitude r₀ h (-S) ≤ r₀ := by
  filter_upwards [amplitude_reserve hc (C₆ * ((2:ℕ):ℝ)),
    amplitude_reserve hc (C₇ * ((M+1:ℕ):ℝ) * ((2:ℕ):ℝ)),
    Real.tendsto_log_atTop.eventually_ge_atTop (40 * (d:ℝ)),eventually_ge_atTop 1]
      with L h₁ h₂ hd hL
  let Q := Real.exp ((Real.log L)^2)
  have hQ : 1 ≤ Q := Real.one_le_exp (sq_nonneg _)
  have hL₀ := zero_lt_one.trans_le hL
  have hμ : (1 / L^40) ≤ 1 :=
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)).trans_eq one_div_one
  have hB := Real.one_le_rpow hQ (by linarith only [h₆,h₇] : 0 ≤ C₇)
  refine ⟨pow_pos (by positivity) _,pow_le_one₀ (by positivity) hμ,
    Real.one_le_rpow hQ h₆,hB,ratio_at_scale hL hd h₇,?_⟩
  intro r₀ h S hr he
  have hΓ := h₁ r₀ h S hr he
  have hu := h₂ r₀ h S hr he
  rw [Real.rpow_mul_natCast (Real.exp_pos _).le] at hΓ
  rw [Real.rpow_mul_natCast (Real.exp_pos _).le,Real.rpow_mul_natCast (Real.exp_pos _).le] at hu
  refine ⟨hΓ,fun j hj => le_trans ?_ hu⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ hB (Nat.succ_le_succ hj)) 2) (amplitude_nonneg hr h _)

end GsqgSingular.Propagator
