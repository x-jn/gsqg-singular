/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepWindow
public import GsqgSingular.PropagatorTracePower

@[expose] public section

/-!
# Explicit choice of the vertical growth exponent on the moving strip

The gain needed at the junction depends on the trace estimate, the
growth power used in the energy weight and the vertical order, but on
neither the mesh nor the frequency cutoff.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter Propagator Hyperplane
open Propagator.StripProfile (traceExponent traceCutoff trace_cost earlyCost lateCost)

def jetFloor (α E : ℝ) (M d b : ℕ) : ℕ :=
  traceExponent α ⌈E⌉₊ 4 * (M+1) + (d+1) + b + 1

def slopeCost (F C : ℝ) := lateCost (F+1) C / (3/4*F)

theorem slopeCost_bound {F f C : ℝ} (hF : 0 < F) (hC : 0 ≤ C) (hf : 3/4*F ≤ f) :
    0 ≤ slopeCost F C ∧ lateCost (F+1) C ≤ slopeCost F C * f := by
  have h := StripProfile.lateCost_nonneg (by positivity : 0 ≤ F+1) hC
  have hk : 0 ≤ slopeCost F C := div_nonneg h (by positivity)
  refine ⟨hk,?_⟩
  calc
    _ = slopeCost F C * (3/4*F) :=
      (div_mul_cancel₀ _ (by positivity : 3/4*F ≠ 0)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hf hk

set_option maxHeartbeats 600000 in
theorem moving_budget {α F C : ℝ} (E : ℝ) (M d b : ℕ)
    (hα : α < 2) (hF : 0 < F) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {P f : ℝ} {c : ℕ}, P ∈ Icc 1 (L^20) →
      3/4 * F ≤ f → jetFloor α E M d b ≤ c →
      let Q := scaleQ L
      let m := rate f P (Q^2)
      let A := Q^⌈E⌉₊
      let δ := traceCutoff α ⌈E⌉₊ 4 Q
      let A₀ := earlyCost α A C δ
      let C₀ := A*C*δ^(2-α)
      4*(64*slopeCost F C*(3/4*F)⁻¹) ≤ L ∧
      Q^b ≤ jetRatio α L * Q^c ∧ δ ∈ Ioc 0 1 ∧ 0 ≤ A₀ ∧ 0 ≤ C₀ ∧
      C₀ * (1/m) ≤ 1/2 ∧ earlyGain M F (Q^d) A₀ m * Q^b ≤ (1/L^40)/4 * Q^c := by
  have hF₀ : 0 < 3/4*F := by positivity
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 41,
    eventually_ge_atTop (4*(1 + lowFactor M F)),
    eventually_ge_atTop (4*(64*slopeCost F C*(3/4*F)⁻¹)),
    scaleQ_tendsto.eventually_ge_atTop (2 + lowFactor M F),
    scaleQ_tendsto.eventually_ge_atTop 4,scaleQ_tendsto.eventually_ge_atTop C,
    scaleQ_tendsto.eventually_ge_atTop (64/(3/4*F)),scaleQ_large 20,
    scaleQ_large (40*singularOrder α)]
    with L hL hl hG hlarge hQF hQ hQC hq hsize hstep
  intro P f c hp hf hc Q m A δ A₀ C₀
  have hq₁ : 1 ≤ Q := scaleQ_ge_one L
  have hq₀ : 0 < Q := scaleQ_pos L
  have hp₀ := zero_lt_one.trans_le hp.1
  have hm : 0 < m := rate_pos (hF₀.trans_le hf) hp₀ (by positivity)
  have hA : 0 ≤ A := pow_nonneg hq₀.le _
  have hR : 1/m ∈ Icc (0:ℝ) (Q^4) := inverse_rate hq₁ hp hsize hF₀ hf hq
  obtain ⟨hd,hsmall,hA₀,hD⟩ := trace_cost ⌈E⌉₊ 4 hα hQ
    ⟨hA,le_rfl⟩ ⟨hC,hQC⟩ hR
  have hd₀ : 0 < δ := hd.1
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hbc : b+1 ≤ c := by unfold jetFloor at hc; omega
  exact ⟨hlarge,jet_power hL hq₁ hstep hbc,hd,hA₀,hC₀,hsmall,
    power_gap (e := traceExponent α ⌈E⌉₊ 4) hL hl hG hA₀ hm hQF hD hc⟩

end GsqgSingular.WeightedStep
