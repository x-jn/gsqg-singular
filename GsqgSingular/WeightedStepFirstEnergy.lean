/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepFrozen

@[expose] public section

/-!
# Full graph energy on the first lattice

The estimates here apply to the actual integral graph equation,
whether the solution was first constructed in L² or in the jet space.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)

theorem first_low_full (M : ℕ) :
    ∃ C > 0, ∀ {L P f k a : ℝ} {U : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
      {N X : ℝ → FullGraph ν},
      1 ≤ L → Band.kc ν q 0 ≤ L → 1 ≤ P → 0 ≤ a →
      ∀ hf : Tuned ν q R (1/L^40) f, k ∈ Ioc (0:ℝ) (7/2) →
      Choice ν q (f*k) (f*(1/L^40)) U Y →
      ∀ hN : IntervalIntegrable N volume (-(L^40)) 0,
        (Schedule.frozen (-(L^40)) 0 f 0 (hf.pos σ p).le le_rfl).GraphSolution q k N
          (-(L^40)) (firstInitial σ p f k U hN) X →
        (∀ᵐ r ∂volume.restrict (Icc (-(L^40)) 0),
          Real.exp (firstRadius f P (L^40) r * k) * (1 + |k|)^M *
            ‖N r‖ ≤ (1/L^78)^2 * a) →
        let V := vSup (-(L^40)) (firstRadius f P (L^40)) (fun _ => 1/L^78)
          M k (pairPath σ p X)
        0 ≤ V ∧ V ≤ C * linearCost L P k * (1/L^78) * a := by
  obtain ⟨C,hC,hmain⟩ := first_low σ p M
  refine ⟨2*C,by positivity,?_⟩
  intro L P f k a U Y N X hL hmax hp ha hf hk hU hN hx hg V
  have hL₀ := zero_lt_one.trans_le hL
  have ht : -(L^40) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hc := ((Schedule.frozen (-(L^40)) 0 f 0 (hf.pos σ p).le le_rfl).graphSolution_iff
    σ p k).mp hx
  rw [show 2*C*linearCost L P k*(1/L^78)*a = 2*(C*linearCost L P k*(1/L^78)*a) by ring]
  refine first_pair σ p ht (firstRadius_continuous _ _ _).continuousOn
    (by positivity) hc.continuousOn ?_
  intro d
  refine ⟨_,frozen_parts σ p d ht (hf.pos σ p).le hk.1.le hN hx,?_⟩
  exact (hmain hL hmax hp ha hf hk hU (part_integrable σ p d hN)
    (part_bound σ p d hg)).2

theorem first_high_full (M : ℕ) :
    ∃ C > 0, ∀ {L P f k a : ℝ} {N X : ℝ → FullGraph ν},
      1 ≤ L → P ∈ Icc 1 (L^20) → 0 ≤ a →
      ∀ hf : Tuned ν q R (1/L^40) f, 7/2 < k →
      IntervalIntegrable N volume (-(L^40)) 0 →
      (Schedule.frozen (-(L^40)) 0 f 0 (hf.pos σ p).le le_rfl).GraphSolution q k N
        (-(L^40)) 0 X →
      (∀ᵐ r ∂volume.restrict (Icc (-(L^40)) 0),
        Real.exp (firstRadius f P (L^40) r*k) * (1+|k|)^M * ‖N r‖ ≤ (1/L^78)^2 * a) →
      let V := vSup (-(L^40)) (firstRadius f P (L^40)) (fun _ => 1/L^78)
        M k (pairPath σ p X)
      0 ≤ V ∧ V ≤ C * linearCost L P k * (1/L^78) * a := by
  have hh := highBound_nonneg σ p 0
  let C := 32 * (highBound σ p 0 + 1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2*C,by positivity,?_⟩
  intro L P f k a N X hL hp ha hf hk hN hx hg V
  have hL₀ := zero_lt_one.trans_le hL
  have hP := zero_lt_one.trans_le hp.1
  have ht : -(L^40) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hk₀ : 0 ≤ k := by linarith
  have hc := ((Schedule.frozen (-(L^40)) 0 f 0 (hf.pos σ p).le le_rfl).graphSolution_iff
    σ p k).mp hx
  rw [show 2*C*linearCost L P k*(1/L^78)*a = 2*(C*linearCost L P k*(1/L^78)*a) by ring]
  refine first_pair σ p ht (firstRadius_continuous _ _ _).continuousOn
    (by positivity) hc.continuousOn ?_
  intro d
  refine ⟨_, high_parts σ p d hk₀ ht hN hx,?_⟩
  have hmain := first_high σ p M hk hL hp (hf.pos σ p) hf.lower ha
    (part_integrable σ p d hN) (part_bound σ p d hg)
  refine hmain.2.2.1.trans ?_
  rw [linearCost_high hL P (by rw [abs_of_nonneg hk₀]; exact hk)]
  apply mul_le_mul_of_nonneg_right _ ha
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ = 32 * highBound σ p 0 * (P * L^40) := by ring
    _ ≤ C * (P * L^41) := mul_le_mul (by unfold C; linarith)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) hP.le)
      (by positivity) hC.le

end GsqgSingular.WeightedStep
