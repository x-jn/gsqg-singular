/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepFirstEnergy

@[expose] public section

/-!
# Uniform energy estimate and initial operator on positive frequencies

Every frequency above 7/2 starts at zero. Below the cutoff, the
projection is fixed independently of the source. In particular a
difference of sources obeys precisely the same endpoint conditions.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε a k f : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)
    {N N' X : ℝ → FullGraph ν} {U : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}

def firstSeed (f k : ℝ) (U : Graph ν →L[ℝ] Graph ν)
    (hN : IntervalIntegrable N volume a 0) : FullGraph ν :=
  if k ≤ 7/2 then firstInitial σ p f k U hN else 0

theorem firstSeed_sub (ha : a ≤ 0) (f k : ℝ) (U : Graph ν →L[ℝ] Graph ν)
    (hN : IntervalIntegrable N volume a 0) (hN' : IntervalIntegrable N' volume a 0) :
    firstSeed σ p f k U hN - firstSeed σ p f k U hN' =
      firstSeed σ p f k U (hN.sub hN') := by
  by_cases hk : k ≤ 7/2
  · simpa only [firstSeed,ite_eq_left hk] using firstInitial_sub σ p ha f k U hN hN'
  · simp [firstSeed,hk]

theorem firstSeed_high (hk : 7/2 < k) (hN : IntervalIntegrable N volume a 0) :
    firstSeed σ p f k U hN = 0 := ite_eq_right hk.not_ge

theorem firstSeed_full (M : ℕ) :
    ∃ C > 0, ∀ {L P f k a : ℝ} {U : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
      {N X : ℝ → FullGraph ν},
      1 ≤ L → Band.kc ν q 0 ≤ L → P ∈ Icc 1 (L^20) → 0 ≤ a →
      ∀ hf : Tuned ν q R (1/L^40) f, 0 < k →
      Choice ν q (f*k) (f*(1/L^40)) U Y →
      ∀ hN : IntervalIntegrable N volume (-(L^40)) 0,
        (Schedule.frozen (-(L^40)) 0 f 0 (hf.pos σ p).le le_rfl).GraphSolution q k N
          (-(L^40)) (firstSeed σ p f k U hN) X →
        (∀ᵐ r ∂volume.restrict (Icc (-(L^40)) 0),
          Real.exp (firstRadius f P (L^40) r * k) * (1 + |k|)^M *
            ‖N r‖ ≤ (1/L^78)^2 * a) →
        let V := vSup (-(L^40)) (firstRadius f P (L^40)) (fun _ => 1/L^78)
          M k (pairPath σ p X)
        0 ≤ V ∧ V ≤ C * linearCost L P k * (1/L^78) * a := by
  obtain ⟨C₁,hC₁,h₁⟩ := first_low_full σ p M
  obtain ⟨C₂,hC₂,h₂⟩ := first_high_full σ p M
  refine ⟨max C₁ C₂,hC₁.trans_le (le_max_left _ _),?_⟩
  intro L P f k a U Y N X hL hm hp ha hf hk hU hN hx hg V
  have hl : 0 ≤ linearCost L P k := zero_le_one.trans (linearCost_one hL hp.1 k)
  have hL₀ := zero_lt_one.trans_le hL
  have hmax {C : ℝ} (hc : C ≤ max C₁ C₂) :
      C * linearCost L P k * (1/L^78) * a ≤ max C₁ C₂ * linearCost L P k * (1/L^78) * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hl)
      (by positivity)) ha
  unfold firstSeed at hx
  split at hx
  · rename_i hd
    obtain ⟨hp₀,hb⟩ := h₁ hL hm hp.1 ha hf ⟨hk,hd⟩ hU hN hx hg
    exact ⟨hp₀,hb.trans (hmax (le_max_left _ _))⟩
  · rename_i hd
    obtain ⟨hp₀,hb⟩ := h₂ hL hp ha hf (lt_of_not_ge hd) hN hx hg
    exact ⟨hp₀,hb.trans (hmax (le_max_right _ _))⟩

end GsqgSingular.WeightedStep
