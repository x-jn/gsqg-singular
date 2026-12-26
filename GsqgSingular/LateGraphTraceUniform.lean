/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphTraceActual
public import GsqgSingular.WeightedStepUniform

@[expose] public section

/-!
# All horizontal and vertical orders above one scale threshold

The exponent is fixed before choosing the clock and source.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set MeasureTheory Real Filter
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Capped Propagator Hyperplane WeightedStep StripTimes
open Band (density Scales)
open Moving (divide moments startAt)
open Motion (Solver initialPrice tinyPrice)

variable {L E α ε R Q K C : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  (w : StripProfile α ε φ) (σ : Scales (α-1) R ε) (m b c : ℕ)

namespace Motion

theorem traces_uniform (E C : ℝ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) :
    ∃ d : ℕ → ℕ → ℕ, ∀ᶠ l : ℝ in atTop, ∀ n p : ℕ, ∀ (A : Motion (nextScale l) E),
      A.f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi →
      ∀ {U Y F}, A.Solver w σ m b c C U Y F →
      ∀ {G : Grid} {K : ℝ} {N V X : (A.clock α b c).Paths G K (domain ε) m},
        A.Solution w hm hp b c (observation w σ m) N V X (price φ α m C) →
        coeff X = projected G K F (coeff N) →
        ∃ x, TracePair w m V X n p
          (q l ^ d n p * (A.clock α b c).re * (A.clock α b c).Y (observation w σ m) N) x := by
  let I := tunedRange w σ
  obtain ⟨e,hs⟩ := moving_uniform_trace w σ m E
  obtain ⟨a,ha⟩ := I.bound_trace (E := E) α b c
    (I.bound_q.pow (31*⌈E⌉₊+201)) (price_nonneg φ α m C)
  refine ⟨fun n p => p+1+e n+a,?_⟩
  filter_upwards [ha,PacketBudget.tendsto_next.eventually hs,tendsto_q.eventually_ge_atTop (9/2)]
    with l hl hs' hq n p A hf U Y F H G K N V X h hx
  let P := A.clock α b c
  have hcost : (9/2)^(p+1) * q l^(e n) *
      P.tracePrice (tinyPrice (nextScale l) E) 1 (price φ α m C) ≤ q l^(p+1+e n+a) := by
    rw [pow_add (q l) (p+1+e n) a,pow_add (q l) (p+1) (e n)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hq _) (pow_nonneg (q_pos l).le _))
      (hl A hf).2 (hl A hf).1
      (mul_nonneg (pow_nonneg (q_pos l).le _) (pow_nonneg (q_pos l).le _))
  exact trace_pair_of_smooth w σ m b c h hx
    (hs' n A.time_pos A.law H.chosen.2.1 H.chosen.2.2.1 H.chosen.2.2.2)
    (pow_nonneg (q_pos _).le _) hcost

end Motion
end GsqgSingular.LateGraph
