/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphTraceLift
public import GsqgSingular.LateGraphFinite

@[expose] public section

/-!
# Higher-order initial estimates for a fixed signed solution family

The threshold for a quantitative bound may depend on the derivative
order. The solution family is unchanged when the order increases.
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

theorem Range.bound_moments (I : Range) (E α : ℝ) (b c n p : ℕ) (hC : 0 ≤ C) :
    I.Bounded (E := E) (fun l A =>
      (9/2)^(p+1) * initialPrice α n (nextScale l) E *
        (A.clock α b c).tracePrice (tinyPrice (nextScale l) E) 1 C) :=
  ((I.bound_const (by positivity : 0 ≤ (9/2:ℝ)^(p+1))).mul
    (I.bound_q.pow (StripProfile.traceDegree α n ⌈E⌉₊))).mul
    (I.bound_trace α b c (I.bound_q.pow (31*⌈E⌉₊+201)) hC)

namespace Motion

structure TracePair {P : Moving} {G : Grid} (V X : P.Paths G K (domain ε) m)
    (n p : ℕ) (B : ℝ) (x : ℤ → Jet (domain ε) n) : Prop where
  original : ∀ j, w.embed n (x j) = w.embed m (startAt X j)
  primitive : ∀ j, w.embed n (divide G x j) = w.embed m (startAt V j)
  high : ∀ j, 7/2 < |G.freq j| → x j = 0 ∧ divide G x j = 0
  support : ∀ j, 7/2 < |G.freq j| → startAt V j = 0 ∧ startAt X j = 0
  symbol_eq : ∀ j, symbol (G.freq j) • divide G x j = x j
  value : Summable (moments G p (divide G x))
  graph : Summable (moments G p x)
  bound : (∑' j, moments G p (divide G x) j) + (∑' j, moments G p x j) ≤ B

omit [IsProbabilityMeasure (density φ)] in
theorem trace_pair_of_smooth {A : Motion L E} {hm : 0 < m}
    {hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q}
    {G : Grid} {N V X : (A.clock α b c).Paths G K (domain ε) m}
    {F : Family ε m A.s} {B J : ℝ} {n p : ℕ}
    (h : A.Solution w hm hp b c (observation w σ m) N V X C)
    (hx : coeff X = projected G K F (coeff N))
    (hs : ∀ k f, SmoothTrace w B n (extend (F k f) A.s)) (hB : 0 ≤ B)
    (hcost : (9/2)^(p+1) * B * (A.clock α b c).tracePrice (tinyPrice L E) 1 C ≤ J) :
    ∃ x, TracePair w m V X n p
      (J * (A.clock α b c).re * (A.clock α b c).Y (observation w σ m) N) x := by
  let P := A.clock α b c
  have hb (j : ℤ) : SmoothTrace w B n (startAt X j) := by
    rw [startAt,hx]
    by_cases hj : j ∈ active G K
    · rw [projected_in G K _ _ hj]
      have he := hs (G.freq j) (coeff N j)
      rw [extend_on _ (left_mem_Icc.mpr A.negative.le)] at he
      exact he
    rw [projected_out G K _ _ hj]
    exact SmoothTrace.zero (M := m) w B n
  unfold SmoothTrace at hb
  choose x he hbound using hb
  obtain ⟨h₁,h₂,h₃⟩ := Moving.Inverse.moments_bound h he hB hbound p
  refine ⟨x,he,Moving.Inverse.initial_lift h he,Moving.Inverse.initial_support h he,
    fun j hj => ⟨Moving.Inverse.high h hj,h.initial.high j hj⟩,
    Moving.Inverse.initial_symbol h he,h₁,h₂,h₃.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost P.re_pos.le)
    (P.Y_nonneg (observation w σ m) N)

theorem traces_eventually (E C : ℝ) (n p : ℕ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) :
    ∃ a : ℕ, ∀ᶠ l : ℝ in atTop, ∀ (A : Motion (nextScale l) E),
      A.f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi →
      ∀ {U Y F}, A.Solver w σ m b c C U Y F →
      ∀ {G : Grid} {K : ℝ} {N V X : (A.clock α b c).Paths G K (domain ε) m},
        A.Solution w hm hp b c (observation w σ m) N V X (price φ α m C) →
        coeff X = projected G K F (coeff N) →
        ∃ x, TracePair w m V X n p
          (q l ^ a * (A.clock α b c).re * (A.clock α b c).Y (observation w σ m) N) x := by
  obtain ⟨a,ha⟩ := (tunedRange w σ).bound_moments E α b c n p (price_nonneg φ α m C)
  refine ⟨a,?_⟩
  filter_upwards [ha,PacketBudget.tendsto_next.eventually (moving_smooth_trace w σ n m E)] with l hl hs
  intro A hf U Y F H G K N V X h hx
  exact trace_pair_of_smooth w σ m b c h hx
    (hs A.time_pos A.law H.chosen.2.1 H.chosen.2.2.1 H.chosen.2.2.2)
    (pow_nonneg (scaleQ_pos _).le _) (hl A hf).2

end Motion
end GsqgSingular.LateGraph
