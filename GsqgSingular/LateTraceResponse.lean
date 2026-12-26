/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceSteps
public import GsqgSingular.LateGraphTraceUniform
public import GsqgSingular.LateProfileSheet

@[expose] public section

/-!
# Physical initial responses to arbitrary sources

The estimates hold for the same selected inverse at every order.
They apply before imposing a smallness or geometric decay condition
on the source.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.LateProfile.Initial
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open GraphLevel GraphLevel.ErrorMode


open Filter LateGraph StripTimes Hyperplane WeightedStep
open GsqgSingular.LateProfile.Lattice (realizes_field)
open Band (Scales density)

variable {α ε R E Q C l : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {m b c : ℕ} {D : Motion (nextScale l) E}
    {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F : WeightedStep.Family ε m D.s}

def Ordered (p : D.Solver w σ m b c C U Y F) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (a : ℕ → ℝ) : Prop :=
  let P := D.clock α b c
  ∀ {G : Grid} {K : ℝ} (hK : 0 ≤ K) (N : P.Paths G K (domain ε) m) (n : ℕ),
    let B := q l^(a n) * P.re * P.Y (observation w σ m) N
    Estimates.Bounded (Estimates.domain ε) n B (field (p.pick hm hp hK N) P.left) ∧
    Estimates.Bounded (Estimates.domain ε) n B (field (p.pickGraph hm hp hK N) P.left)

theorem orders (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (m b c : ℕ) (E C : ℝ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) :
    ∃ a : ℕ → ℝ, ∀ᶠ l : ℝ in atTop, ∀ D : Motion (nextScale l) E,
      D.f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi →
      ∀ {U Y F} (p : D.Solver w σ m b c C U Y F), Ordered p hm hp a := by
  obtain ⟨d,hd⟩ := Motion.traces_uniform w σ m b c E C hm hp
  refine ⟨fun n => ((d n n + n : ℕ):ℝ),?_⟩
  filter_upwards [hd,tendsto_q.eventually_ge_atTop 4] with l ht hq
  intro D hD U Y F p
  unfold Ordered
  intro P G K hK N n B
  obtain ⟨x,hx⟩ := ht n n D hD p (p.picked hm hp hK N) (p.pick_coeff hm hp hK N)
  have h : 4^n * (q l^(d n n) * P.re * P.Y (observation w σ m) N) ≤ B := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (absorb_unit hq (by norm_num) le_rfl P.re_pos.le)
      (P.Y_nonneg _ _)
  exact ⟨(primitive_bound hx (realizes_field (p.pick hm hp hK N) P.left)).enlarge h,
    (graph_corrector_bound hx (realizes_field (p.pickGraph hm hp hK N) P.left)).enlarge h⟩

end GsqgSingular.LateProfile.Initial
