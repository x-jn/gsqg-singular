/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepFirst
public import GsqgSingular.WeightedStepMovingSeed
public import GsqgSingular.HyperplaneGraphProjection

@[expose] public section

/-!
# The frozen endpoint conditions in the full graph space

Solving the two real frozen problems produces exactly the initial
projection and the vanishing terminal projection in the complex
graph. The equivalence is for solutions of the actual equation.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales Profile density)

variable {ε R a f k d : ℝ}

section Ends
variable {ν : Measure ℝ} {q : ℝ} (σ : Scales q R ε) (p : Profile ε ν)

theorem side_ext {X Y : Pair (Graph ν)} (h : ∀ j : Side, j.proj X = j.proj Y) : X = Y :=
  congrArg (WithLp.toLp 2) (show X.ofLp = Y.ofLp from Prod.ext (h .first) (h .second))

theorem projection_parts (U : Graph ν →L[ℝ] Graph ν) (x y : FullGraph ν) :
    graphProjection σ p U x = y ↔ ∀ j : Side,
      U (j.proj ((graphEquiv σ p).symm x)) = j.proj ((graphEquiv σ p).symm y) := by
  obtain ⟨X,rfl⟩ := (graphEquiv σ p).surjective x
  obtain ⟨Y,rfl⟩ := (graphEquiv σ p).surjective y
  rw [graphProjection_apply,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  constructor
  · intro h j
    have he := congrArg j.proj ((graphEquiv σ p).injective h)
    cases j <;> exact he
  · intro h
    apply congrArg (graphEquiv σ p)
    apply side_ext
    intro j
    cases j
    · exact h .first
    · exact h .second

variable [IsProbabilityMeasure ν]

theorem frozen_ends_iff {U : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
    {N X : ℝ → FullGraph ν} (ha : a ≤ 0) (hf : 0 < f) (hk : 0 < k)
    (hU : Choice ν q (f*k) d U Y) (hN : IntervalIntegrable N volume a 0)
    (hX : (Schedule.frozen a 0 f 0 hf.le le_rfl).GraphSolution q k N a (X a) X) :
    X a = firstInitial σ p f k U hN ↔
      graphProjection σ p U (X a) = X a ∧ graphProjection σ p U (X 0) = 0 := by
  obtain ⟨hid,hcomm⟩ := hU.projection σ p (mul_pos hf hk)
  have hA : ContinuousOn (fun _ => atFrequency σ p (f*k) 0) (Icc a 0) := continuousOn_const
  have hF (j : Side) := (part_integrable σ p j hN).smul (f*k)
  simp only [projection_parts,map_zero]
  constructor
  · intro he
    rw [he] at hX
    constructor
    · intro j
      rw [he,initial_part]
      exact frozen_initial hA U (hF j) ha hid (fun _ _ => hcomm)
    exact frozen_terminal_parts σ p ha hf hk hU hN hX
  · rintro ⟨hs,ht⟩
    apply (graphEquiv σ p).symm.injective
    apply side_ext
    intro j
    rw [initial_part]
    have hj := part_solves σ p j hk.le hX
    exact frozen_unique (X := fun r => j.proj (pairPath σ p X r)) hA U (hF j) ha hid
      (fun _ _ => hcomm) hj (hs j) (ht j) (left_mem_Icc.mpr ha)

end Ends

variable {α : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}

def FirstEnds (U : Graph (density φ) →L[ℝ] Graph (density φ)) (k : ℝ)
    (X : Course ε M a) : Prop :=
  (k ≤ 7/2 →
    graphProjection σ w.bump.profile U (w.embed M (extend X a)) = w.embed M (extend X a) ∧
    graphProjection σ w.bump.profile U (w.embed M (extend X 0)) = 0) ∧
  (7/2 < k → extend X a = 0)

theorem ends_iff_seed [IsProbabilityMeasure (density φ)]
    {N X : Course ε M a} (ha : a ≤ 0) (hf : 0 < f) (hk : 0 < k)
    (hU : Choice (density φ) (α-1) (f*k) d U Y)
    (hX : IsResponse w (Schedule.frozen a 0 f 0 hf.le le_rfl) k N X) :
    FirstEnds w σ U k X ↔ w.embed M (extend X a) =
      firstSeed σ w.bump.profile f k U (embed_integrable w ha N) := by
  rcases le_or_gt k (7/2) with hl | hl
  · have hg := w.jet_solution σ (Schedule.frozen a 0 f 0 hf.le le_rfl) (response_solves_for w ha hX
      (G := extend N) (fun _ _ => rfl))
    have he := frozen_ends_iff σ w.bump.profile ha hf hk hU (embed_integrable w ha N) hg
    rw [firstSeed,ite_eq_left hl,he]
    exact ⟨fun h => h.1 hl,fun h => ⟨fun _ => h,fun ht => False.elim (hl.not_gt ht)⟩⟩
  rw [firstSeed_high σ w.bump.profile hl]
  constructor
  · intro h
    rw [h.2 hl,map_zero]
  · intro h
    exact ⟨fun ht => False.elim (hl.not_ge ht),
      fun _ => w.embed_injective M (h.trans (map_zero _).symm)⟩

end GsqgSingular.WeightedStep
