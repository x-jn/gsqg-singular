/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepPair
public import GsqgSingular.PropagatorFrozenLinear

@[expose] public section

/-!
# The two endpoint conditions on the first lattice

The initial operator is defined by the projected backward Duhamel
integral. The terminal condition and the growing-line constraint
are proved separately. The zero projection is allowed.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε a k f h : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)
    {N X : ℝ → FullGraph ν} {U : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}

def frozenPart (f k : ℝ) (U : Graph ν →L[ℝ] Graph ν) (d : Side)
    (hN : IntervalIntegrable N volume a 0) : ℝ → Graph ν :=
  frozen (A := fun _ => atFrequency σ p (f*k) 0) continuousOn_const U
    ((part_integrable σ p d hN).smul (f*k))

def firstInitial (f k : ℝ) (U : Graph ν →L[ℝ] Graph ν)
    (hN : IntervalIntegrable N volume a 0) : FullGraph ν :=
  graphEquiv σ p (WithLp.toLp 2 (frozenPart σ p f k U .first hN a,
    frozenPart σ p f k U .second hN a))

theorem initial_part (d : Side) (hN : IntervalIntegrable N volume a 0) :
    d.proj ((graphEquiv σ p).symm (firstInitial σ p f k U hN)) =
      frozenPart σ p f k U d hN a := by
  rw [firstInitial,ContinuousLinearEquiv.symm_apply_apply]
  cases d <;> rfl

/-- The constrained output of the spectral projection is a real
eigenvector or zero. No lower bound for its norm is needed. -/
theorem projection_eigen (hk : 0 < k) (hU : Choice ν q k h U Y) :
    ∃ ζ : ℝ, ∀ x, atFrequency σ p k 0 (U x) = ζ • U x := by
  cases hU with
  | @band c x y hc hx hm =>
    have hnx : x ≠ 0 := by intro hz; simp [hz] at hx
    have he : atFrequency σ p k 0 (growing x y) = (k*c) • growing x y :=
      (mode_eigenpair σ p hk le_rfl hc hnx hm).grow
    refine ⟨k*c,?_⟩
    intro z
    unfold bandProjection
    split
    · rw [project_apply,map_smul,he,smul_comm]
    · simp
  | stable => exact ⟨0,by simp⟩

theorem frozen_eigen (ha : a ≤ 0) (hk : 0 < f*k) (hU : Choice ν q (f*k) h U Y)
    (hN : IntervalIntegrable N volume a 0) :
    ∃ ζ : ℝ, ∀ d, atFrequency σ p (f*k) 0 (frozenPart σ p f k U d hN a) =
          ζ • frozenPart σ p f k U d hN a := by
  obtain ⟨ζ,he⟩ := projection_eigen σ p hk hU
  obtain ⟨hid,hcomm⟩ := hU.projection σ p hk
  refine ⟨ζ,?_⟩
  intro d
  let z := frozenPart σ p f k U d hN a
  have hi : U z = z := frozen_initial continuousOn_const U _ ha hid (fun _ _ => hcomm)
  exact (congrArg (atFrequency σ p (f*k) 0) hi.symm).trans
    ((he z).trans (congrArg (ζ • ·) hi))

/-- The prescribed initial value forces both quadratures to coincide
with the frozen Duhamel solution on the full interval. -/
theorem frozen_parts (d : Side) (ha : a ≤ 0) (hf : 0 ≤ f) (hk : 0 ≤ k)
    (hN : IntervalIntegrable N volume a 0)
    (hx : (Schedule.frozen a 0 f 0 hf le_rfl).GraphSolution q k N a
      (firstInitial σ p f k U hN) X) :
    EqOn (fun r => d.proj (pairPath σ p X r)) (frozenPart σ p f k U d hN) (Icc a 0) := by
  have hs := part_solves σ p d hk hx
  rw [initial_part] at hs
  have hA : ContinuousOn (fun _ => atFrequency σ p (f*k) 0) (Icc a 0) := continuousOn_const
  let hF := (part_integrable σ p d hN).smul (f*k)
  exact solves_unique hA hF (left_mem_Icc.mpr ha) hs (frozen_solves hA U hF ha)

theorem frozen_terminal_parts (ha : a ≤ 0) (hf : 0 < f) (hk : 0 < k)
    (hU : Choice ν q (f*k) h U Y) (hN : IntervalIntegrable N volume a 0)
    (hx : (Schedule.frozen a 0 f 0 hf.le le_rfl).GraphSolution q k N a
      (firstInitial σ p f k U hN) X) (d : Side) :
    U (d.proj (pairPath σ p X 0)) = 0 := by
  obtain ⟨hid,hcomm⟩ := hU.projection σ p (mul_pos hf hk)
  refine (congrArg U (frozen_parts σ p d ha hf.le hk.le hN hx (right_mem_Icc.mpr ha))).trans ?_
  exact frozen_terminal continuousOn_const U _ ha hid (fun _ _ => hcomm)

theorem frozenPart_sub (ha : a ≤ 0) (f k : ℝ) (U : Graph ν →L[ℝ] Graph ν)
    (d : Side) {N' : ℝ → FullGraph ν}
    (hN : IntervalIntegrable N volume a 0) (hN' : IntervalIntegrable N' volume a 0) :
    frozenPart σ p f k U d hN a - frozenPart σ p f k U d hN' a =
      frozenPart σ p f k U d (hN.sub hN') a := by
  have hA : ContinuousOn (fun _ => atFrequency σ p (f*k) 0) (Icc a 0) := continuousOn_const
  have he {F G : ℝ → Graph ν} (hF : IntervalIntegrable F volume a 0)
      (hG : IntervalIntegrable G volume a 0) (e : F = G) :
      frozen hA U hF a = frozen hA U hG a := by subst G; rfl
  unfold frozenPart
  rw [frozen_sub _ _ _ _ (left_mem_Icc.mpr ha)]
  apply he
  funext r
  simp only [part,Pi.smul_apply,smul_sub,map_sub]

theorem firstInitial_sub (ha : a ≤ 0) (f k : ℝ) (U : Graph ν →L[ℝ] Graph ν)
    {N' : ℝ → FullGraph ν} (hN : IntervalIntegrable N volume a 0)
    (hN' : IntervalIntegrable N' volume a 0) :
    firstInitial σ p f k U hN - firstInitial σ p f k U hN' =
      firstInitial σ p f k U (hN.sub hN') := by
  unfold firstInitial
  rw [← map_sub]
  exact congrArg (graphEquiv σ p) (congrArg (WithLp.toLp 2)
    (Prod.ext (frozenPart_sub σ p ha f k U .first hN hN')
      (frozenPart_sub σ p ha f k U .second hN hN')))

end GsqgSingular.WeightedStep
