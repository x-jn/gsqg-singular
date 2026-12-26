/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelPeriodPotential

@[expose] public section

/-!
# Splitting the periodic graph potential into its cutoff and error terms

The error primitive uses the difference of the two Green kernels over
one horizontal period. Absolute integrability comes from the plane
restriction theorem, with no assumption on the size of the error.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff
open GraphKernel (primitive cutoff)

variable {α L e t : ℝ} {p lam ρ : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}
  {K H : ℝ → ℝ → ℝ}

theorem StripKernel.sub (hK : StripKernel K) (hH : StripKernel H) :
    StripKernel (K-H) :=
  ⟨hK.measurable.sub hH.measurable, fun A => (hK.integral A).sub (hH.integral A)⟩

theorem onPeriod_sub (L : ℝ) (K H : ℝ → ℝ → ℝ) :
    onPeriod L (K-H) = onPeriod L K - onPeriod L H := by
  ext r v
  by_cases hr : r ∈ periodInterval L <;> simp [onPeriod,hr]

theorem onPeriod_cutoff (hL : 0 < L) (hρ : ∀ v, 1 ≤ |v| → ρ v = 0) (α c : ℝ) :
    onPeriod L (cutoff ρ (L/8) α c) = cutoff ρ (L/8) α c := by
  ext r v
  by_cases hr : r ∈ periodInterval L
  · exact indicator_of_mem hr _
  · have hr' : L/2 < |r| := lt_of_not_ge (mt abs_le.mp hr)
    have h : 1 ≤ |r / (L/8)| := by
      rw [abs_div,abs_of_pos (show 0 < L/8 by positivity),le_div_iff₀ (by positivity)]
      linarith
    simp [onPeriod,hr,cutoff,hρ _ h]

namespace Admissible

variable (A : Admissible e I p Z)
include A

/-- The cropped kernel integrates exactly over the horizontal cell. -/
theorem graph_onPeriod (K : ℝ → ℝ → ℝ) (L l t : ℝ) (z : Point) :
    graphPotential (onPeriod L K) l p (slice Z t) z =
      -(∫ r in periodInterval L, ∫ y in bands e, p y * primitive K r
        (separation l (slice Z t) z (r,y))) := by
  rw [A.graphPotential_eq,← integral_indicator (show MeasurableSet (periodInterval L) from
    measurableSet_Icc)]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun r => ?_))
  by_cases hr : r ∈ periodInterval L
  · rw [indicator_of_mem hr]
    have h : onPeriod L K r = K r := funext fun _ => indicator_of_mem hr _
    simp only [primitive,h]
  · rw [indicator_of_notMem hr]
    have h : onPeriod L K r = fun _ => 0 := funext fun _ => indicator_of_notMem hr _
    simp [primitive,h]

/-- Kernel linearity at the graph. Move to the physical convolution,
where Fubini and integrability have already been proved. -/
theorem graph_sub (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (hH : StripKernel H)
    (ht : t ∈ I) (X : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    graphPotential (K-H) (lam t) p (slice Z t) (lam t * X,y) =
      graphPotential K (lam t) p (slice Z t) (lam t * X,y) -
      graphPotential H (lam t) p (slice Z t) (lam t * X,y) := by
  rw [← A.potential_on_graph hi hl hn (hK.sub hH) ht hy X,
    ← A.potential_on_graph hi hl hn hK ht hy X,← A.potential_on_graph hi hl hn hH ht hy X]
  unfold potential
  rw [← integral_sub (A.potential_integrable hi hl hn hK ht _)
    (A.potential_integrable hi hl hn hH ht _)]
  simp only [Pi.sub_apply,sub_mul]

/-- The periodic stream restricted to a level equals the infinite-strip
cutoff graph potential plus the integral of the error primitive over one
period, with the minus sign of (nl:D). -/
theorem cell_decomposition (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel (onPeriod L K)) (hL : 0 < L) (hw : 5/2 < L)
    (ha : 1 < α) (hb : α < 2) (hρ : Measurable ρ) (hbnd : ∀ v, |ρ v| ≤ 1)
    (hs : ∀ v, 1 ≤ |v| → ρ v = 0) (c : ℝ) (ht : t ∈ I)
    (X : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    let H := cutoff ρ (L/8) α c
    let w := periodize hL (scalarPath p lam Z t)
    let z := (X,y + Z ((t,lam t * X),y))
    cellPotential L K w z =
      graphPotential H (lam t) p (slice Z t) (lam t * X,y) -
      ∫ r in periodInterval L, ∫ y' in bands e, p y' * primitive (K-H) r
        (separation (lam t) (slice Z t) (lam t * X,y) (r,y')) := by
  intro H w z
  have hH : StripKernel H := cutoff_kernel ha hb hρ hbnd _ _
  have he : onPeriod L H = H := onPeriod_cutoff hL hs α c
  rw [(A.cell_restriction hi hl hn hK hL hw ht X hy).2, sub_eq_add_neg,
    ← A.graph_onPeriod, onPeriod_sub, he, A.graph_sub hi hl hn hK hH ht X hy]
  ring

end Admissible
end GsqgSingular.GraphLevel
