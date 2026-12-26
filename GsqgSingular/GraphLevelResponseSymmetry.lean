/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseFirst

@[expose] public section

/-!
# Central symmetry read directly from the coefficients
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {S ε : ℝ} {m : ℕ} {μ : Measure ℝ} {W : Weights (J S)}
    {u : Strip W μ ε m}

/-- Oddness of the graph at one time, in the unreflected label convention. -/
def OddAt (u : Strip W μ ε m) (t : J S) : Prop :=
  ∀ᵐ k ∂μ, ∀ y ∈ domain ε,
    value 0 (coeff u (-k) t) (-y) = -value 0 (coeff u k t) y

theorem OddAt.column_odd [μ.IsNegInvariant] (h : 0 ≤ S) {t : J S} (ho : OddAt u t) :
    ∀ x, ∀ y ∈ bands ε, column h u 0 ((t,-x),-y) = -column h u 0 ((t,x),y) := by
  intro x y hy
  rw [bands_eq_domain] at hy
  let a := atTime u t
  have hi : Integrable a μ := (KernelData.atTime_data u t).integrable (W.ω_pos t).le
  let F := fun k => GraphKernel.phase (k*(-x)) * value 0 (a k) (-y)
  have he : value 0 (synth μ a (-x)) (-y) = -value 0 (synth μ a x) y := by
    rw [← GraphKernel.synth_value hi,← GraphKernel.synth_value hi,← integral_neg]
    refine (integral_neg_eq_self F μ).symm.trans (integral_congr_ae ?_)
    filter_upwards [ho] with k hk
    have hneg : value 0 (a (-k)) (-y) = -value 0 (a k) y := hk y hy
    simp only [F,neg_mul,hneg,mul_neg,neg_neg]
  simpa only [a,synth_atTime,Complex.neg_re,column,projIcc_of_mem h t.property]
    using congrArg Complex.re he

theorem OddAt.shifted_odd [μ.IsNegInvariant] (h : 0 ≤ S)
    {s : ℝ} (hs : s ∈ Icc (-S) 0) (ho : OddAt u ⟨s+S,shift_mem hs⟩) :
    let Z := shifted S (column h u 0)
    ∀ x, ∀ y ∈ bands ε, Z ((s,-x),-y) = -Z ((s,x),y) :=
  ho.column_odd h

theorem OddAt.scalar_even [μ.IsNegInvariant] (h : 0 < S) {t : J S}
    (ho : OddAt u t) {p : ℝ → ℝ} (A : Admissible ε (J S) p (column h.le u 0))
    (hn : Normalized ε p) {L : ℝ} (hL : 0 < L) (hw : 5/2 < L)
    (a δ : ℝ) (lam : ℝ → ℝ) :
    Function.Even (torusPath hL a δ p lam (column h.le u 0) t) :=
  A.torus_even (uniqueDiffOn_Icc h) hn t.property hL hw (ho.column_odd h.le) a δ

end GsqgSingular.GraphLevel.ErrorMode.Time
