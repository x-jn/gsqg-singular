/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Derivatives
public import GsqgSingular.GraphLevelResponse

@[expose] public section

/-!
# Physical graph transport from the lifted periodic operator

The term ω∂ₓD in the graph equation is analytic from order m to
order m-1. Its Fourier density belongs to the same measure convention,
including when the background potential has no such density.
-/

noncomputable section
open MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m n : ℕ} {ε : ℝ} {μ : Measure ℝ} {W : Weights T} {D : Family ε m}
    (R : D.TorusResponse W μ)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

/-- Multiply by iωk after applying the graph potential. -/
def transport (hn : n+1 ≤ m) (u : Strip W μ ε m) : Strip W μ ε n :=
  (W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ (R.apply u)

theorem transport_analytic (hn : n+1 ≤ m) {u : Strip W μ ε m} (hu : 8*‖u‖ < 1) :
    AnalyticAt ℂ (R.transport hn) u :=
  (((W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ).analyticAt _).comp (R.analytic hu)

/-- The gain from the periodic error survives the derivative in the
order-lowered norm, and it applies to differences of the solutions. -/
theorem transport_difference (hn : n+1 ≤ m) {r : ℝ} (hr : 8*r < 1)
    {u v : Strip W μ ε m} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    let M := (W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ
    ‖R.transport hn u - M (R.plane.apply u) - (R.transport hn v - M (R.plane.apply v))‖ ≤
      lipschitzCost m D.α D.Q r * D.L^(1-D.α) * ‖u-v‖ := by
  intro M
  change ‖M (R.apply u) - _ - (M (R.apply v) - _)‖ ≤ _
  unfold apply
  rw [map_add,map_add,add_sub_cancel_left,add_sub_cancel_left,← map_sub]
  refine (M.le_opNorm _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map_norm μ)).trans
    (R.correction.periodic_difference hr hu hv)

/-- The synthesis is the actual physical derivative, at every point on
the bands. The constant background disappears upon differentiating. -/
theorem transport_identity [SigmaFinite μ] (hn : n+1 ≤ m)
    {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    {t : T} (ht : W.w t ≤ 1) {u : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32)
    {f : Field} (hf : Measurable f) (hrep : GraphKernel.Represents μ (atTime u t) f)
    (X : ℝ) (y : domain ε) :
    let K := onPeriod D.L (periodicKernel D.α D.δ)
    HasDerivAt (fun s => (GraphLevel.graphPotential K (W.ω t) q f (W.ω t*s,y) : ℂ))
      (coord (domain ε) n 0 (synth μ (coeff (R.transport hn u)) (W.ω t*X) t) y) X := by
  intro K
  let D₀ := (GraphLevel.graphPotential K (W.ω t) q 0 (0,y) : ℂ)
  have h := synth_diff (by omega : 0+n+1 ≤ m) (R.apply u) t 0 X
  simp only [zero_add, component_eq _ _ (Nat.zero_le m)] at h
  have hd := ((ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt X h).add_const D₀
  have he (s : ℝ) : coord (domain ε) m 0 (synth μ (coeff (R.apply u)) (W.ω t*s) t) y =
      (GraphLevel.graphPotential K (W.ω t) q f (W.ω t*s,y) : ℂ) - D₀ := by
    have h' := R.identity hq hc hχ ht hu hf hrep (W.ω t*s,y) y.property
    dsimp only at h'
    rw [Complex.ofReal_sub] at h'
    exact h'
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  exact (sub_add_cancel _ D₀).symm.trans (congrArg (· + D₀) (he s).symm)


/-- Convert differentiation with respect to X to the scaled graph
operator ω∂ₓ at an arbitrary x. -/
theorem scale_derivative {ω : ℝ} (hω : 0 < ω) {g : ℝ → ℝ} {d : ℂ} (x : ℝ)
    (hd : HasDerivAt (fun X => (g (ω*X) : ℂ)) d (x/ω)) : ω * deriv g x = d.re := by
  have h₁ : HasDerivAt (fun X => g (ω*X)) d.re (x/ω) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x/ω) hd
  have h₂ := h₁.comp x ((hasDerivAt_id' x).div_const ω)
  simp only [Function.comp_def,mul_div_cancel₀ _ hω.ne'] at h₂
  rw [h₂.deriv]
  field_simp

/-- The exact scaled derivative at a label, with no assumption on the
horizontal derivative of the graph. -/
theorem graph_derivative [SigmaFinite μ] (hn : n+1 ≤ m)
    {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    {t : T} (ht : W.w t ≤ 1) {u : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32)
    {f : Field} (hf : Measurable f) (hrep : GraphKernel.Represents μ (atTime u t) f)
    (x : ℝ) (y : domain ε) :
    let K := onPeriod D.L (periodicKernel D.α D.δ)
    W.ω t * deriv (fun a => graphPotential K (W.ω t) q f (a,y)) x =
      (coord (domain ε) n 0 (synth μ (coeff (R.transport hn u)) x t) y).re := by
  intro K
  have hd := R.transport_identity hn hq hc hχ ht hu hf hrep (x/W.ω t) y
  dsimp only at hd
  rw [mul_div_cancel₀ _ (W.ω_pos t).ne'] at hd
  exact scale_derivative (g := fun a => graphPotential K (W.ω t) q f (a,y)) (W.ω_pos t) x hd

end GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
