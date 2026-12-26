/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Derivatives
public import GsqgSingular.Horizontal.Response

@[expose] public section

/-!
# Differentiated graph potential

The term ω∂ₓD in the graph equation is analytic from order m to
order m-1. Its Fourier density belongs to the same measure convention,
including when the background potential has no such density.
-/

noncomputable section
open MeasureTheory
namespace GsqgSingular.Horizontal.KernelData.Response
open VerticalJet Weights StarProduct

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m n : ℕ} {ε : ℝ} {μ : Measure ℝ} {W : Weights T} {D : KernelData ε m}
    (R : D.Response W μ)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000

/-- Multiply by iωk after applying the graph potential. -/
def transport (hn : n+1 ≤ m) (u : Strip W μ ε m) : Strip W μ ε n :=
  (W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ (R.apply u)

theorem transport_analytic (hn : n+1 ≤ m) {u : Strip W μ ε m} (hu : 8*‖u‖ < 1) :
    AnalyticAt ℂ (R.transport hn) u :=
  (((W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ).analyticAt _).comp (R.analytic hu)

theorem transport_bound (hn : n+1 ≤ m) {r : ℝ} (hr : 8*r < 1)
    {u : Strip W μ ε m} (hu : ‖u‖ ≤ r) :
    ‖R.transport hn u‖ ≤ D.cost * 2^m * 8 * ‖u‖ + Series.constant m D.cost 8 r * ‖u‖^2 := by
  let M := W.diff (domain ε) (by omega : 0+n+1 ≤ m)
  refine ((M.map μ).le_opNorm (R.apply u)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (M.map_norm μ)).trans ?_
  refine (norm_add_le (R.L u) (R.p.sum u)).trans (add_le_add ?_ ?_)
  · exact (R.L.le_opNorm u).trans (mul_le_mul_of_nonneg_right R.linear_bound (norm_nonneg _))
  · exact R.nonlinear.bounds.quadratic hr R.nonlinear.zero R.nonlinear.one hu

/-- The synthesis is the actual physical derivative, at every point on
the bands. The constant background disappears upon differentiating. -/
theorem transport_identity [SigmaFinite μ] (hn : n+1 ≤ m)
    {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    {K : ℝ → ℝ → ℝ} (hK : GraphKernel.Agrees K D.α D.c D.χ)
    {t : T} (ht : W.w t ≤ 1) {u : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32)
    {f : Field} (hf : Measurable f) (hrep : GraphKernel.Represents μ (atTime u t) f)
    (X : ℝ) (y : domain ε) :
    HasDerivAt (fun s => (GraphLevel.graphPotential K (W.ω t) q f (W.ω t*s,y) : ℂ))
      (coord (domain ε) n 0 (synth μ (coeff (R.transport hn u)) (W.ω t*X) t) y) X := by
  let D₀ := (GraphLevel.graphPotential K (W.ω t) q 0 (0,y) : ℂ)
  have h := synth_diff (by omega : 0+n+1 ≤ m) (R.apply u) t 0 X
  simp only [zero_add, component_eq _ _ (Nat.zero_le m)] at h
  have hd := ((ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt X h).add_const D₀
  have he (s : ℝ) : coord (domain ε) m 0 (synth μ (coeff (R.apply u)) (W.ω t*s) t) y =
      (GraphLevel.graphPotential K (W.ω t) q f (W.ω t*s,y) : ℂ) - D₀ := by
    have h' := R.identity hq hK ht hu hf hrep (W.ω t*s,y) y.property
    rw [Complex.ofReal_sub] at h'
    exact h'
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  exact (sub_add_cancel _ D₀).symm.trans (congrArg (· + D₀) (he s).symm)

end GsqgSingular.Horizontal.KernelData.Response
