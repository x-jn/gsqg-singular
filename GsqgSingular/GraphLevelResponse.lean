/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelErrorDifference
public import GsqgSingular.GraphLevelModeLinear
public import GsqgSingular.Horizontal.Linear

@[expose] public section

/-!
# Analytic graph potential of the actual periodic Green kernel

The lift includes degree one. Its Fréchet derivative at the origin is
the periodic block multiplier, and its value is the physical graph
potential relative to the flat strip.
-/

noncomputable section
open Set Filter MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Family
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m : ℕ} {ε : ℝ} {μ : Measure ℝ} (D : Family ε m) (W : Weights T)

set_option synthInstance.maxHeartbeats 120000

structure TorusResponse (μ : Measure ℝ) where
  plane : D.toKernelData.Response W μ
  series : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)
  correction : D.Represents W μ series

theorem response_exists [SigmaFinite μ] (hμ : SumMeasure μ) (hw : ∀ t, W.w t ≤ 1) :
    Nonempty (D.TorusResponse W μ) := by
  obtain ⟨R⟩ := D.toKernelData.response_exists W hμ hw
  obtain ⟨p,hp⟩ := D.series_exists W hμ hw
  exact ⟨R,p,hp⟩

namespace TorusResponse

variable {D W} (R : D.TorusResponse W μ)

def apply (u : Strip W μ ε m) := R.plane.apply u + R.series.sum u

def correctionLinear : Strip W μ ε m →L[ℂ] Strip W μ ε m :=
  continuousMultilinearCurryFin1 ℂ (Strip W μ ε m) (Strip W μ ε m) (R.series 1)

def linear := R.plane.L + R.correctionLinear

theorem correctionLinear_apply (u : Strip W μ ε m) :
    R.correctionLinear u = R.series 1 (fun _ => u) := by
  let I := continuousMultilinearCurryFin1 ℂ (Strip W μ ε m) (Strip W μ ε m)
  exact congrArg (fun F => F (fun _ => u)) (I.symm_apply_apply (R.series 1))

set_option maxHeartbeats 700000 in
theorem analytic {u : Strip W μ ε m} (hu : 8*‖u‖ < 1) :
    AnalyticAt ℂ R.apply u :=
  (R.plane.analytic hu).add (R.correction.bounds.analytic hu)

set_option maxHeartbeats 800000 in
theorem derivative_zero : HasFDerivAt R.apply R.linear 0 := by
  have hr := R.correction.bounds.in_radius (x := 0) (by simp)
  have hp := (R.series.hasFPowerSeriesOnBall (zero_le.trans_lt hr)).hasFPowerSeriesAt
  exact R.plane.derivative_zero.add hp.hasFDerivAt

set_option maxHeartbeats 800000 in
theorem correction_mode (u : Strip W μ ε m) :
    ∀ᵐ k ∂μ, ∀ (t : T) (y : domain ε),
      coord (domain ε) m 0 (coeff (R.correctionLinear u) k t) y =
        mode D.α D.L D.δ D.q (W.ω t) (fun _ : Fin 1 => k)
          (fun _ => value 0 (coeff u k t)) y := by
  rw [R.correctionLinear_apply]
  obtain ⟨hi,ht⟩ := R.correction.coefficient 0 (fun _ => u)
  filter_upwards [ht.singleton hi (finite_coeff _).integrable] with k hk
  intro t y
  rw [hk]
  exact ErrorMode.output_apply
    (D.tuple (W.ω_pos t).le (fun _ : Fin 1 => k) (fun _ => coeff u k t)) D.period y

set_option maxHeartbeats 900000 in
/-- The periodic frozen multiplier is an identity of coefficients for
almost every frequency, simultaneously at all times and all labels. -/
theorem frozen {φ : ℝ → ℝ} (hφ : Band.Bump ε φ) (hc : D.c = GraphKernel.greenConstant D.α)
    (hχ : D.χ = fun _ => 1) (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (u : Strip W μ ε m) :
    ∀ᵐ k ∂μ, ∀ (t : T) (y : domain ε),
      let a := value 0 (atTime u t k)
      let b := fun z => (signedDensity φ z : ℂ) * a z
      coord (domain ε) m 0 (coeff (R.linear u) k t) y =
        -periodicShear D.α D.L D.δ φ y * a y +
          periodicBlockIntegral D.α D.L D.δ (W.ω t*k) y b := by
  filter_upwards [R.plane.mode u,R.correction_mode u,coeff_add (R.plane.L u) (R.correctionLinear u)]
    with k hg he hk
  intro t y a b
  change coord (domain ε) m 0 (coeff (R.plane.L u + R.correctionLinear u) k t) y = _
  rw [hk,Pi.add_apply,add_apply,map_add,
    add_apply,hg t y,he t y,hc,hχ,hq]
  exact (periodic_linear D.period hφ D.upper y.property (W.ω t)
    (fun _ : Fin 1 => k) (fun _ => value 0 (coeff u k t))
    (GraphKernel.value_measurable _ _) (fun _ => value_le _ _ _)).2

set_option maxHeartbeats 950000 in
theorem identity [SigmaFinite μ] {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    {t : T} (ht : W.w t ≤ 1) {u : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32)
    {f : Field} (hf : Measurable f) (hrep : GraphKernel.Represents μ (atTime u t) f)
    (x : Point) (hx : x.2 ∈ domain ε) :
    let K := onPeriod D.L (periodicKernel D.α D.δ)
    coord (domain ε) m 0 (synth μ (coeff (R.apply u)) x.1 t) ⟨x.2,hx⟩ =
      ((graphPotential K (W.ω t) q f x - graphPotential K (W.ω t) q 0 x : ℝ) : ℂ) := by
  intro K
  let M := (coordCLM (domain ε) m 0 ⟨x.2,hx⟩).comp (W.synthCLM μ (domain ε) m t x.1)
  have hK : GraphKernel.Agrees (Riesz.G D.α) D.α D.c D.χ := by
    rw [hc,hχ]
    exact GraphKernel.agrees_full _ _
  refine (map_add M (R.plane.apply u) (R.series.sum u)).trans ?_
  refine (congrArg₂ (· + ·) (R.plane.identity hq hK ht hu hf hrep x hx)
    (R.correction.physical hq ht hu hf hrep x hx)).trans ?_
  unfold K
  push_cast
  ring

end TorusResponse
end GsqgSingular.GraphLevel.ErrorMode.Family
