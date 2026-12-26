/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Physical

@[expose] public section

/-!
# The analytic response of the graph potential

This map takes values in the same complete path space as the input.
Its constant part is kept outside the density space. Its derivative
at zero is exactly the degree-one frequency pushforward.
-/

noncomputable section
open MeasureTheory
namespace GsqgSingular.Horizontal.KernelData
open VerticalJet StarProduct Weights

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m : ℕ} {ε : ℝ} {μ : Measure ℝ} (D : KernelData ε m) (W : Weights T)

set_option synthInstance.maxHeartbeats 120000

structure Response (μ : Measure ℝ) where
  L : Strip W μ ε m →L[ℂ] Strip W μ ε m
  p : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)
  nonlinear : D.Represents W μ p
  linear_bound : ‖L‖ ≤ D.cost * 2^m * 8
  linear : ∀ u : Strip W μ ε m,
    Integrable (fun k : Fin 1 → ℝ => D.kernel W k (fun i => coeff u (k i)))
      (Measure.pi (fun _ : Fin 1 => μ)) ∧
    Tests (Measure.pi (fun _ : Fin 1 => μ)) (fun k => ∑ i, k i)
      (fun k => D.kernel W k (fun i => coeff u (k i))) μ (coeff (L u))

set_option maxHeartbeats 800000 in
theorem response_exists [SigmaFinite μ] (hμ : SumMeasure μ) (hw : ∀ t, W.w t ≤ 1) :
    Nonempty (D.Response W μ) := by
  obtain ⟨p,hp⟩ := D.series_exists W hμ hw
  obtain ⟨L,hl,ht⟩ := D.operator W (μ := fun _ : Fin 1 => μ)
    (U := fun _ => W) (hμ 1 Nat.zero_lt_one) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ => by simp)
  let I := continuousMultilinearCurryFin1 ℂ (Strip W μ ε m) (Strip W μ ε m)
  refine ⟨I L,p,hp,?_,?_⟩
  · rw [I.norm_map]
    simpa only [Fintype.card_fin, Nat.cast_one, one_add_one_eq_two, pow_one] using hl
  · intro u
    have he : I L u = L (fun _ => u) :=
      congrArg (fun F => F (fun _ => u)) (I.symm_apply_apply L)
    rw [he]
    exact ht (fun _ => u)

namespace Response
variable {D W} (R : D.Response W μ)

/-- The potential relative to its value at the unperturbed graph. -/
def apply (u : Strip W μ ε m) : Strip W μ ε m := R.L u + R.p.sum u

set_option maxHeartbeats 500000 in
theorem analytic {u : Strip W μ ε m} (hu : 8*‖u‖ < 1) :
    AnalyticAt ℂ R.apply u :=
  (R.L.analyticAt _).add (R.nonlinear.bounds.analytic hu)

private theorem derivative_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (L : X →L[ℂ] X) {p : FormalMultilinearSeries ℂ X X}
    {B : ℝ} (hp : Series.Bound p m B 8) (h₁ : p 1 = 0) :
    HasFDerivAt (fun u => L u + p.sum u) L 0 := by
  have h := FormalMultilinearSeries.hasFDerivAt_sum (hp.in_radius (x := 0) (by simp))
  rw [Series.sum_zero (p.derivSeries_eq_zero (n := 0) h₁)] at h
  have h' := (L.hasFDerivAt (x := 0)).add h
  rw [add_zero] at h'
  exact h'

theorem derivative_zero : HasFDerivAt R.apply R.L 0 :=
  derivative_aux R.L R.nonlinear.bounds R.nonlinear.one

set_option maxHeartbeats 700000 in
theorem linear_synthesis {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    (u : Strip W μ ε m) (t : T) (x : Point) (hx : x.2 ∈ domain ε) :
    coord (domain ε) m 0 (synth μ (coeff (R.L u)) x.1 t) ⟨x.2,hx⟩ =
      ∫ k, GraphKernel.diagonal D.α D.c D.χ q (W.ω t) (atTime u t) x 0 k
        ∂GraphKernel.frequencies (Fin 1) μ := by
  let y : domain ε := ⟨x.2,hx⟩
  let M := (coordCLM (domain ε) m 0 y).comp (ContinuousMap.evalCLM ℂ t)
  obtain ⟨hi,ht⟩ := R.linear u
  refine (ht.phase_map (by fun_prop) hi M x.1).trans ?_
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have he := (D.tuple (W.ω_pos t).le k (fun i => coeff u (k i) t)).output_apply y
  refine (congrArg (Complex.exp (↑((∑ i, k i)*x.1) * Complex.I) • ·) he).trans ?_
  change Complex.exp _ • GraphKernel.mode D.α D.c D.χ D.q _ _ _ _ = _
  rw [hq]
  rfl

set_option maxHeartbeats 850000 in
/-- The complete analytic map recovers the physical potential increment
on both bands with no residual term. -/
theorem identity [SigmaFinite μ] {q : ℝ → ℝ} (hq : D.q = fun y => (q y : ℂ))
    {K : ℝ → ℝ → ℝ} (hK : GraphKernel.Agrees K D.α D.c D.χ)
    {t : T} (ht : W.w t ≤ 1) {u : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32)
    {f : Field} (hf : Measurable f)
    (hrep : GraphKernel.Represents μ (atTime u t) f)
    (x : Point) (hx : x.2 ∈ domain ε) :
    coord (domain ε) m 0 (synth μ (coeff (R.apply u)) x.1 t) ⟨x.2,hx⟩ =
      ((GraphLevel.graphPotential K (W.ω t) q f x -
        GraphLevel.graphPotential K (W.ω t) q 0 x : ℝ) : ℂ) := by
  let M := (coordCLM (domain ε) m 0 ⟨x.2,hx⟩).comp (W.synthCLM μ (domain ε) m t x.1)
  refine (map_add M (R.L u) (R.p.sum u)).trans ?_
  exact (congrArg₂ (· + ·) (R.linear_synthesis hq u t x hx)
    (R.nonlinear.physical hq hK ht hu hf hrep x hx)).trans (by abel)

end Response
end GsqgSingular.Horizontal.KernelData
