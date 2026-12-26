/- Jianuo Xu, 2026. CC BY 4.0. The cell argument extends the one in
   GsqgSingular/GraphLevelPeriodTransport.lean to the exterior potential. -/
module

public import GsqgSingular.WaveClockPeriods
public import GsqgSingular.GraphLevelPeriodTransport

@[expose] public section

/-!
# First strip with an exterior potential

The periodic kernel is integrated on a complete period cell. The derivative
of the exterior potential is needed only on the active part of the central
chart. In particular the conclusion is valid through the vertical seam.
-/

noncomputable section
namespace GsqgSingular.FirstScale

open Set MeasureTheory GsqgSingular.GraphLevel GsqgSingular.TimeChange
open scoped ContDiff

variable {P T t e f M : ℝ} {K : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
  {Z : Event → ℝ} {Ψ : Field}

theorem first_graph_equation (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (he : GraphEquation (Icc (-T) 0) e K p (fun _ => f) Z (t-T) 1 0 Ψ) :
    GraphEquation (Icc 0 T) e K p (fun _ => f) (firstGraph T Z) t 1 0 Ψ := by
  rw [← physicalGraph_one]
  apply (unit_change hT).graph_equation ht
  simp only [unit_span,unit_clock,div_one]
  exact he

theorem first_path_C1 (hP : 0 < P) (hw : 5/2 < P) (hT : 0 < T)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p) (f : ℝ) :
    ContDiffOn ℝ 1 (Function.uncurry (firstPath hP T f p Z))
      (Icc 0 T ×ˢ (univ : Set Point)) := by
  have B := first_admissible hT A
  exact periodize_joint hP hw
    (fun _ ht z => (B.W_bounds ht z.1 z.2 hn.upper hn.mass).2.2)
    (B.path_C1 (uniqueDiffOn_Icc hT) (contDiffOn_const (c := f)))

/-- At every observation point the cell integral converges and its
stream is C¹. The physical velocity in the transport law therefore
uses an actual derivative of the stream. -/
theorem first_stream (hP : 0 < P) (hw : 5/2 < P) (hT : 0 < T)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    (hK : StripKernel (onPeriod P K)) (ht : t ∈ Icc 0 T)
    (hm : 0 ≤ M) (hM : HorizontalBound (Icc (-T) 0) e Z (t-T) M) (f : ℝ) :
    let w := firstPath hP T f p Z
    let w₀ := scalarPath p (fun _ => f) (firstGraph T Z)
    let stream := cellPotential P K (w t)
    (∀ z, IntegrableOn (cellIntegrand K (w t) z) (periodCell P)) ∧
      stream = potential (onPeriod P K) (w₀ t) ∧ ContDiff ℝ 1 stream := by
  intro w w₀ stream
  have B := first_admissible hT A
  have hi := uniqueDiffOn_Icc hT
  have hl : ContDiffOn ℝ 1 (fun _ => f) (Icc 0 T) := contDiffOn_const
  have hs (q : Point) : 5/4 ≤ |q.2| → w₀ t q = 0 :=
    (B.W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
  have he (z) := cellPotential_eq hP hw hs z (B.potential_integrable hi hl hn hK ht z)
  have heq : stream = potential (onPeriod P K) (w₀ t) := funext fun z => (he z).2
  refine ⟨fun z => (he z).1,heq,?_⟩
  rw [heq]
  exact (B.potential_C1 hi hl hn hK ht hm (first_horizontal_bound hT A ht hM)).1

/-- The graph equation with exterior potential at time t−T implies
the one-sided transport equation at physical time t. The external
velocity is J∇Ψ, evaluated on the central representative. -/
theorem first_transport (hP : 0 < P) (hw : 5/2 < P) (hT : 0 < T)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    (hK : StripKernel (onPeriod P K)) (hp : ∀ r, Function.Periodic (K r) P)
    (ht : t ∈ Icc 0 T) (hf : 0 < f) (hm : 0 ≤ M)
    (hM : HorizontalBound (Icc (-T) 0) e Z (t-T) M)
    (he : GraphEquation (Icc (-T) 0) e (onPeriod P K) p (fun _ => f) Z (t-T) 1 0 Ψ)
    (z : Point) (dΨ : Point →L[ℝ] ℝ)
    (hΨ : 3/4 < |(wrap hP z).2| → |(wrap hP z).2| < 5/4 →
      HasFDerivAt Ψ dΨ (wrap hP z)) :
    let w := firstPath hP T f p Z
    let stream := cellPotential P K (w t)
    HasDerivWithinAt (fun r => w r z)
      (-(fderiv ℝ (w t) z (GraphLevel.hamiltonian (fderiv ℝ stream z) + GraphLevel.hamiltonian dΨ)))
      (Icc 0 T) t := by
  intro w stream
  let w₀ := scalarPath p (fun _ => f) (firstGraph T Z)
  have B := first_admissible hT A
  have hi := uniqueDiffOn_Icc hT
  have hl : ContDiffOn ℝ 1 (fun _ => f) (Icc 0 T) := contDiffOn_const
  have hs (q : Point) : 5/4 ≤ |q.2| → w₀ t q = 0 :=
    (B.W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
  have heq : stream = potential (onPeriod P K) (w₀ t) :=
    (first_stream hP hw hT A hn hK ht hm hM f).2.1
  have heq' : fderiv ℝ stream z = fderiv ℝ (potential (onPeriod P K) (w₀ t)) (wrap hP z) :=
    (vertical_differential hP (cellPotential_vertical P (w t) hp) z).trans
      (congrArg (fun F => fderiv ℝ F (wrap hP z)) heq)
  have hd : fderiv ℝ (w t) z = fderiv ℝ (w₀ t) (wrap hP z) := periodize_derivative hP hw hs z
  rw [heq',hd]
  have hdf : HasDerivWithinAt (fun _ => f) (-2*0*f) (Icc 0 T) t := by
    simpa using hasDerivWithinAt_const t (Icc 0 T) f
  have htr := B.transport hi hl hn hK ht hf.ne' hdf hm (first_horizontal_bound hT A ht hM)
    (first_graph_equation hT.le ht he) (wrap hP z) dΨ hΨ
  simpa [w,w₀,firstPath,scalarPath,periodize,GraphLevel.drift,GraphLevel.velocity,
    show ((0,0) : Point) = 0 from rfl] using! htr

end GsqgSingular.FirstScale
