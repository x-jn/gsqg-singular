/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseDriven

@[expose] public section

/-!
# The full defect in the first-strip correction

Adding the two Fourier equations recovers the driven graph equation
with no residual. The projected source contains the omitted potential
with a plus sign. The comparison of sources uses the entire input graph.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip Hermitian)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {ε : ℝ} {m n : ℕ}
    {W : Weights T} {μ : Measure ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

theorem project_sub (u v : Strip W μ ε m) :
    project (u-v) = project u - project v := by
  apply eq_of_coeff_ae
  filter_upwards [project_coeff (u-v),coeff_sub (project u) (project v),
    project_coeff u,project_coeff v,coeff_sub u v] with k hp hd hu hv h
  rw [hp,hd,Pi.sub_apply,hu,hv]
  by_cases hk : k = 0
  · simp [hk,Mixed.nonzero_zero]
  · rw [Mixed.nonzero_apply _ hk,Mixed.nonzero_apply _ hk,Mixed.nonzero_apply _ hk,
      h,Pi.sub_apply]

theorem project_contracts (u v : Strip W μ ε m) :
    ‖project u - project v‖ ≤ ‖u-v‖ := by
  rw [← project_sub]
  exact norm_project _

namespace Family.TorusResponse
open Time (column J Follows Trace scaledX)

variable [FirstCountableTopology T] {D : Family ε m} (R : D.TorusResponse W μ)

/-- w is the carrier, z the correction, g the exterior trace, and e the
potential left out of the carrier equation. -/
def source (w z g e : Strip W μ ε m) :=
  project (R.plane.p.sum (w+z) - R.plane.p.sum w + R.series.sum (w+z) + g + e)

theorem source_identity (hn : n+1 ≤ m) (w z g e : Strip W μ ε m) :
    scaledX hn (R.plane.apply w - e) + scaledX hn (R.plane.L z + R.source w z g e) =
      scaledX hn (R.apply (w+z) + g) := by
  let M := (W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ
  let P := R.plane.p.sum (w+z) - R.plane.p.sum w + R.series.sum (w+z) + g + e
  change M (R.plane.apply w - e) + M (R.plane.L z + project P) = M _
  have hP : M (project P) = M P := diff_project hn P
  rw [map_add M (R.plane.L z),hP,← map_add M (R.plane.L z),← map_add M]
  apply congrArg M
  unfold P apply KernelData.Response.apply
  rw [map_add]
  abel

/-- No norm gain is lost at the projection. The estimates are in the
ordinary total-order space, prior to the selected time integral. -/
theorem source_difference {r : ℝ} (hr : 8*r < 1) (w z z' g g' e : Strip W μ ε m)
    (hz : ‖w‖ + (‖z‖ + ‖z'‖) ≤ r) :
    ‖R.source w z g e - R.source w z' g' e‖ ≤
      (Series.constant m D.toKernelData.cost 8 r * (‖w‖ + (‖z‖ + ‖z'‖)) +
        lipschitzCost m D.α D.Q r * D.L^(1-D.α)) * ‖z-z'‖ + ‖g-g'‖ := by
  let Q := R.plane.p.sum
  have hQ := R.plane.nonlinear.quadratic hr w z z' hz
  have h₁ : ‖Q (w+z) - Q (w+z')‖ ≤
      Series.constant m D.toKernelData.cost 8 r * (‖w‖ + (‖z‖ + ‖z'‖)) * ‖z-z'‖ := by
    refine (norm_le_norm_sub_add _ (fderiv ℂ Q w (z-z'))).trans ?_
    exact (add_le_add hQ.2.2.2 (hQ.2.2.1 (z-z'))).trans_eq (by ring)
  have h₂ := R.correction.periodic_difference hr
    ((norm_add_le w z).trans (by linarith [norm_nonneg z']))
    ((norm_add_le w z').trans (by linarith [norm_nonneg z]))
  rw [add_sub_add_left_eq_sub] at h₂
  unfold source
  refine (project_contracts _ _).trans ?_
  have he : (Q (w+z)-Q w + R.series.sum (w+z) + g + e) -
      (Q (w+z')-Q w + R.series.sum (w+z') + g' + e) =
      (Q (w+z)-Q (w+z')) + (R.series.sum (w+z)-R.series.sum (w+z')) + (g-g') := by abel
  change ‖(Q (w+z)-Q w + R.series.sum (w+z) + g + e) -
      (Q (w+z')-Q w + R.series.sum (w+z') + g' + e)‖ ≤ _
  rw [he,add_mul (_ * (‖w‖ + (‖z‖ + ‖z'‖)))]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) le_rfl)

/-- The inhomogeneous term retains the size of the periodic correction
to the carrier as well as the potential omitted from its equation. -/
theorem source_bound {r : ℝ} (hr : 8*r < 1) (w z g e : Strip W μ ε m)
    (hz : ‖w‖ + ‖z‖ ≤ r) :
    ‖R.source w z g e‖ ≤
      (Series.constant m D.toKernelData.cost 8 r * (‖w‖ + ‖z‖) +
        lipschitzCost m D.α D.Q r * D.L^(1-D.α)) * ‖z‖ + ‖g‖ +
        (lipschitzCost m D.α D.Q r * D.L^(1-D.α) * ‖w‖ + ‖e‖) := by
  have hw : ‖w‖ ≤ r := (le_add_of_nonneg_right (norm_nonneg _)).trans hz
  have hc := R.correction.periodic_difference hr hw
    (show ‖(0 : Strip W μ ε m)‖ ≤ r by rw [norm_zero]; exact (norm_nonneg _).trans hw)
  rw [Series.sum_zero R.correction.zero,sub_zero,sub_zero] at hc
  have h₀ : ‖R.source w 0 0 e‖ ≤
      lipschitzCost m D.α D.Q r * D.L^(1-D.α) * ‖w‖ + ‖e‖ := by
    simp only [source,add_zero,sub_self,zero_add]
    exact (norm_project _).trans ((norm_add_le _ _).trans (add_le_add hc le_rfl))
  have hd := R.source_difference hr w z 0 g 0 e (by simpa using hz)
  rw [norm_zero,add_zero,sub_zero,sub_zero] at hd
  exact (norm_le_norm_sub_add _ (R.source w 0 0 e)).trans (add_le_add hd h₀)

end Family.TorusResponse

namespace Family.TorusResponse
open Time (column J Follows Trace scaledX)

variable {S : ℝ} {D : Family ε m} {V : Weights (J S)}
    (R : D.TorusResponse V μ)

theorem driven_of_correction {h : 0 ≤ S} {hn : n+1 ≤ m}
    {w z g e : Strip V μ ε m}
    (hw : Follows h w (scaledX hn (R.plane.apply w - e)))
    (hz : Follows h z (scaledX hn (R.plane.L z + R.source w z g e))) :
    R.Driven h hn (w+z) g := by
  have he := hw.add hz
  rw [R.source_identity] at he
  exact he

/-- The selected correction, added to the carrier, gives (nl:pergraph)
at every point of both bands. -/
theorem graph_of_correction [SigmaFinite μ] [μ.IsNegInvariant]
    {φ lam : ℝ → ℝ} {Ψ : Path} (hS : 0 < S) (hφ : Band.Bump ε φ)
    (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hV : ∀ t, V.w t ≤ 1) (hω : ∀ t : J S, lam t = V.ω t)
    {hn : n+1 ≤ m} {w z g e : Strip V μ ε m}
    (hu : ‖w+z‖ ≤ 1/32) (hr : Hermitian (w+z))
    (he : Trace hS.le (w+z) g Ψ)
    (hw : Follows hS.le w (scaledX hn (R.plane.apply w - e)))
    (hz : Follows hS.le z (scaledX hn (R.plane.L z + R.source w z g e))) :
    let Z := column hS.le (w+z) 0
    Admissible ε (J S) (signedDensity φ) Z ∧
      (∀ t : J S, GraphKernel.Represents μ (atTime (w+z) t) (GraphLevel.slice Z t)) ∧
      (∀ t ∈ J S, GraphEquation (J S) ε (onPeriod D.L (periodicKernel D.α D.δ))
        (signedDensity φ) lam Z t 1 0 (Ψ t)) :=
  R.driven_graph hS hφ hq hc hχ hV hω hu hr he (R.driven_of_correction hw hz)

end Family.TorusResponse
end GsqgSingular.GraphLevel.ErrorMode
