/- Jianuo Xu, 2026. CC BY 4.0.
   Analytic lifting as in Horizontal/GraphSeries.lean, starting at degree one. -/
module

public import GsqgSingular.GraphLevelErrorOperator
public import GsqgSingular.Horizontal.GraphSeries

@[expose] public section

/-!
# The whole periodic correction as a Banach-space analytic map

The linear term is retained and the constant term is subtracted before
lifting. There is no smallness condition on the frequency ratios.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Family
open Horizontal Horizontal.VerticalJet Horizontal.StarProduct Horizontal.Weights
open Horizontal.KernelData (Strip)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m : ℕ} {ε : ℝ} {μ : Measure ℝ} (D : Family ε m) (W : Weights T)

set_option synthInstance.maxHeartbeats 120000

structure Represents (μ : Measure ℝ)
    (p : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)) : Prop where
  zero : p 0 = 0
  bounds : Series.Bound p m D.operatorCost 8
  coefficient : ∀ (n : ℕ) (u : Fin (n+1) → Strip W μ ε m),
    Integrable (fun k => D.kernel W k (inputs u k)) (Measure.pi (fun _ : Fin (n+1) => μ)) ∧
    Tests (Measure.pi (fun _ : Fin (n+1) => μ)) (fun k => ∑ i, k i)
      (fun k => D.kernel W k (inputs u k)) μ (coeff (p (n+1) u))

private theorem zero_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ‖(0 : X [×n]→L[ℂ] X)‖ ≤ B := by
  rw [norm_zero]
  exact hB

set_option maxHeartbeats 1000000 in
/-- The nonlinear potential exists on each of the three frequency
measures. A unit time weight is allowed, as are smaller positive weights. -/
theorem series_exists [SigmaFinite μ] (hμ : SumMeasure μ) (hw : ∀ t, W.w t ≤ 1) :
    ∃ p, D.Represents W μ p := by
  have h (n : ℕ) := D.operator W (μ := fun _ : Fin (n+1) => μ)
    (U := fun _ => W) (hμ (n+1) (by omega)) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun t => by
      rw [Fin.prod_const]
      exact pow_le_of_le_one (W.w_pos t).le (hw t) (by omega))
  choose L hL htest using h
  let p : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)
    | 0 => 0
    | n+1 => L n
  refine ⟨p, rfl, ⟨D.operatorCost_nonneg, by norm_num, ?_⟩, htest⟩
  intro n
  have hc := D.operatorCost_nonneg
  match n with
  | 0 => exact zero_bound (X := Strip W μ ε m) 0 (by positivity)
  | n+1 => simpa only [Fintype.card_fin] using hL n

variable {D W} {p : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)}

set_option maxHeartbeats 700000 in
/-- Evaluation of Dₙ at a time, a horizontal point and a vertical point
is the inverse transform of the actual graph multiplier. -/
theorem Represents.synthesis (h : D.Represents W μ p)
    (n : ℕ) (u : Fin (n+1) → Strip W μ ε m) (t : T) (x : ℝ) (y : domain ε) :
    coord (domain ε) m 0 (synth μ (coeff (p (n+1) u)) x t) y =
      ∫ k : Fin (n+1) → ℝ, Complex.exp (↑((∑ i, k i)*x) * Complex.I) •
        mode D.α D.L D.δ D.q (W.ω t) k
          (fun i => value 0 (coeff (u i) (k i) t)) y ∂Measure.pi (fun _ => μ) := by
  let L := (coordCLM (domain ε) m 0 y).comp (ContinuousMap.evalCLM ℂ t)
  obtain ⟨hi,ht⟩ := h.coefficient n u
  refine (ht.phase_map (by fun_prop) hi L x).trans ?_
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  exact congrArg (Complex.exp (↑((∑ i, k i)*x) * Complex.I) • ·)
    (ErrorMode.output_apply (D.tuple (W.ω_pos t).le k (fun i => coeff (u i) (k i) t)) D.period y)

section Norm

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

theorem series_lipschitz {P : FormalMultilinearSeries ℂ X Y} {B A r : ℝ}
    (hp : Series.Bound P m B A) (hr : A*r < 1) {x y : X} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖P.sum x - P.sum y‖ ≤ Series.majorant (m+1) (B * 2^m * A) A r * ‖x-y‖ := by
  let : NormedSpace ℝ X := .restrictScalars ℝ ℂ X
  have hm (z : X) (hz : z ∈ Metric.closedBall (0 : X) r) : ‖z‖ ≤ r := by simpa using hz
  refine (convex_closedBall (0 : X) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := P.derivSeries.sum) ?_ ?_ (by simpa using hy) (by simpa using hx)
  · exact fun z hz => (FormalMultilinearSeries.hasFDerivAt_sum
      (hp.in_radius ((mul_le_mul_of_nonneg_left (hm z hz)
        hp.A_nonneg).trans_lt hr))).hasFDerivWithinAt
  · exact fun z hz => hp.deriv.sum_le hr (hm z hz)

end Norm

def lipschitzCost (m : ℕ) (α Q r : ℝ) :=
  Series.majorant (m+1) (((m+1 : ℝ) * Q * errorSize α *
    (6 * 2 * (1 + 1/(α-1)) / (2:ℝ)^(1-α))) * 2^m * 8) 8 r

set_option maxHeartbeats 700000 in
/-- The full correction is Lipschitz with the gain L^(1-α), including
its linear part, before deletion of the output zero frequency. -/
theorem Represents.periodic_difference (h : D.Represents W μ p) {r : ℝ} (hr : 8*r < 1)
    {u v : Strip W μ ε m} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖p.sum u - p.sum v‖ ≤ lipschitzCost m D.α D.Q r * D.L^(1-D.α) * ‖u-v‖ := by
  refine (series_lipschitz h.bounds hr hu hv).trans_eq ?_
  rw [D.operatorCost_formula]
  congr 1
  unfold lipschitzCost Series.majorant
  rw [← tsum_mul_right]
  exact tsum_congr fun _ => by ring

end GsqgSingular.GraphLevel.ErrorMode.Family
