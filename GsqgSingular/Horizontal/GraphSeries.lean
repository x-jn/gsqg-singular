/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.GraphOperator
public import GsqgSingular.Horizontal.Series

@[expose] public section

/-!
# The nonlinear graph series on a strip

The series starts in degree two. Its n-th coefficient is identified by
the actual Fourier pushforward, with a representative common to every
evaluation point. The real upper bound on the radius parameter does
not depend on the order of the vertical jets.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.Horizontal
open VerticalJet StarProduct Weights

/-- Positive arities suffice, so this includes Lebesgue measure alone. -/
def SumMeasure (μ : Measure ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    (Measure.pi (fun _ : Fin n => μ)).map (fun k => ∑ i, k i) ≪ μ

theorem mixed_sum : SumMeasure Mixed.mixed := fun n _ => Push.mixed_frequency.map_sum_ac n

theorem first_sum (N : ℕ) (hN : 0 < N) : SumMeasure (Mixed.first N hN) :=
  fun n _ => (Push.first_frequency N hN).map_sum_ac n

theorem lebesgue_sum : SumMeasure volume := fun _ => volume_sum_ac

namespace Tests

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ} {S : Ω → ℝ}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {M : Ω → X} {G : ℝ → X}

theorem phase (h : Tests μ S M ν G) (x : ℝ) :
    synth ν G x = ∫ z, Complex.exp (↑(S z*x) * Complex.I) • M z ∂μ :=
  (h (fun k => Complex.exp (↑(k*x) * Complex.I)) (by fun_prop)
    (fun k => (Complex.norm_exp_ofReal_mul_I (k*x)).le)).symm

theorem phase_map [CompleteSpace X] [CompleteSpace Y] (h : Tests μ S M ν G)
    (hS : Measurable S) (hi : Integrable M μ) (L : X →L[ℂ] Y) (x : ℝ) :
    L (synth ν G x) = ∫ z, Complex.exp (↑(S z*x) * Complex.I) • L (M z) ∂μ := by
  rw [h.phase x, ← L.integral_comp_comm (Push.integrable_phase hi hS x)]
  simp only [map_smul]

end Tests

namespace KernelData

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m : ℕ} {ε : ℝ} {μ : Measure ℝ} (D : KernelData ε m) (W : Weights T)

set_option synthInstance.maxHeartbeats 120000

/-- This is the space of inputs and outputs of the nonlinear potential. -/
abbrev Strip (W : Weights T) (μ : Measure ℝ) (ε : ℝ) (m : ℕ) :=
  W.Space μ (domain ε) m

/-- Exact test identities defining the graph potential with its constant
and linear parts removed. -/
structure Represents (μ : Measure ℝ)
    (p : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)) : Prop where
  zero : p 0 = 0
  one : p 1 = 0
  bounds : Series.Bound p m D.cost 8
  coefficient : ∀ (n : ℕ) (u : Fin (n+2) → Strip W μ ε m),
    Integrable (fun k => D.kernel W k (inputs u k)) (Measure.pi (fun _ : Fin (n+2) => μ)) ∧
    Tests (Measure.pi (fun _ : Fin (n+2) => μ)) (fun k => ∑ i, k i)
      (fun k => D.kernel W k (inputs u k)) μ (coeff (p (n+2) u))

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
  have h (n : ℕ) := D.operator W (μ := fun _ : Fin (n+2) => μ)
    (U := fun _ => W) (hμ (n+2) (by omega)) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun t => by
      rw [Fin.prod_const]
      exact pow_le_of_le_one (W.w_pos t).le (hw t) (by omega))
  choose L hL htest using h
  let p : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)
    | 0 => 0
    | 1 => 0
    | n+2 => L n
  refine ⟨p, rfl, rfl, ⟨D.cost_nonneg, by norm_num, ?_⟩, htest⟩
  intro n
  have hc := D.cost_nonneg
  match n with
  | 0 => exact zero_bound (X := Strip W μ ε m) 0 (by positivity)
  | 1 => exact zero_bound (X := Strip W μ ε m) 1 (by positivity)
  | n+2 => simpa only [Fintype.card_fin] using hL n

variable {D W} {p : FormalMultilinearSeries ℂ (Strip W μ ε m) (Strip W μ ε m)}

set_option maxHeartbeats 700000 in
/-- Evaluation of Dₙ at a time, a horizontal point and a vertical point
is the inverse transform of the actual graph multiplier. -/
theorem Represents.synthesis (h : D.Represents W μ p)
    (n : ℕ) (u : Fin (n+2) → Strip W μ ε m) (t : T) (x : ℝ) (y : domain ε) :
    coord (domain ε) m 0 (synth μ (coeff (p (n+2) u)) x t) y =
      ∫ k : Fin (n+2) → ℝ, Complex.exp (↑((∑ i, k i)*x) * Complex.I) •
        GraphKernel.mode D.α D.c D.χ D.q (W.ω t) k
          (fun i => value 0 (coeff (u i) (k i) t)) y ∂Measure.pi (fun _ => μ) := by
  let L := (coordCLM (domain ε) m 0 y).comp (ContinuousMap.evalCLM ℂ t)
  obtain ⟨hi,ht⟩ := h.coefficient n u
  refine (ht.phase_map (by fun_prop) hi L x).trans ?_
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  exact congrArg (Complex.exp (↑((∑ i, k i)*x) * Complex.I) • ·)
    ((D.tuple (W.ω_pos t).le k (fun i => coeff (u i) (k i) t)).output_apply y)

set_option maxHeartbeats 800000 in
/-- All three estimates (nl:quad) in the single Banach norm. -/
theorem Represents.quadratic (h : D.Represents W μ p) {r : ℝ} (hr : 8*r < 1)
    (F z₁ z₂ : Strip W μ ε m) (hz : ‖F‖ + (‖z₁‖ + ‖z₂‖) ≤ r) :
    AnalyticAt ℂ p.sum F ∧
    ‖p.sum F‖ ≤ Series.constant m D.cost 8 r * ‖F‖^2 ∧
    (∀ z, ‖fderiv ℂ p.sum F z‖ ≤ Series.constant m D.cost 8 r * ‖F‖ * ‖z‖) ∧
    ‖p.sum (F+z₁) - p.sum (F+z₂) - fderiv ℂ p.sum F (z₁-z₂)‖ ≤
      Series.constant m D.cost 8 r * (‖z₁‖ + ‖z₂‖) * ‖z₁-z₂‖ := by
  have hF : ‖F‖ ≤ r := (le_add_of_nonneg_right (by positivity)).trans hz
  exact ⟨h.bounds.analytic ((mul_le_mul_of_nonneg_left hF (by norm_num :
      (0:ℝ) ≤ 8)).trans_lt hr),
    h.bounds.quadratic hr h.zero h.one hF, h.bounds.tangent hr h.one hF,
    h.bounds.remainder hr hz⟩

end KernelData
end GsqgSingular.Horizontal
