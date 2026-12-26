/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeGraph
public import GsqgSingular.GraphKernelFrozen

@[expose] public section

/-!
# The first variation and its frozen multiplier on every lattice

The degree-one term is diagonal in the actual Fourier coefficients.
Its value is the complex Fréchet derivative of the analytic graph
increment at the origin, with the full kernel at every frequency.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 770000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {ε a b : ℝ}

theorem Family.singleton (F : Family G (fun _ : Fin 1 => W) W E m)
    (u : Space G K W E m) (j : ℤ) :
    coeff (F.operator K (fun _ => u)) j =
      F.symbol (fun _ => j) (fun _ => coeff u j) := by
  rw [← (F.coefficient (fun _ => u) j).tsum_eq, tsum_eq_single (fun _ => j)]
  · rw [Fin.sum_univ_one, ite_eq_left rfl]
    rfl
  · intro k hk
    rw [Fin.sum_univ_one, ite_eq_right]
    intro he
    exact hk (funext fun i => by rw [Subsingleton.elim i 0, he])

namespace Expansion
variable (F : Expansion G W E m b a)

theorem derivative_zero (u : Space G K W E m) :
    fderiv ℂ (F.series K).sum 0 u = (F.family 0).operator K (fun _ => u) := by
  have hr := (F.bounds K).in_radius (x := 0) (by simp)
  have h := ((F.series K).hasFPowerSeriesOnBall
    (zero_le.trans_lt hr)).hasFPowerSeriesAt.hasFDerivAt
  rw [h.fderiv]
  let I := continuousMultilinearCurryFin1 ℂ (Space G K W E m) (Space G K W E m)
  exact congrArg (fun p => p (fun _ => u)) (I.symm_apply_apply (F.series K 1))

theorem linear_coeff (u : Space G K W E m) (j : ℤ) :
    coeff (fderiv ℂ (F.series K).sum 0 u) j =
      (F.family 0).symbol (fun _ => j) (fun _ => coeff u j) := by
  rw [F.derivative_zero]
  exact Family.singleton (F.family 0) u j

theorem taylor {u : Space G K W E m} (hu : a * ‖u‖ < 1) :
    (F.series K).sum u = fderiv ℂ (F.series K).sum 0 u + (F.nonlinear K).sum u := by
  rw [F.derivative_zero]
  exact F.split hu

end Expansion

variable [FirstCountableTopology T] (D : KernelData ε m) (hw : ∀ t, W.w t ≤ 1)

theorem graph_linear_mode (u : Space G K W (domain ε) m) (j : ℤ) (t : T) (y : domain ε) :
    coord (domain ε) m 0 (coeff (fderiv ℂ ((graph G W D hw).series K).sum 0 u) j t) y =
      GraphKernel.mode D.α D.c D.χ D.q (W.ω t) (fun _ : Fin 1 => G.freq j)
        (fun _ => value 0 (coeff u j t)) y := by
  rw [Expansion.linear_coeff]
  exact (D.tuple (W.ω_pos t).le (fun _ : Fin 1 => G.freq j)
    (fun _ => coeff u j t)).output_apply y

/-- Formula (nl:linear), also at zero frequency. -/
theorem graph_frozen {φ : ℝ → ℝ} (hφ : Band.Bump ε φ)
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hq : D.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (u : Space G K W (domain ε) m) (j : ℤ) (t : T) (y : domain ε) :
    coord (domain ε) m 0 (coeff (fderiv ℂ ((graph G W D hw).series K).sum 0 u) j t) y =
      GraphKernel.frozen D.α φ (W.ω t * G.freq j) (value 0 (coeff u j t)) y := by
  rw [graph_linear_mode, hc, hχ, hq]
  exact (GraphKernel.linear_multiplier D.ha D.hb hφ D.upper y.property
    (W.ω t) (fun _ : Fin 1 => G.freq j) (fun _ => value 0 (coeff u j t))
    (GraphKernel.value_measurable _ _) (fun _ => value_le _ _ _)).2

end GsqgSingular.Horizontal.Capped
