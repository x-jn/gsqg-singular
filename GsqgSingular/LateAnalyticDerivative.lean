/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticDefs

@[expose] public section

/-!
# Complex analyticity and the derivative after moving reweighting
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {P : Moving} {G : Grid} {K ε r : ℝ} {m : ℕ}
    (S : Stretch P) (D : KernelData ε m)
    {u : P.Paths G K (domain ε) m}

theorem Q_analytic (hu : 8 * ‖S.toPlain u‖ < 1) : AnalyticAt ℂ (S.Q D) u :=
  (S.ofPlain.analyticAt _).comp
    ((((graph G S.plain D S.plain_le).nonlinear_bounds (ENNReal.ofReal K)).analytic hu).comp
      (S.toPlain.analyticAt u))

theorem Q_derivative (hu : 8 * ‖S.toPlain u‖ < 1) :
    HasFDerivAt (S.Q D)
      (S.ofPlain.comp ((fderiv ℂ
        ((graph G S.plain D S.plain_le).nonlinear (ENNReal.ofReal K)).sum
        (S.toPlain u)).comp S.toPlain)) u := by
  have h := ((graph G S.plain D S.plain_le).nonlinear_bounds
    (ENNReal.ofReal K)).analytic hu
  exact S.ofPlain.hasFDerivAt.comp u (h.differentiableAt.hasFDerivAt.comp u
    S.toPlain.hasFDerivAt)

theorem toPlain_Q_derivative (hu : 8 * ‖S.toPlain u‖ < 1)
    (v : P.Paths G K (domain ε) m) :
    S.toPlain (fderiv ℂ (S.Q D) u v) =
      fderiv ℂ ((graph G S.plain D S.plain_le).nonlinear (ENNReal.ofReal K)).sum
        (S.toPlain u) (S.toPlain v) := by
  rw [(S.Q_derivative D hu).fderiv,ContinuousLinearMap.comp_apply,
    toPlain_ofPlain,ContinuousLinearMap.comp_apply]


theorem Q_quadratic (hr : 8*r < 1) (hu : ‖S.toPlain u‖ ≤ r) :
    ‖S.toPlain (S.Q D u)‖ ≤ Series.constant m D.cost 8 r * ‖S.toPlain u‖^2 := by
  rw [toPlain_Q]
  exact ((graph G S.plain D S.plain_le).nonlinear_bounds _).quadratic hr rfl rfl hu

theorem Q_tangent (hr : 8*r < 1) (hu : ‖S.toPlain u‖ ≤ r)
    (v : P.Paths G K (domain ε) m) :
    ‖S.toPlain (fderiv ℂ (S.Q D) u v)‖ ≤
      Series.constant m D.cost 8 r * ‖S.toPlain u‖ * ‖S.toPlain v‖ := by
  rw [toPlain_Q_derivative S D ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans_lt hr)]
  exact ((graph G S.plain D S.plain_le).nonlinear_bounds _).tangent hr rfl hu _

@[simp] theorem Q_zero :
    S.Q D (0 : P.Paths G K (domain ε) m) = 0 := by
  rw [Q,map_zero,Series.sum_zero (p := (graph G S.plain D S.plain_le).nonlinear
    (ENNReal.ofReal K)) rfl,map_zero]

@[simp] theorem Q_derivative_zero :
    fderiv ℂ (S.Q D) (0 : P.Paths G K (domain ε) m) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := S.Q_tangent D (u := (0 : P.Paths G K (domain ε) m))
    (by norm_num : (8:ℝ)*0 < 1) (by simp) v
  rw [map_zero,norm_zero,mul_zero,zero_mul,norm_le_zero_iff] at h
  simpa using congrArg S.ofPlain h

end GsqgSingular.LateGraph.Moving.Stretch
