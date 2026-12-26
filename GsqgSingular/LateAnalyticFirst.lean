/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticDerivative
public import GsqgSingular.LateAnalyticBalance

@[expose] public section

/-!
# The true first variation of the moving graph potential
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped Filter
open scoped Topology

variable {P : Moving} {G : Grid} {K ε : ℝ} {m : ℕ}
    (S : Stretch P) (D : KernelData ε m)
    {u : P.Paths G K (domain ε) m}

theorem total_analytic (hu : 8 * ‖S.toPlain u‖ < 1) :
    AnalyticAt ℂ (S.total D) u :=
  (S.ofPlain.analyticAt _).comp
    ((((graph G S.plain D S.plain_le).bounds (ENNReal.ofReal K)).analytic hu).comp
      (S.toPlain.analyticAt u))

theorem total_derivative (hu : 8 * ‖S.toPlain u‖ < 1) :
    HasFDerivAt (S.total D)
      ((S.kernel D).act G K + fderiv ℂ (S.Q D) u) u := by
  have h : HasFDerivAt ((S.kernel D).act G K) ((S.kernel D).act G K) u :=
    ((S.kernel D).act G K).hasFDerivAt
  refine (h.add (S.Q_analytic D hu).differentiableAt.hasFDerivAt).congr_of_eventuallyEq ?_
  have hc : Continuous (fun x : P.Paths G K (domain ε) m => 8 * ‖S.toPlain x‖) :=
    continuous_const.mul S.toPlain.continuous.norm
  exact ((hc.tendsto u).eventually (gt_mem_nhds hu)).mono fun _ hx => S.total_split D hx

theorem total_derivative_zero :
    HasFDerivAt (S.total D) ((S.kernel D).act G K)
      (0 : P.Paths G K (domain ε) m) := by
  simpa only [Q_derivative_zero,add_zero] using
    S.total_derivative D (u := (0 : P.Paths G K (domain ε) m)) (by simp)

theorem full_variation_zero (b : C(P.Time,Jet (domain ε) m)) :
    HasFDerivAt
      (fun v : P.Paths G K (domain ε) m => S.total D v - (vertical b).act G K v)
      ((S.operator D b).act G K) 0 := by
  have he : (S.operator D b).act G K =
      (S.kernel D).act G K - (vertical b).act G K :=
    ContinuousLinearMap.ext fun v => Diagonal.minus_act (S.kernel D) (vertical b) v
  rw [he]
  exact (S.total_derivative_zero D).sub ((vertical b).act G K).hasFDerivAt

end GsqgSingular.LateGraph.Moving.Stretch
