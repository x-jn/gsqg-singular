/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Gradient.lean,
   Gsqg/Lifetime.lean and Gsqg/EnergyUnique.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalEnergy
public import GsqgSingular.CrossFourier

@[expose] public section

/-! # Energy identity under continuous transport -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace GsqgSingular.ClassicalSolution

open EnergyUnique
variable {α S t s : ℝ} {f g : Field} {θ ψ : Path} {u v : Velocity}
set_option maxHeartbeats 700000

theorem difference_identity (h : ClassicalSolution α f S θ u) (k : ClassicalSolution α g S ψ v)
    (ht : t ∈ Icc 0 S) :
    (∫ x in cell, density θ ψ u v t x) =
      ∫ x in cell, 2 * (θ t x - ψ t x) * fderiv ℝ (θ t) x (v t x - u t x) := by
  let d := θ t - ψ t
  have hθ := slice h ht
  have hψ := slice k ht
  have hd : ContDiff ℝ 1 d := hθ.1.sub hψ.1
  have hp : Periodic d := by
    intro x p
    simp only [d, Pi.sub_apply, hθ.2 x p, hψ.2 x p]
  have hv := velocity_slice k ht
  have hz := CrossFourier.transport_cancellation hd hp hv (k.law t ht)
  have hi : IntegrableOn (fun x => 2 * d x * fderiv ℝ d x (v t x)) cell :=
    ((continuous_const.mul hd.continuous).mul
      ((hd.continuous_fderiv (by simp)).clm_apply hv)).continuousOn.integrableOn_compact
        Gradient.cell_compact
  have hi' : IntegrableOn (density θ ψ u v t) cell :=
    (ContinuousOn.uncurry_left t ht (density_continuous h k)).integrableOn_compact
      Gradient.cell_compact
  rw [← add_zero (∫ x in cell, density θ ψ u v t x), ← hz, ← integral_add hi' hi]
  apply integral_congr_ae
  filter_upwards with x
  unfold d density
  rw [fderiv_sub (hθ.1.differentiable (by simp) x) (hψ.1.differentiable (by simp) x), map_sub]
  change 2 * (θ t x - ψ t x) * (-(fderiv ℝ (θ t) x (u t x)) + fderiv ℝ (ψ t) x (v t x)) +
    2 * (θ t x - ψ t x) * (fderiv ℝ (θ t) x (v t x) - fderiv ℝ (ψ t) x (v t x)) = _
  ring

end GsqgSingular.ClassicalSolution
