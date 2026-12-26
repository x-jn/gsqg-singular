/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripTemporal
public import GsqgSingular.CarrierTrace
public import GsqgSingular.LateGraphCutoff

@[expose] public section

/-!
# Exact central traces of a localized carrier

The derivative of the localized primitive equals the displacement
excess wherever the cutoff is locally one. The constant mode of the
primitive is kept until after localization.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000

variable {α ε ω μ Δ x y : ℝ} {p : ℕ} {Z : Coeff} {φ η : ℝ → ℝ} {f : ℝ → ℂ}
    {G : Capped.Grid}

theorem powers_excess (hp : 1 ≤ p) (V : Coeff) (r x y : ℝ) :
    (∑ j ∈ Finset.Icc 2 p, (r:ℂ)^j * synth V j x y).re = excess p V r (x,y) := by
  have hj : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext j
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  simp only [excess,Pi.sub_apply,displacement,polynomial]
  rw [Finset.Icc_self,Finset.sum_singleton,hj,Finset.sum_insert (by simp),
    Complex.add_re,add_sub_cancel_left]

theorem trace_excess (hp : 1 ≤ p) (V : Coeff) (r : ℝ) (hη : η x = 1) (y : ℝ) :
    traceValue 2 p 0 V η r (x,y) = excess p V r (x,y) := by
  rw [← powers_excess hp]
  simp only [traceValue,horizontal,synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    localizedMode,iteratedDeriv_zero,hη,Complex.ofReal_one,one_pow,one_mul,
    Finset.mul_sum,mul_assoc]

theorem core_primitive (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hω : 0 < ω) (hμ : 0 < μ) (hp : 1 ≤ p) (r : ℝ)
    (hη : ∀ᶠ z in 𝓝 x, η z = 1) (hy : y ∈ domain ε) :
    localizedDerivative p (prim α ε ω μ φ p Z) η r (x,y) = excess p Z r (x,y) := by
  unfold localizedDerivative
  apply HasDerivAt.deriv
  apply (primitive_space s H hω hμ hp r x hy).congr_of_eventuallyEq
  filter_upwards [hη] with z hz
  simp only [hz,Complex.ofReal_one,one_pow,mul_one]
  exact powers_excess hp _ _ _ _

theorem core_cutoff (hΔ : 0 < Δ) (hP : Δ/8 ≤ G.period/2) (hx : |x| < Δ/8) :
    ∀ᶠ z in 𝓝 x, eta G Δ 0 z = 1 := by
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with z hz
  change |z| < Δ/8 at hz
  apply eta_one hΔ (hz.le.trans hP)
  push_cast
  linarith

theorem central_trace (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hω : 0 < ω) (hμ : 0 < μ) (hp : 1 ≤ p) (r : ℝ)
    (hΔ : 0 < Δ) (hP : Δ/8 ≤ G.period/2) (hx : |x| < Δ/8) (hy : y ∈ domain ε) :
    traceValue 2 p 0 Z (eta G Δ 0) r (x,y) = excess p Z r (x,y) ∧
    localizedDerivative p (prim α ε ω μ φ p Z) (eta G Δ 0) r (x,y) = excess p Z r (x,y) := by
  have hη := core_cutoff hΔ hP hx
  exact ⟨trace_excess hp Z r hη.self_of_nhds y,core_primitive s H hω hμ hp r hη hy⟩

end GsqgSingular.Carrier.Lift
