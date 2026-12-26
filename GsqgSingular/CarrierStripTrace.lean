/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripTraceCosts
public import GsqgSingular.LateProfileMixed

@[expose] public section

/-!
# High order traces of the localized displacement and primitive

The estimate holds for arbitrary fixed smooth windows. A horizontal
derivative can fall on the window in the primitive term.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

variable {α ε ω μ Ω L Q T r B C : ℝ} {m p n i : ℕ} {Z : Coeff}
    {φ η : ℝ → ℝ} {f : ℝ → ℂ} {D : coefficientData}

def tracePrice (p m n : ℕ) (T : ℝ) := (2:ℝ)^m * traceCost 2 p n T (fun _ _ => 1)

theorem tracePrice_nonneg (p m n : ℕ) (hT : 0 ≤ T) : 0 ≤ tracePrice p m n T :=
  mul_nonneg (by positivity) (traceCost_nonneg hT (fun _ _ => zero_le_one) _ _ _)

theorem trace_quadratic (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε)
    (hε : ε ≤ 1/10) (hη : Cutoff η n T) (hi : i+m ≤ n)
    (hr : 0 ≤ r) (hC : 0 ≤ C)
    (h : ∀ j ∈ Finset.Icc 2 p, ∀ k ∈ shell j, r^j * size ε m (Z j k) ≤ C * r^2) :
    GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
      (tracePrice p m n T * C * r^2) (traceValue 2 p i Z η r) := by
  let b := traceCost 2 p n T (fun _ _ => 1)
  have hb : 0 ≤ b := traceCost_nonneg hη.nonneg (fun _ _ => zero_le_one) _ _ _
  have h₁ : traceCost 2 p n T (fun _ _ => C*r) = b * (C*r) := by
    unfold b traceCost
    simp only [Finset.sum_mul,mul_one]
  rw [tracePrice,show (2:ℝ)^m * traceCost 2 p n T (fun _ _ => 1) * C * r^2 =
      2^m * (b * (C*r) * r) by unfold b; ring]
  refine LateProfile.Mixed.carrier h₀ (trace_smooth hZ h₀ hε hη.1 2 p i m r)
    (mul_nonneg (mul_nonneg hb (mul_nonneg hC hr)) hr) ?_
  intro a b' hab x y hy
  rw [← h₁]
  exact mixed_trace (d := 2) (p := p) (i := i) (a := a) (C := fun _ _ => C*r)
    hZ h₀ hε hη (by omega : i+a ≤ n) (by omega : b' ≤ m) hr (fun j hj k hk => (h j hj k hk).trans_eq (by ring)) x hy

section
variable (m : ℕ) (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z)
    (H : Region α ε ω φ) (res : Resolves α ε ω (L^(-40:ℝ)) φ)
    (hΩ : ω ≤ Ω) (hL : 1 ≤ L)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hc : Entries p ε (L^(-40:ℝ)) Z D)
    (hr : 0 ≤ r) (hr' : r ≤ L^(-78:ℝ))

include s H res hΩ hL hd hc hr hr'

theorem trace_displacement (hη : Cutoff η m T) :
    GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
      (tracePrice p m m T * tailCost Ω 0 p D m * L^2 * r^2)
      (traceValue 2 p 0 Z η r) := by
  rw [mul_assoc (tracePrice _ _ _ _)]
  exact trace_quadratic (i := 0) (m := m) s.regular H.small H.upper hη (by omega) hr
    (mul_nonneg (tailCost_nonneg (H.scale.trans hΩ) _ _ _ _) (sq_nonneg _))
    (fun _ hj _ hk => mode_displacement m s H res hΩ hL hd hc hr hr' hj hk)

theorem trace_primitive (hω : 0 < ω)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    (hη : Cutoff η (m+1) T) :
    GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
      (tracePrice p m (m+1) T * modeCharge p α Ω Q D m * L^40 * r^2)
      (localizedDerivative p (prim α ε ω (L^(-40:ℝ)) φ p Z) η r) := by
  have hn : 0 ≤ modeCharge p α Ω Q D m :=
    finiteCost_nonneg zero_le_one (fun _ _ => primitiveCost_nonneg ..)
  rw [localized_eq hη.1,mul_assoc (tracePrice _ _ _ _)]
  exact trace_quadratic (i := 1) (m := m) (s.prim_regular H) H.small H.upper hη (by omega) hr
    (mul_nonneg hn (pow_nonneg (zero_le_one.trans hL) _))
    (fun _ hj _ hk => mode_primitive m s H res hΩ hL hd hc hr hr' hω hq hj hk)

end
end GsqgSingular.Carrier.Lift
