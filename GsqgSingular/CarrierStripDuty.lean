/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripExact
public import GsqgSingular.CarrierStripScale

@[expose] public section

/-!
# The first interval and the exact analytic response

The response may be the plane component of any periodic kernel family.
The bounds and time derivative use the same path and the omitted primitive
is defined by subtraction in the response space.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512

variable {S α ε ω R L C : ℝ} {m n p N : ℕ} {V : Weights (Time.J S)} {hN : 0 < N}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {r : C(Time.J S, ℝ)} {h : 0 ≤ S}

def errorCost (R : ℝ) (m : ℕ) (C : ℝ) := (1+R)^m * |C|

def Dynamics (V : Weights (Time.J S)) (hN : 0 < N) (h : 0 ≤ S) (m : ℕ)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (r : C(Time.J S, ℝ)) (R C : ℝ) : Prop :=
  let w := wave V (first N hN) m s.regular r p
  ‖w‖ ≤ 1/32 ∧
  ∀ (P : KernelData ε m) (A : P.Response V (Mixed.first N hN)),
    P.α = α → P.c = GraphKernel.greenConstant α → P.χ = (fun _ => 1) →
    P.q = (fun y => (GraphLevel.signedDensity φ y : ℂ)) →
    let e := defect (first N hN) A s H r
    HasSum (omitted V (first N hN) m s H r) e ∧
    KernelData.Hermitian e ∧ Reflected 1 e ∧
    ‖e‖ ≤ errorCost R m C * (L^(-78:ℝ))^2 * (1/L^38)^(p-1) ∧
    ∀ n (hn : n+1 ≤ m), Time.Follows h w (Time.scaledX hn (A.apply w - e))

theorem first_dynamics (hN : 0 < N) (m : ℕ)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω (L^(-40:ℝ)) φ)
    (hf : Band.SmoothWave ε φ (α-1) ω (L^(-40:ℝ)) f)
    (hL : 1 ≤ L) (hR : ω ≤ R)
    (hω : ∀ t, V.ω t = ω) (hρ : ∀ t, V.ρ t ≤ R) (hw : ∀ t, V.w t = 1)
    (hg : Grows h (ω*L^(-40:ℝ)) r)
    (hr : ∀ t, |r t| ≤ L^(-78:ℝ))
    (hu : ‖wave V (first N hN) m s.regular r p‖ ≤ 1/32)
    (ht : ∀ t, Taylor α ε ω φ p Z (r t))
    (hs : Summable (PacketBudget.remainderMass p ε R 1 (L^(-78:ℝ)) m m
      (form α ε ω φ p Z)))
    (hs' : ∑' i, PacketBudget.remainderMass p ε R 1 (L^(-78:ℝ)) m m
        (form α ε ω φ p Z) i ≤ C * (L^(-78:ℝ))^2 * L^PacketBudget.defect p) :
    Dynamics V hN h m s H r R C := by
  refine ⟨hu,?_⟩
  intro P A ha hc hχ hq e
  obtain ⟨he,he₁,he₂,hb⟩ := first_defect A s H res hf ha hc hχ hq hw hω hu hR hρ
    (B := 1) le_rfl (scale_budget hL).2.1.le hr ht hs
  refine ⟨he,he₁,he₂,hb.trans ?_,fun _ hn => follows (first N hN) hn A s H hg hω⟩
  have hR₀ := H.scale.trans hR
  have hL₀ := zero_lt_one.trans_le hL
  rw [errorCost, mul_assoc _ |C|, mul_assoc ((1+R)^m)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [loss_eq hL₀] at hs'
  exact hs'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) (by positivity))

/-- There is an admissible response at every positive regularity order. -/
theorem response_witness (H : Region α ε ω φ) (hN : 0 < N) (hm : 0 < m)
    (hw : ∀ t, V.w t ≤ 1) :
    ∃ (P : KernelData ε m) (_ : P.Response V (Mixed.first N hN)),
      P.α = α ∧ P.c = GraphKernel.greenConstant α ∧ P.χ = (fun _ => 1) ∧
        P.q = (fun y => (GraphLevel.signedDensity φ y : ℂ)) := by
  obtain ⟨Q,hq⟩ := GraphKernel.signed_profileJet H.profile m
  let P := H.data hm hq
  obtain ⟨A⟩ := P.response_exists V (Horizontal.first_sum N hN) hw
  exact ⟨P,A,rfl,rfl,rfl,rfl⟩

theorem Dynamics.witness (hm : 0 < m) (hn : n+1 ≤ m)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (hw : ∀ t, V.w t = 1) (d : Dynamics V hN h m s H r R C) :
    let w := wave V (first N hN) m s.regular r p
    ∃ (P : KernelData ε m) (A : P.Response V (Mixed.first N hN)) (e : Strip V (Mixed.first N hN) ε m),
      P.α = α ∧ P.c = GraphKernel.greenConstant α ∧ P.χ = (fun _ => 1) ∧
      P.q = (fun y => (GraphLevel.signedDensity φ y : ℂ)) ∧
      HasSum (omitted V (first N hN) m s H r) e ∧
      KernelData.Hermitian e ∧ Reflected 1 e ∧
      ‖e‖ ≤ errorCost R m C * (L^(-78:ℝ))^2 * (1/L^38)^(p-1) ∧
      Time.Follows h w (Time.scaledX hn (A.apply w - e)) := by
  obtain ⟨P,A,ha,hc,hχ,hq⟩ := response_witness H hN hm (V := V) (fun t => (hw t).le)
  obtain ⟨he,he₁,he₂,hb,hf⟩ := d.2 P A ha hc hχ hq
  exact ⟨P,A,_,ha,hc,hχ,hq,he,he₁,he₂,hb,hf n hn⟩

end GsqgSingular.Carrier.Lift
