/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripResponse
public import GsqgSingular.CarrierStripScale
public import GsqgSingular.CarrierStripPrimitiveNorm
public import GsqgSingular.CarrierPrimitive

@[expose] public section

/-!
# Uniform costs for the moving background

These bounds are simultaneous for the displacement, the potential,
its primitive, the frozen linear part and the truncated nonlinear part.
The frozen linear term has no loss of L².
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
set_option maxHeartbeats 1300000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ Ω ρ L Q C : ℝ} {m p : ℕ} {ν : Measure ℝ} {V : Weights T}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {D : coefficientData} {r : C(T, ℝ)}

def charge (p : ℕ) (α Ω Q ρ : ℝ) (D : coefficientData) (m : ℕ) :=
  (1+1:ℝ)^m * finiteCost 2 p 1 (primitiveCost p Ω α Q ρ D m m)

def nonlinearCharge (p : ℕ) (α Ω Q ρ : ℝ) (D : coefficientData) (m : ℕ) :=
  (1+1:ℝ)^m * finiteCost 2 p 1 (nonlinearCost p Ω α Q ρ D m m)

theorem charge_nonneg (p : ℕ) (α Ω Q ρ : ℝ) (D : coefficientData) (m : ℕ) :
    0 ≤ charge p α Ω Q ρ D m :=
  mul_nonneg (by positivity) (finiteCost_nonneg zero_le_one (fun _ _ => primitiveCost_nonneg ..))

theorem nonlinearCharge_nonneg (p : ℕ) (α Ω Q ρ : ℝ) (D : coefficientData) (m : ℕ) :
    0 ≤ nonlinearCharge p α Ω Q ρ D m :=
  mul_nonneg (by positivity) (finiteCost_nonneg zero_le_one (fun _ _ => nonlinearCost_nonneg ..))

theorem norm_nonlinear (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (hp : 1 ≤ p)
    (hV : ∀ t, V.ω t ≤ 1) (hρ : ∀ t, V.ρ t ≤ ρ)
    (hμ : 0 < μ) (hw : ∀ t, |r t|^2 ≤ V.w t) (hr : ∀ t, |r t| ≤ μ)
    (hc : finiteCost 2 p (1*μ) (formNorm ε ρ m m (form α ε ω φ p Z)) ≤ C * μ^2) :
    ‖wave V hν m (s.potential H) r p‖ ≤ (1+1)^m * C := by
  have hx := norm_tail_sum hν m (s.potential H) H.small H.upper hV zero_le_one hρ hp
    (B := 1) le_rfl (by positivity) hμ.le (quadratic_envelope hμ hr hw)
  rw [potential_one V hν m s H r,sub_zero] at hx
  refine hx.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_)
  rw [mul_assoc,mul_left_comm ((μ^2)⁻¹),inv_mul_cancel₀ (by positivity),mul_one]


theorem norm_potentials (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω μ φ) (hp : 1 ≤ p)
    (hω : 0 < ω) (hΩ : ω ≤ Ω) (hμ : 0 < μ) (hu : μ ≤ 1)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hc : Controlled p ε μ Z D)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    (hV : ∀ t, V.ω t ≤ 1) (hρ : ∀ t, V.ρ t ≤ ρ)
    (hw : ∀ t, |r t|^2 ≤ V.w t) (hr : ∀ t, |r t| ≤ μ) :
    ‖tail V hν m (s.bundle_regular H) r p‖ +
        μ * ‖tail V hν m (s.prim_regular H) r p‖ ≤ charge p α Ω Q ρ D m ∧
      ‖wave V hν m (s.potential H) r p‖ ≤ nonlinearCharge p α Ω Q ρ D m ∧
      ‖tail V hν m (s.line_regular H) r p‖ ≤
        charge p α Ω Q ρ D m + nonlinearCharge p α Ω Q ρ D m := by
  have h₁ := s.primitive_tail H res hω hΩ hμ hu hd hc hq ρ m (B := 1) zero_le_one hμ.le le_rfl
  have h₂ := hc.nonlinear_tail H hΩ hμ hu hd s.regular hq ρ m (B := 1)
    zero_le_one hμ.le le_rfl
  have hB := norm_tail_pair hν m (s.bundle_regular H) (s.prim_regular H)
    H.small H.upper hp hV zero_le_one hρ hμ hw hr h₁
  have hF := norm_nonlinear hν m s H hp hV hρ hμ hw hr h₂
  refine ⟨hB,hF,?_⟩
  have he := bundle_tail V hν m s H r
  rw [eq_sub_iff_add_eq.mpr he.symm]
  refine (norm_sub_le ..).trans (add_le_add ?_ hF)
  exact (le_add_of_nonneg_right (mul_nonneg hμ.le (norm_nonneg _))).trans hB

theorem late_bounds (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω (L^(-40:ℝ)) φ) (hp : 1 ≤ p)
    (hω : 0 < ω) (hΩ : ω ≤ Ω) (hL : 1 ≤ L)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hc : Entries p ε (L^(-40:ℝ)) Z D)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    (hV : ∀ t, V.ω t ≤ 1) (hρ : ∀ t, V.ρ t ≤ ρ)
    (hw : ∀ t, |r t|^2 ≤ V.w t) (hr : ∀ t, |r t| ≤ L^(-78:ℝ)) :
    ‖tail V hν m s.regular r p‖ ≤ tailCost 1 ρ p D m * L^2 ∧
      ‖tail V hν m (s.bundle_regular H) r p‖ +
          L^(-40:ℝ) * ‖tail V hν m (s.prim_regular H) r p‖ ≤ charge p α Ω Q ρ D m ∧
      ‖wave V hν m (s.potential H) r p‖ ≤ nonlinearCharge p α Ω Q ρ D m ∧
      ‖tail V hν m (s.line_regular H) r p‖ ≤
        charge p α Ω Q ρ D m + nonlinearCharge p α Ω Q ρ D m := by
  obtain ⟨hμ,_,hm,_⟩ := scale_budget hL
  have hu : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  exact ⟨quadratic_at_scale hν m s H res hp hd hc hV zero_le_one hρ hL hw hr,
    norm_potentials hν m s H res hp hω hΩ hμ hu hd hc hq hV hρ hw
      (fun t => (hr t).trans hm)⟩

end GsqgSingular.Carrier.Lift
