/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrimitive
public import GsqgSingular.CarrierTraceMixed

@[expose] public section

/-!
# Initial traces of the wave and of the localized primitive derivative

We work with 0 ≤ r ≤ μ. The scale r ≤ L⁻⁷⁸ used at the first and
moving initial times is included. The constants do not depend on the
cutoff when its derivatives through order m+1 have a common bound.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset Horizontal Horizontal.VerticalJet PacketBudget
open scoped ContDiff

variable {α ε l μ Ω T Q r : ℝ} {φ η : ℝ → ℝ} {f : ℝ → ℂ} {Z : Coeff}
    {p j a b m : ℕ} {k : ℤ} {D : coefficientData}

/-- The physical derivative of the sum of the localized primitives,
retaining their means before multiplying by the cutoff. -/
def localizedDerivative (p : ℕ) (V : Coeff) (η : ℝ → ℝ) (r : ℝ) (z : Point) : ℝ :=
  deriv (fun x => (∑ j ∈ Icc 2 p, (r:ℂ)^j * (η x : ℂ)^j * synth V j x z.2).re) z.1

theorem localized_eq (hη : ContDiff ℝ ∞ η) (p : ℕ) (V : Coeff) (r : ℝ) :
    localizedDerivative p V η r = traceValue 2 p 1 V η r := by
  funext z
  have he (x : ℝ) :
      (∑ j ∈ Icc 2 p, (r:ℂ)^j * (η x : ℂ)^j * synth V j x z.2).re =
        traceValue 2 p 0 V η r (x,z.2) := by
    unfold traceValue
    congr 1
    simp only [horizontal,synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      localizedMode,iteratedDeriv_zero,mul_sum,mul_assoc]
  simp only [localizedDerivative,he]
  exact (trace_derivative hη 2 p 0 V r z.1 z.2).deriv

theorem displacement_eq (p : ℕ) (Z : Coeff) (r : ℝ) :
    displacement p Z r = traceValue 1 p 0 Z (fun _ => 1) r := by
  funext z
  simp only [displacement,polynomial,traceValue,horizontal,synth,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,localizedMode,iteratedDeriv_zero,
    Complex.ofReal_one,one_pow,one_mul,mul_sum,mul_assoc]


theorem linearized_power {C X : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) (hr' : r ≤ μ)
    (hj : 1 ≤ j) (hC : 0 ≤ C) (hX : X ≤ C * μ⁻¹^(j-1)) :
    r^j * X ≤ C * r := by
  have h₁ : r*μ⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hμ).mpr hr'
  have h₂ : r^j = r * r^(j-1) := by rw [←pow_succ',Nat.sub_add_cancel hj]
  refine (mul_le_mul_of_nonneg_left hX (pow_nonneg hr j)).trans ?_
  calc
    _ = C * r * (r*μ⁻¹)^(j-1) := by rw [h₂,mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h₁)

def traceEnvelope (D : coefficientData) (m j : ℕ) (k : ℤ) := max (D m (j,k)) 0

def waveTraceCost (p m : ℕ) (D : coefficientData) := traceCost 1 p m 1 (traceEnvelope D m)

def primitiveTraceCost (p m : ℕ) (Ω α Q T : ℝ) (D : coefficientData) :=
  traceCost 2 p (m+1) T (bundleCost p Ω α Q D m)

namespace Solution

variable (s : Solution α ε l μ φ f p Z) (H : Region α ε l φ)
    (R : Resolves α ε l μ φ) (hl : 0 < l) (hl' : l ≤ Ω)
    (hμ : 0 < μ) (hu : μ ≤ 1) (hD : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z)
    (hc : Controlled p ε μ Z D) (hr : 0 ≤ r) (hr' : r ≤ μ)

include s H R hμ hu hD hc hr hr'


theorem displacement_mode (m : ℕ) (hj : j ∈ Icc 1 p) (hk : k ∈ shell j) :
    r^j * size ε m (Z j k) ≤ traceEnvelope D m j k * r := by
  refine linearized_power hμ hr hr' (mem_Icc.mp hj).1 (le_max_right _ _) ?_
  by_cases h : k = 0
  · rw [h,s.mean H R j,size_zero H.small H.upper]
    exact mul_nonneg (le_max_right _ _) (by positivity)
  have hz : (j,k) ∈ pairs p := mem_pairs.mpr
    ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,mem_harmonics.mpr ⟨h,hk⟩⟩
  exact (hc.split H.small H.upper s.regular hμ hu hD m _ hz).1.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem displacement_trace (m : ℕ) :
    ContDiffOn ℝ m (displacement p Z r) (Set.univ ×ˢ domain ε) ∧
    ∀ a b : ℕ, a+b ≤ m → ∀ x, ∀ y ∈ domain ε,
      ‖mixed ε a b (displacement p Z r) x y‖ ≤ waveTraceCost p m D * r := by
  rw [displacement_eq]
  refine ⟨trace_smooth s.regular H.small H.upper contDiff_const _ _ _ _ _,?_⟩
  intro a b hab x y hy
  exact mixed_trace s.regular H.small H.upper (Cutoff.one m) (by omega)
    (by omega : b ≤ m) hr (fun _ hj _ hk =>
      s.displacement_mode H R hμ hu hD hc hr hr' m hj hk) x hy

variable (hq : GraphKernel.ProfileJet ε (m+1)
    (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
include hl hl' hq


theorem primitive_mode (hj : j ∈ Icc 2 p) (hk : k ∈ shell j) :
    r^j * size ε m (prim α ε l μ φ p Z j k) ≤ bundleCost p Ω α Q D m j k * r := by
  have hj' := (mem_Icc.mp hj).1
  have hj₁ : 1 ≤ j := by omega
  refine linearized_power hμ hr hr' hj₁ (bundleCost_nonneg ..) ?_
  have hh := (s.primitive_size H hl hμ hj₁ k m).trans (s.bundle_bound H R hl hl'
    hμ hu hD hc hq hj hk)
  apply le_of_mul_le_mul_left _ hμ
  refine hh.trans_eq ?_
  rw [show j-1=(j-2)+1 by omega,pow_succ]
  calc
    _ = bundleCost p Ω α Q D m j k * μ⁻¹^(j-2) * (μ * μ⁻¹) := by
      rw [mul_inv_cancel₀ hμ.ne',mul_one]
    _ = _ := by ring

theorem primitive_trace (hη : Cutoff η (m+1) T) :
    let F := localizedDerivative p (prim α ε l μ φ p Z) η r
    ContDiffOn ℝ m F (Set.univ ×ˢ domain ε) ∧
    ∀ a b : ℕ, a+b ≤ m → ∀ x, ∀ y ∈ domain ε,
      ‖mixed ε a b F x y‖ ≤ primitiveTraceCost p m Ω α Q T D * r := by
  dsimp only
  rw [localized_eq hη.1]
  refine ⟨trace_smooth (s.prim_regular H) H.small H.upper hη.1 _ _ _ _ _,?_⟩
  intro a b hab x y hy
  exact mixed_trace (s.prim_regular H) H.small H.upper hη (by omega)
    (by omega : b ≤ m) hr (fun _ hj _ hk =>
      s.primitive_mode H R hl hl' hμ hu hD hc hr hr' hq hj hk) x hy

end Solution
end GsqgSingular.Carrier
