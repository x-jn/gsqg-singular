/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrimitive

@[expose] public section

/-!
# Coefficientwise time suprema for the localization primitive

The two suprema are taken separately, before summing over either
amplitude degree or Fourier frequency. The means are included.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset PacketBudget

variable {T : Type*} [Nonempty T] {r : T → ℝ}
    {α ε ω μ Ω Q ρ B : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {p m j : ℕ} {k : ℤ} {Z : Coeff} {D : coefficientData}

def peak (r : T → ℝ) (j : ℕ) (X : ℝ) := ⨆ t, (r t)^j * X / (r t)^2

def primitiveWindow (ε μ ρ : ℝ) (a m : ℕ) (r : T → ℝ) (F P : Coeff) (j : ℕ) :=
  ∑ k ∈ shell j, spatial ρ a k * (peak r j (size ε m (F j k)) +
    μ * peak r j (size ε m (P j k)))

theorem quadratic_peak {X C : ℝ} (hr : ∀ t, 0 < r t) (hu : ∀ t, r t ≤ μ)
    (hC : 0 ≤ C) (hj : 2 ≤ j) (hX : X ≤ C * μ⁻¹^(j-2)) :
    BddAbove (Set.range fun t => (r t)^j * X / (r t)^2) ∧ peak r j X ≤ C := by
  have h (t : T) : (r t)^j * X / (r t)^2 ≤ C := by
    have ht := hr t
    have hμ := ht.trans_le (hu t)
    rw [div_le_iff₀ (pow_pos ht _)]
    refine (mul_le_mul_of_nonneg_left hX (pow_nonneg ht.le j)).trans ?_
    have h₁ : r t * μ⁻¹ ≤ 1 := by rw [←div_eq_mul_inv]; exact (div_le_one hμ).mpr (hu t)
    have h₂ : (r t)^j = (r t)^2 * (r t)^(j-2) := by
      rw [←pow_add,Nat.add_sub_of_le hj]
    calc
      _ = C * (r t)^2 * (r t * μ⁻¹)^(j-2) := by rw [h₂,mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h₁)
  refine ⟨⟨C,?_⟩,ciSup_le h⟩
  rintro _ ⟨t,rfl⟩
  exact h t


namespace Solution

variable (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (R : Resolves α ε ω μ φ) (hω : 0 < ω) (hω' : ω ≤ Ω) (hμ : 0 < μ) (hu : μ ≤ 1)
    (hD : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (hc : Controlled p ε μ Z D)
    (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    (hr : ∀ t, 0 < r t) (hr' : ∀ t, r t ≤ μ)

include s H R hω hω' hμ hu hD hc hq hr hr'

theorem primitive_peaks (hj : j ∈ Icc 2 p) (hk : k ∈ shell j) :
    let X := size ε m (bundle α ε ω φ p Z j k)
    let Y := size ε m (prim α ε ω μ φ p Z j k)
    BddAbove (Set.range fun t => (r t)^j * X / (r t)^2) ∧
    BddAbove (Set.range fun t => (r t)^j * Y / (r t)^2) ∧
    peak r j X + μ * peak r j Y ≤ 2 * bundleCost p Ω α Q D m j k := by
  intro X Y
  let C := bundleCost p Ω α Q D m j k
  have hC : 0 ≤ C := bundleCost_nonneg ..
  have hj' := (mem_Icc.mp hj).1
  have h₁ := s.bundle_bound H R hω hω' hμ hu hD hc hq hj hk
  have h₂ : Y ≤ (C/μ) * μ⁻¹^(j-2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hμ]
    exact (s.primitive_size H hω hμ (by omega : 1 ≤ j) k m).trans h₁
  obtain ⟨hb,hx⟩ := quadratic_peak hr hr' hC hj' h₁
  obtain ⟨hb',hy⟩ := quadratic_peak hr hr' (div_nonneg hC hμ.le) hj' h₂
  rw [le_div_iff₀' hμ] at hy
  exact ⟨hb,hb',(add_le_add hx hy).trans_eq (two_mul C).symm⟩


theorem primitive_window (hB : 0 ≤ B) (ρ : ℝ) (a : ℕ) :
    finiteCost 2 p B (primitiveWindow ε μ ρ a m r
      (bundle α ε ω φ p Z) (prim α ε ω μ φ p Z)) ≤
      finiteCost 2 p B (primitiveCost p Ω α Q ρ D a m) := by
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
    (by positivity : 0 ≤ (1+(j:ℝ)) * B^j)
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (s.primitive_peaks H R hω hω' hμ hu hD hc hq hr hr' hj hk).2.2
    (spatial_nonneg _ _ _)

end Solution
end GsqgSingular.Carrier
