/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierBudget
public import GsqgSingular.PacketBudgetWave

@[expose] public section

/-!
# The primitive, including the zero Fourier mode

The nonzero modes of B gain a factor μ by the homological relation.
At the zero mode B is exactly the nonlinear potential coefficient.
Consequently the whole primitive obeys a quadratic bound after one
factor μ is restored, also at the first harmonic.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset Horizontal Horizontal.VerticalJet PacketBudget GraphKernel

variable {α ε ω μ Ω Q ρ B r : ℝ} {φ : ℝ → ℝ}
    {p j a m : ℕ} {k : ℤ} {Z : Coeff} {f : ℝ → ℂ} {D : coefficientData}

def potentialCost (p : ℕ) (Ω α Q : ℝ) (D : coefficientData) (m j : ℕ) (k : ℤ) :=
  componentMass p j k (productMass (kernelWeight p Ω α (m+1) Q) (D m))

def bundleCost (p : ℕ) (Ω α Q : ℝ) (D : coefficientData) (m j : ℕ) (k : ℤ) :=
  if k = 0 then max (potentialCost p Ω α Q D m j k) 0 else (j:ℝ) * max (D m (j,k)) 0

def primitiveCost (p : ℕ) (Ω α Q ρ : ℝ) (D : coefficientData) (a m j : ℕ) :=
  ∑ k ∈ shell j, spatial ρ a k * (2 * bundleCost p Ω α Q D m j k)

theorem bundleCost_nonneg (p : ℕ) (Ω α Q : ℝ) (D : coefficientData) (m j : ℕ) (k : ℤ) :
    0 ≤ bundleCost p Ω α Q D m j k := by
  unfold bundleCost
  split
  · exact le_max_right _ _
  · exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)

theorem primitiveCost_nonneg (p : ℕ) (Ω α Q ρ : ℝ) (D : coefficientData) (a m j : ℕ) :
    0 ≤ primitiveCost p Ω α Q ρ D a m j :=
  sum_nonneg fun _ _ => mul_nonneg (spatial_nonneg ..)
    (mul_nonneg (by norm_num) (bundleCost_nonneg ..))


theorem Controlled.potential (hc : Controlled p ε μ Z D)
    (H : Region α ε ω φ) (hω : ω ≤ Ω) (hμ : 0 < μ) (hu : μ ≤ 1)
    (hD : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (hZ : ∀ j k, Regular ε (Z j k))
    (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    (j : ℕ) (k : ℤ) :
    size ε m (form α ε ω φ p Z j k) ≤ potentialCost p Ω α Q D m j k * μ⁻¹^(j-2) := by
  have h₀ := size_mono H.small H.upper (H.form_regular (p := p) (j := j) (k := k)
    (fun i _ => hZ i)) (Nat.le_succ m)
  have h₁ := size_form H hω (Nat.succ_pos m) hq hZ p j k
  exact h₀.trans (h₁.trans (component_bound hμ hu
    (fun n _ v _ => kernelWeight_nonneg H.ha H.hb p (m+1)
      (hq.profile (Nat.zero_le _)).nonneg n v) (hD m)
    (fun z _ => (hZ z.1 z.2).size_nonneg H.small H.upper)
    (fun z hz _ => hc m z hz)).1)

/-- The uncorrected nonlinear potential through the chosen degree.
All means and both signs of the first harmonic are retained. -/
def nonlinearCost (p : ℕ) (Ω α Q ρ : ℝ) (D : coefficientData) (a m j : ℕ) :=
  ∑ k ∈ shell j, spatial ρ a k * max (potentialCost p Ω α Q D m j k) 0

theorem nonlinearCost_nonneg (p : ℕ) (Ω α Q ρ : ℝ) (D : coefficientData) (a m j : ℕ) :
    0 ≤ nonlinearCost p Ω α Q ρ D a m j :=
  sum_nonneg fun _ _ => mul_nonneg (spatial_nonneg ..) (le_max_right _ _)

namespace Controlled

variable (hc : Controlled p ε μ Z D) (H : Region α ε ω φ)
    (hω : ω ≤ Ω) (hμ : 0 < μ) (hu : μ ≤ 1)
    (hD : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z) (hZ : ∀ j k, Regular ε (Z j k))
    (hq : ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)

include hc H hω hμ hu hD hZ hq

theorem nonlinear_shell (ρ : ℝ) (a j : ℕ) :
    formNorm ε ρ a m (form α ε ω φ p Z) j ≤
      nonlinearCost p Ω α Q ρ D a m j * μ⁻¹^(j-2) := by
  rw [formNorm,nonlinearCost,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hc.potential H hω hμ hu hD hZ hq j k).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (spatial_nonneg ..)

theorem nonlinear_tail (ρ : ℝ) (a : ℕ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r ≤ μ) :
    finiteCost 2 p (B*r) (formNorm ε ρ a m (form α ε ω φ p Z)) ≤
      finiteCost 2 p B (nonlinearCost p Ω α Q ρ D a m) * r^2 := by
  have hh := finite_power_bound (d := 2) (p := p) (t := 0)
    (A := formNorm ε ρ a m (form α ε ω φ p Z)) hB hμ hr hr'
    (fun j _ => nonlinearCost_nonneg p Ω α Q ρ D a m j)
    (fun j _ => hc.nonlinear_shell H hω hμ hu hD hZ hq ρ a j)
  simpa only [pow_zero,mul_one] using hh

theorem nonlinear_radius (ρ : ℝ) (a : ℕ) (hr : 0 ≤ r) (hr' : r ≤ μ) :
    finiteCost 2 p r (formNorm ε ρ a m (form α ε ω φ p Z)) ≤
      finiteCost 2 p 1 (nonlinearCost p Ω α Q ρ D a m) * r^2 := by
  simpa only [one_mul] using hc.nonlinear_tail H hω hμ hu hD hZ hq ρ a
    (B := 1) zero_le_one hr hr'

end Controlled

namespace Solution

variable (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)

include s H

theorem bundle_mean (R : Resolves α ε ω μ φ) (j : ℕ) :
    bundle α ε ω φ p Z j 0 = form α ε ω φ p Z j 0 := by
  apply (s.bundle_regular H j 0).ext (s.potential H j 0)
  intro y hy
  rw [bundle,Pi.add_apply,Pi.add_apply,Pi.add_apply,H.line_eq (s.regular j 0) hy,
    s.mean H R j]
  simp [frozen,blockIntegral,blockDensity]


theorem bundle_frequency (hω : 0 < ω) (hj : j ∈ Icc 1 p) (k : ℤ) :
    ((j*μ:ℝ):ℂ) • Z j k =
      (Complex.I * (k:ℂ)) • bundle α ε ω φ p Z j k := by
  apply ((s.regular j k).smul _).ext ((s.bundle_regular H j k).smul _)
  intro y hy
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hω.ne')
  rw [←mul_assoc,←Complex.ofReal_mul,show ω*(j*μ) = j*(ω*μ) by ring]
  exact s.coefficient_identity H hj k hy

theorem frequency_size (hω : 0 < ω) (hμ : 0 < μ) (hj : j ∈ Icc 1 p)
    (k : ℤ) (m : ℕ) :
    (j:ℝ) * μ * size ε m (Z j k) =
      |(k:ℝ)| * size ε m (bundle α ε ω φ p Z j k) := by
  have h := congrArg (size ε m) (s.bundle_frequency H hω hj k)
  rw [size_smul H.small H.upper (s.regular j k),
    size_smul H.small H.upper (s.bundle_regular H j k),
    Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_mul,Complex.norm_I,one_mul,
    ← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

theorem primitive_size (hω : 0 < ω) (hμ : 0 < μ) (hj : 1 ≤ j) (k : ℤ) (m : ℕ) :
    μ * size ε m (prim α ε ω μ φ p Z j k) ≤ size ε m (bundle α ε ω φ p Z j k) := by
  rw [prim,ite_eq_right (by omega : j ≠ 0),
    size_smul H.small H.upper (s.bundle_regular H j k),Complex.norm_real]
  have hb := (s.bundle_regular H j k).size_nonneg (m := m) H.small H.upper
  simpa only [norm_smul,Real.norm_of_nonneg hb] using
    primitive_bound hω hμ hj (size ε m (bundle α ε ω φ p Z j k))


variable (R : Resolves α ε ω μ φ) (hω : 0 < ω) (hω' : ω ≤ Ω)
    (hμ : 0 < μ) (hu : μ ≤ 1)
    (hD : ∀ b, ∀ z ∈ pairs p, 0 ≤ D b z)
    (hc : Controlled p ε μ Z D)
    (hq : ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)

include R hω hω' hμ hu hD hc hq

theorem bundle_bound (hj : j ∈ Icc 2 p) (hk : k ∈ shell j) :
    size ε m (bundle α ε ω φ p Z j k) ≤ bundleCost p Ω α Q D m j k * μ⁻¹^(j-2) := by
  rw [bundleCost]
  by_cases h : k = 0
  · subst k
    rw [s.bundle_mean H R,ite_eq_left rfl]
    exact (hc.potential H hω' hμ hu hD s.regular hq j 0).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [ite_eq_right h]
  have hj₂ := (mem_Icc.mp hj).1
  have hj₁ : j ∈ Icc 1 p := mem_Icc.mpr ⟨by omega,(mem_Icc.mp hj).2⟩
  have hz : (j,k) ∈ pairs p := mem_pairs.mpr
    ⟨(mem_Icc.mp hj₁).1,(mem_Icc.mp hj₁).2,mem_harmonics.mpr ⟨h,hk⟩⟩
  have h₁ : 1 ≤ |(k:ℝ)| := by
    have h' : 0 < |k| := abs_pos.mpr h
    exact_mod_cast (by omega : 1 ≤ |k|)
  have h₂ := (hc.split H.small H.upper s.regular hμ hu hD m _ hz).1
  have h₃ := (s.bundle_regular H j k).size_nonneg (m := m) H.small H.upper
  refine (le_mul_of_one_le_left h₃ h₁).trans ?_
  rw [←s.frequency_size H hω hμ hj₁ k m]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (j:ℝ) * μ)).trans ?_
  change (j:ℝ) * μ * (D m (j,k) * μ⁻¹^(j-1)) ≤ _
  rw [show j-1 = (j-2)+1 by omega,pow_succ]
  have ht : (j:ℝ)*μ * (D m (j,k) * (μ⁻¹^(j-2)*μ⁻¹)) =
      (j:ℝ) * D m (j,k) * μ⁻¹^(j-2) := by
    calc
      _ = (j:ℝ) * D m (j,k) * μ⁻¹^(j-2) * (μ * μ⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hμ.ne', mul_one]
  rw [ht]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (Nat.cast_nonneg j)) (by positivity)

theorem primitive_shell (ρ : ℝ) (a : ℕ) (hj : j ∈ Icc 2 p) :
    formNorm ε ρ a m (bundle α ε ω φ p Z) j +
      μ * formNorm ε ρ a m (prim α ε ω μ φ p Z) j ≤
      primitiveCost p Ω α Q ρ D a m j * μ⁻¹^(j-2) := by
  have hj₁ : 1 ≤ j := Nat.le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hj).1
  rw [formNorm,formNorm,mul_sum,← sum_add_distrib,primitiveCost,sum_mul]
  refine sum_le_sum fun k hk => ?_
  have h₁ := s.bundle_bound H R hω hω' hμ hu hD hc hq hj hk
  have h₂ := (s.primitive_size H hω hμ hj₁ k m).trans h₁
  rw [mul_left_comm μ,←mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (spatial_nonneg _ _ _)).trans_eq (by ring)


/-- In particular, no μ⁻²r³ correction is needed for the potential or its
rescaled primitive. All constants on the right are uniform in μ and ω. -/
theorem primitive_tail (ρ : ℝ) (a : ℕ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r ≤ μ) :
    finiteCost 2 p (B*r) (fun j => formNorm ε ρ a m (bundle α ε ω φ p Z) j +
      μ * formNorm ε ρ a m (prim α ε ω μ φ p Z) j) ≤
      finiteCost 2 p B (primitiveCost p Ω α Q ρ D a m) * r^2 := by
  have hh := finite_power_bound (d := 2) (p := p) (t := 0) (A := fun j =>
      formNorm ε ρ a m (bundle α ε ω φ p Z) j + μ * formNorm ε ρ a m (prim α ε ω μ φ p Z) j)
    hB hμ hr hr' (fun j _ => primitiveCost_nonneg p Ω α Q ρ D a m j)
    (fun _ hj => s.primitive_shell H R hω hω' hμ hu hD hc hq ρ a hj)
  simpa only [pow_zero,mul_one] using hh

end Solution
end GsqgSingular.Carrier
