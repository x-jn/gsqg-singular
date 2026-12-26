/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPotential
public import GsqgSingular.BandSmoothDefs
public import GsqgSingular.GraphKernelEigen

@[expose] public section

/-!
# Homological equations, symmetry and the normalized seed

The amplitude rate is ωμ. The frequency in the physical multiplier
is ωk with the sign of k retained. The graph eigenmode has positive
real part on the right-hand strip and enters with a minus sign.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal Horizontal.VerticalJet GraphKernel MeasureTheory
open scoped ComplexConjugate

/-- The pointwise equation at one order and one signed frequency. -/
def Equation (α ε ω μ : ℝ) (φ : ℝ → ℝ) (j : ℕ) (k : ℤ) (F f : ℝ → ℂ) : Prop :=
  ∀ y ∈ domain ε,
    ((j * (ω*μ) : ℝ) : ℂ) * f y = generator α φ (ω*k) f y +
      Complex.I * ((ω*k : ℝ) : ℂ) * F y

/-- Solvability of the concrete equations at nonlinear orders, including
the zero harmonic. This intermediate proposition is proved by lifting
the integral resolvent. -/
def Resolves (α ε ω μ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ k : ℤ, ∀ F : ℝ → ℂ, Regular ε F →
    ∃! f : ℝ → ℂ, Regular ε f ∧ Equation α ε ω μ φ j k F f

def seed (ε : ℝ) (f : ℝ → ℂ) (k : ℤ) : ℝ → ℂ :=
  if k = 1 then -cut ε f else if k = -1 then fun y => -conj (cut ε f y) else 0

variable {α ε ω μ : ℝ} {φ : ℝ → ℝ} {j : ℕ} {k : ℤ} {F f : ℝ → ℂ}

theorem generator_zero (α : ℝ) (φ : ℝ → ℝ) (κ y : ℝ) :
    generator α φ κ 0 y = 0 := by
  simpa using generator_smul α φ κ 0 0 y

theorem generator_reflect (α : ℝ) (φ : ℝ → ℝ) (κ : ℝ) (f : ℝ → ℂ) (y : ℝ) :
    generator α φ (-κ) (fun t => -f (-t)) y = -generator α φ κ f (-y) := by
  let P := GraphLevel.signedDensity φ
  have he : blockIntegral α (-κ) y (fun t => (P t:ℂ) * -f (-t)) =
      blockIntegral α κ (-y) (fun t => (P t:ℂ) * f t) := by
    rw [blockIntegral,blockIntegral,← integral_neg_eq_self
      (blockDensity α (-κ) y (fun t => (P t:ℂ) * -f (-t))) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [blockDensity,P,GraphLevel.signedDensity_odd,neg_neg,
      show -y-z = -(y- -z) by ring,abs_neg,Complex.ofReal_neg,neg_mul_neg]
  unfold P at he
  rw [generator,generator,frozen,frozen,he,Band.U_odd]
  push_cast
  ring

namespace Equation

theorem zero (α ε ω μ : ℝ) (φ : ℝ → ℝ) (j : ℕ) (k : ℤ) :
    Equation α ε ω μ φ j k 0 0 := by
  intro y _
  simp [generator_zero]

theorem mean (α ε ω μ : ℝ) (φ : ℝ → ℝ) (j : ℕ) (F : ℝ → ℂ) :
    Equation α ε ω μ φ j 0 F 0 := by
  intro y _
  simp [generator_zero]

theorem mean_unique (hω : 0 < ω) (hμ : 0 < μ) (hj : 0 < j)
    (hf : Regular ε f) (h : Equation α ε ω μ φ j 0 F f) : f = 0 := by
  apply hf.ext (Regular.zero ε)
  intro y hy
  have he : ((j * (ω*μ) : ℝ) : ℂ) * f y = 0 := by
    simpa [generator] using h y hy
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

theorem conjugate (h : Equation α ε ω μ φ j k F f) :
    Equation α ε ω μ φ j (-k) (fun y => conj (F y)) (fun y => conj (f y)) := by
  intro y hy
  rw [Int.cast_neg,mul_neg,generator_neg_conj]
  simpa only [map_mul,map_add,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_neg,neg_mul,mul_neg] using congrArg conj (h y hy)

theorem reflect (h : Equation α ε ω μ φ j k F f) :
    Equation α ε ω μ φ j (-k) (fun y => F (-y)) (fun y => -f (-y)) := by
  intro y hy
  rw [Int.cast_neg,mul_neg ω,generator_reflect,mul_neg,h (-y) (neg_mem_domain.mpr hy)]
  push_cast
  ring

theorem neg (h : Equation α ε ω μ φ j k F f) :
    Equation α ε ω μ φ j k (-F) (-f) := by
  intro y hy
  rw [Pi.neg_apply,Pi.neg_apply,← neg_one_smul ℂ f,generator_smul,mul_neg,
    h y hy]
  ring

end Equation

theorem seed_out (hk : k ∉ harmonics 1) : seed ε f k = 0 := by
  rw [harmonics_one] at hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  simp only [seed,ite_eq_right hk.1,ite_eq_right hk.2]

theorem seed_conj (ε : ℝ) (f : ℝ → ℂ) (k : ℤ) (y : ℝ) :
    seed ε f (-k) y = conj (seed ε f k y) := by
  by_cases h : k ∈ harmonics 1
  · rw [harmonics_one] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> norm_num [seed]
  · rw [seed_out (mt harmonics_neg.mp h),seed_out h]
    simp

namespace Region
variable (H : Region α ε ω φ)
  (hf : Band.SmoothWave ε φ (α-1) ω μ f)

include H hf

theorem seed_regular (k : ℤ) : Regular ε (seed ε f k) := by
  have he := Regular.of_cut H.small H.upper
    (fun m : ℕ => (show ContDiffOn ℝ m f (domain ε) from
      (hf.smooth.of_le (by simp)).contDiffOn))
  unfold seed
  split
  · exact he.neg
  split
  · exact (he.conjugate H.small H.upper).neg
  · exact Regular.zero _

omit H in
theorem seed_reflect (k : ℤ) (y : ℝ) : seed ε f k (-y) = -conj (seed ε f k y) := by
  have he : cut ε f (-y) = -conj (cut ε f y) := by
    by_cases hy : y ∈ domain ε
    · rw [cut_inside (neg_mem_domain.mpr hy), cut_inside hy,hf.symmetry _ hy]
    · simp only [cut_outside (mt neg_mem_domain.mp hy), cut_outside hy,map_zero,neg_zero]
  unfold seed
  split
  · simp [he]
  split <;> simp [he]

theorem seed_equation (k : ℤ) : Equation α ε ω μ φ 1 k 0 (seed ε f k) := by
  obtain ⟨v,w,_,hv,hw,he⟩ := harmonic_pair H.ha H.hb H.profile H.small H.upper
    H.scale (by decide : 0 < 1) hf.mode ((hf.smooth.of_le (by simp)).contDiffOn)
  have hv' := value_eq_cut hv
  have hw' : value 0 w = fun y => conj (cut ε f y) := by rw [hw,hv']
  by_cases hk : k ∈ harmonics 1
  · rw [harmonics_one] at hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · have h : Equation α ε ω μ φ 1 1 0 (value 0 v) := by
        intro y hy
        simpa using (he y hy).1.symm
      simpa [seed,hv'] using h.neg
    · have h : Equation α ε ω μ φ 1 (-1) 0 (value 0 w) := by
        intro y hy
        simpa using (he y hy).2.symm
      simpa [seed,hw',Pi.neg_def] using h.neg
  · rw [seed_out hk]
    exact Equation.zero α ε ω μ φ 1 k

end Region
end GsqgSingular.Carrier
