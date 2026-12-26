/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierSynthesis

@[expose] public section

/-!
# Exact polynomial identity and the primitive retaining its mean

The finite right-hand side combines the singleton and nonlinear
contributions through the prescribed amplitude order.
-/

noncomputable section
namespace GsqgSingular.Carrier
open GraphKernel Horizontal Horizontal.VerticalJet Finset
open scoped ComplexConjugate

def singleton (j : ℕ) (k : ℤ) : Word 1 := fun _ => (j,k)

/-- The uncut first-order graph potential at every amplitude degree. -/
def line (α ε ω : ℝ) (φ : ℝ → ℝ) (Z : Coeff) : Coeff :=
  fun j k => term α ε ω φ Z (singleton j k)

/-- B_j on the integer harmonics. -/
def bundle (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) : Coeff :=
  line α ε ω φ Z + form α ε ω φ p Z

/-- P_j on the integer harmonics. The degree-zero coefficient
is set to zero and no zero-frequency projection is made. -/
def prim (α ε ω μ : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) : Coeff :=
  fun j k => if j = 0 then 0 else
    ((ω / (j * (ω*μ)) : ℝ):ℂ) • bundle α ε ω φ p Z j k

variable {α ε ω μ y : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {p j : ℕ} {k : ℤ} {Z : Coeff}

theorem Region.line_eq (H : Region α ε ω φ) (hZ : Regular ε (Z j k)) (hy : y ∈ domain ε) :
    line α ε ω φ Z j k y = frozen α φ (ω*k) (Z j k) y := by
  obtain ⟨u,hu⟩ := hZ 0
  have hm : Measurable (Z j k) := hu ▸ value_measurable 0 u
  have hb : ∀ t, ‖Z j k t‖ ≤ ‖component (domain ε) 0 0 u‖ := by
    rw [← hu]
    exact value_le 0 u
  rw [line,term,cut_inside hy]
  exact (linear_multiplier H.ha H.hb H.profile H.upper hy ω
    (fun _ : Fin 1 => (k:ℝ)) (fun _ => Z j k) hm hb).2

namespace Solution
variable (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)

include s H

theorem line_regular (j : ℕ) (k : ℤ) : Regular ε (line α ε ω φ Z j k) :=
  H.term_regular (v := singleton j k) (by decide) fun _ => s.regular j k

theorem bundle_regular (j : ℕ) (k : ℤ) : Regular ε (bundle α ε ω φ p Z j k) :=
  (s.line_regular H j k).add (s.potential H j k)

theorem prim_regular (j : ℕ) (k : ℤ) : Regular ε (prim α ε ω μ φ p Z j k) := by
  unfold prim
  split
  · exact Regular.zero _
  · exact (s.bundle_regular H j k).smul _

theorem coefficient_identity (hj : j ∈ Icc 1 p) (k : ℤ) (hy : y ∈ domain ε) :
    ((j * (ω*μ) : ℝ):ℂ) * Z j k y = (ω:ℂ) * dx (bundle α ε ω φ p Z) j k y := by
  rw [s.equation _ hj k y hy, generator,dx,bundle,Pi.add_apply,Pi.add_apply,Pi.add_apply,
    H.line_eq (s.regular j k) hy]
  push_cast
  ring

theorem synth_identity (hj : j ∈ Icc 1 p) (x : ℝ) (hy : y ∈ domain ε) :
    ((j * (ω*μ) : ℝ):ℂ) * synth Z j x y =
      (ω:ℂ) * synth (dx (bundle α ε ω φ p Z)) j x y := by
  rw [synth,synth,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_left_comm,s.coefficient_identity H hj k hy,mul_left_comm]

theorem polynomial_identity (r x : ℝ) (hy : y ∈ domain ε) :
    ((ω*μ*r:ℝ):ℂ) * dr p Z r x y =
      (ω:ℂ) * polynomial p (dx (bundle α ε ω φ p Z)) r x y := by
  rw [rate_dr,polynomial,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [s.synth_identity H hj x hy,mul_left_comm]

/-- The finite identity at every real amplitude, also at zero.
No formal differentiation operator is left in the statement. -/
theorem truncated (r x : ℝ) (hy : y ∈ domain ε) :
    ω*μ*r * deriv (fun t => displacement p Z t (x,y)) r =
      ω * deriv (fun t => displacement p (bundle α ε ω φ p Z) r (t,y)) x := by
  have h₁ : HasDerivAt (fun t => displacement p Z t (x,y)) (dr p Z r x y).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_r _ _ _ _ _)
  have h₂ : HasDerivAt (fun t => displacement p (bundle α ε ω φ p Z) r (t,y))
      (polynomial p (dx (bundle α ε ω φ p Z)) r x y).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_x _ _ _ _ _)
  rw [h₁.deriv,h₂.deriv]
  simpa only [Complex.re_ofReal_mul] using congrArg Complex.re (s.polynomial_identity H r x hy)

theorem primitive_derivative (hω : 0 < ω) (hμ : 0 < μ) (hj : j ∈ Icc 1 p)
    (x : ℝ) (hy : y ∈ domain ε) :
    HasDerivAt (fun t => synth (prim α ε ω μ φ p Z) j t y) (synth Z j x y) x := by
  refine (synth_hasDerivAt _ _ _ _).congr_deriv ?_
  rw [synth,synth]
  apply sum_congr rfl
  intro k _
  congr 1
  have hj' : 0 < j := (mem_Icc.mp hj).1
  rw [dx,prim,ite_eq_right hj'.ne',Pi.smul_apply,smul_eq_mul]
  have h := s.coefficient_identity H hj k hy
  rw [dx] at h
  have hn : ((j * (ω*μ) : ℝ):ℂ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [h,Complex.ofReal_div]
  field_simp

end Solution

theorem primitive_rate (hω : 0 < ω) (hμ : 0 < μ) (hj : 0 < j) (k : ℤ) (y : ℝ) :
    ((j * (ω*μ):ℝ):ℂ) * prim α ε ω μ φ p Z j k y =
      (ω:ℂ) * bundle α ε ω φ p Z j k y := by
  rw [prim,ite_eq_right hj.ne',Pi.smul_apply,smul_eq_mul,Complex.ofReal_div]
  have hn : ((j * (ω*μ) : ℝ):ℂ) ≠ 0 := by positivity
  field_simp

end GsqgSingular.Carrier
