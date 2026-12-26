/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierRecursion
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# The real periodic polynomial and its partial derivatives
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset GraphKernel Horizontal.VerticalJet
open scoped ComplexConjugate Real

def synth (Z : Coeff) (j : ℕ) (x y : ℝ) : ℂ :=
  ∑ k ∈ shell j, phase (k*x) * Z j k y

def polynomial (p : ℕ) (Z : Coeff) (r x y : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 p, (r:ℂ)^j * synth Z j x y

def displacement (p : ℕ) (Z : Coeff) (r : ℝ) (w : Point) : ℝ :=
  (polynomial p Z r w.1 w.2).re

def dx (Z : Coeff) : Coeff := fun j k y => Complex.I * (k:ℂ) * Z j k y

def dr (p : ℕ) (Z : Coeff) (r x y : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 p, ((j:ℂ) * (r:ℂ)^(j-1)) * synth Z j x y

variable {α ε ω μ r x y : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {p j : ℕ} {k : ℤ} {Z V : Coeff}

theorem sum_pairs {A : Type*} [AddCommMonoid A] (p : ℕ) (F : ℕ → ℤ → A) :
    ∑ a ∈ pairs p, F a.1 a.2 = ∑ j ∈ Icc 1 p, ∑ k ∈ harmonics j, F j k := by
  rw [pairs,sum_filter,sum_product]
  apply sum_congr rfl
  intro j hj
  simp only [← sum_filter]
  have he : (Icc (-(p:ℤ)) p).filter (fun k => k ∈ harmonics j) = harmonics j := by
    ext k
    rw [mem_filter,mem_Icc]
    have hp := (mem_Icc.mp hj).2
    simp only [mem_harmonics,mem_shell,abs_le,Int.ModEq]
    omega
  rw [he]

theorem sum_harmonics {A : Type*} [AddCommMonoid A] (j : ℕ)
    {F : ℤ → A} (hz : F 0 = 0) : ∑ k ∈ harmonics j, F k = ∑ k ∈ shell j, F k := by
  exact sum_subset (erase_subset _ _) (fun k hk he => by
    have : k = 0 := by_contra fun h => he (mem_harmonics.mpr ⟨h,hk⟩)
    exact (congrArg F this).trans hz)

theorem shell_neg_sum {A : Type*} [AddCommMonoid A] (j : ℕ) (F : ℤ → A) :
    ∑ k ∈ shell j, F (-k) = ∑ k ∈ shell j, F k := by
  refine sum_bij' (fun k _ => -k) (fun k _ => -k) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => shell_neg.mpr h
  · exact fun _ h => shell_neg.mpr h
  · exact fun k _ => neg_neg k
  · exact fun k _ => neg_neg k
  · exact fun _ _ => rfl

theorem polynomial_pairs (hz : ∀ j, Z j 0 = 0) (p : ℕ) (r x y : ℝ) :
    polynomial p Z r x y =
      ∑ a ∈ pairs p, (r:ℂ)^a.1 * (phase (a.2*x) * Z a.1 a.2 y) := by
  rw [sum_pairs p (fun j k => (r:ℂ)^j * (phase (k*x) * Z j k y)), polynomial]
  apply sum_congr rfl
  intro j _
  rw [synth,mul_sum,sum_harmonics j (F := fun k => (r:ℂ)^j * (phase (k*x) * Z j k y))
    (by simp [hz])]

theorem synth_add (Z V : Coeff) (j : ℕ) (x y : ℝ) :
    synth (Z+V) j x y = synth Z j x y + synth V j x y := by
  simp only [synth,Pi.add_apply,mul_add,sum_add_distrib]

theorem polynomial_add (p : ℕ) (Z V : Coeff) (r x y : ℝ) :
    polynomial p (Z+V) r x y = polynomial p Z r x y + polynomial p V r x y := by
  simp only [polynomial,synth_add,mul_add,sum_add_distrib]

theorem polynomial_periodic (p : ℕ) (Z : Coeff) (r y : ℝ) :
    Function.Periodic (fun x => polynomial p Z r x y) (2*π) := by
  intro x
  have he (k : ℤ) : phase (k*(x+2*π)) = phase (k*x) := by
    unfold phase
    rw [show ((↑((k:ℝ)*(x+2*π)) : ℂ)*Complex.I) =
      (↑((k:ℝ)*x):ℂ)*Complex.I + k*(2*π*Complex.I) by push_cast; ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  simp only [polynomial,synth,he]

theorem synth_conj (h : ∀ k t, Z j (-k) t = conj (Z j k t)) (x y : ℝ) :
    conj (synth Z j x y) = synth Z j x y := by
  rw [synth,map_sum]
  refine (sum_congr rfl (g := fun k => phase ((-k : ℤ)*x) * Z j (-k) y) ?_).trans
    (shell_neg_sum j (fun k => phase (k*x) * Z j k y))
  intro k _
  rw [Int.cast_neg,neg_mul,phase_neg,h,map_mul]

theorem polynomial_conj (h : ∀ j k t, Z j (-k) t = conj (Z j k t)) (p : ℕ) (r x y : ℝ) :
    conj (polynomial p Z r x y) = polynomial p Z r x y := by
  rw [polynomial,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_pow,Complex.conj_ofReal,synth_conj (h j)]

theorem real_of_conj {z : ℂ} (h : conj z = z) : (z.re:ℂ) = z := by
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem synth_regular (h : ∀ k, Regular ε (Z j k)) (x : ℝ) :
    Regular ε (synth Z j x) := by
  have he : synth Z j x = ∑ k ∈ shell j, phase (k*x) • Z j k := by
    funext t
    simp [synth,Finset.sum_apply]
  rw [he]
  exact Regular.sum fun k _ => (h k).smul _

theorem polynomial_regular (h : ∀ j k, Regular ε (Z j k)) (p : ℕ) (r x : ℝ) :
    Regular ε (polynomial p Z r x) := by
  have he : polynomial p Z r x = ∑ j ∈ Icc 1 p, (r:ℂ)^j • synth Z j x := by
    funext t
    simp [polynomial,Finset.sum_apply]
  rw [he]
  exact Regular.sum fun j _ => (synth_regular (h j) x).smul _

theorem synth_hasDerivAt (Z : Coeff) (j : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => synth Z j t y) (synth (dx Z) j x y) x := by
  unfold synth
  apply HasDerivAt.fun_sum
  intro k _
  have hd : HasDerivAt (fun t : ℝ => (k:ℝ)*t) (k:ℝ) x := by
    simpa using ((hasDerivAt_id' x).const_mul (k:ℝ))
  refine ((hd.ofReal_comp.mul_const Complex.I).cexp.mul_const (Z j k y)).congr_deriv ?_
  unfold dx phase
  push_cast
  ring

theorem polynomial_hasDerivAt_x (p : ℕ) (Z : Coeff) (r x y : ℝ) :
    HasDerivAt (fun t => polynomial p Z r t y) (polynomial p (dx Z) r x y) x := by
  unfold polynomial
  exact HasDerivAt.fun_sum fun j _ => (synth_hasDerivAt Z j x y).const_mul ((r:ℂ)^j)

theorem polynomial_hasDerivAt_r (p : ℕ) (Z : Coeff) (r x y : ℝ) :
    HasDerivAt (fun t => polynomial p Z t x y) (dr p Z r x y) r := by
  unfold polynomial dr
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast] using
    ((hasDerivAt_pow j r).ofReal_comp.mul_const (synth Z j x y))

theorem rate_dr (p : ℕ) (Z : Coeff) (r x y h : ℝ) :
    ((h*r:ℝ):ℂ) * dr p Z r x y =
      ∑ j ∈ Icc 1 p, (r:ℂ)^j * (((j*h:ℝ):ℂ) * synth Z j x y) := by
  rw [dr,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hp : (r:ℂ)^j = (r:ℂ) * (r:ℂ)^(j-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (mem_Icc.mp hj).1]
  rw [hp]
  push_cast
  ring

namespace Solution
variable (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (R : Resolves α ε ω μ φ)
    (hf : Band.SmoothWave ε φ (α-1) ω μ f)

include s

theorem first_wave (x : ℝ) (hy : y ∈ domain ε) :
    synth Z 1 x y = (firstWave f (x,y) : ℂ) := by
  have h : Z 1 0 = 0 := by
    rw [s.first,seed_out (by rw [harmonics_one]; simp)]
  rw [synth,← sum_harmonics 1 (F := fun k => phase (k*x) * Z 1 k y) (by simp [h]),
    harmonics_one,s.first,firstWave_eq]
  norm_num [seed,cut_inside hy]
  ring

include H R hf

theorem real (r x y : ℝ) :
    (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y :=
  real_of_conj (polynomial_conj (fun j => (s.symmetry H R hf j).1) _ _ _ _)

theorem odd (r x y : ℝ) :
    displacement p Z r (-x,-y) = -displacement p Z r (x,y) := by
  have he : polynomial p Z r (-x) (-y) = -conj (polynomial p Z r x y) := by
    simp only [polynomial,synth,map_sum,map_mul,map_pow,Complex.conj_ofReal,← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_neg,← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [mul_neg,phase_neg,(s.symmetry H R hf j).2,mul_neg]
  simp only [displacement,he,Complex.neg_re,Complex.conj_re]

end Solution
end GsqgSingular.Carrier
