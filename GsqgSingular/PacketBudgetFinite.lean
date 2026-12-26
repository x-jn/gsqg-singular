/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetAllOrders
public import GsqgSingular.GraphKernelSynthesis

@[expose] public section

/-!
# Extracting a mask from a finite physical graph

Freezing the window at the observation point reproduces the extracted
power on every ordered word. A finite input family permits summation
over each arity by the multinomial identity without a multiplicity
factor. The resulting densities are the actual primitive Taylor terms.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory Finset
open GraphKernel (Tuple strip)

variable {I : Type*} [Fintype I] {m : ℕ} {G : Grid} {C : ℤ → ℂ}

def jumpSum (T : Tuple I m) (η : ℝ → ℂ) (j : I → ℕ) (x y : ℝ) (z : Point) :=
  ∑ i, (slot η (j i) (T.k i) (T.u i) x y -
    slot η (j i) (T.k i) (T.u i) (x-T.ω*z.1) (y-z.2))

def realJump (T : Tuple I m) (η : ℝ → ℂ) (j : I → ℕ) (x y : ℝ) (z : Point) :=
  (jumpSum T η j x y z).re

def realTable (T : Tuple I m) (j : I → ℕ) : Prop :=
  ∀ (b x y : ℝ), (∑ i, slot (fun _ => (b:ℂ)) (j i) (T.k i) (T.u i) x y).im = 0

theorem jump_real (T : Tuple I m) (j : I → ℕ) (h : realTable T j)
    {η : ℝ → ℂ} (hη : ∀ s, (η s).im = 0) (x y : ℝ) (z : Point) :
    (realJump T η j x y z : ℂ) = jumpSum T η j x y z := by
  have he (s : ℝ) : ((η s).re : ℂ) = η s := by
    exact Complex.ext rfl (by rw [Complex.ofReal_im,hη])
  have hi (s t : ℝ) : (∑ i, slot η (j i) (T.k i) (T.u i) s t).im = 0 := by
    simpa only [slot,he] using h (η s).re s t
  have hj : (jumpSum T η j x y z).im = 0 := by
    rw [jumpSum,sum_sub_distrib,Complex.sub_im,hi,hi,sub_zero]
  exact Complex.ext rfl (by rw [Complex.ofReal_im,hj])

theorem degree_density (T : Tuple I m) (j : I → ℕ) (h : realTable T j)
    {η : ℝ → ℂ} (hη : ∀ s, (η s).im = 0) (x y : ℝ) (n : ℕ) (z : Point) :
    GraphKernel.term T.α T.c T.χ T.q y (realJump T η j x y) n z =
      ∑ v : Fin (n+1) → I, maskedDensity (restrictModes T v) η (j ∘ v) x y z := by
  rw [GraphKernel.term,jump_real T j h hη,jumpSum,Fintype.sum_pow,mul_sum]
  exact sum_congr rfl fun v _ => by
    simp only [maskedDensity,restrictModes,Function.comp_apply,Fintype.card_fin,Nat.add_sub_cancel]

variable [DecidableEq I] [Nonempty I]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem frozen_input (T : Tuple I m) (j : I → ℕ) (b : ℂ)
    (x y : ℝ) (z : Point) (i : I) :
    slot (fun _ => b) (j i) (T.k i) (T.u i) x y -
      slot (fun _ => b) (j i) (T.k i) (T.u i) (x-T.ω*z.1) (y-z.2) =
      b^(j i) * (GraphKernel.phase (T.k i*x) *
        GraphKernel.delta T.ω (T.k i) y (value 0 (T.u i)) z) := by
  rw [← GraphKernel.phased_eq T.ω x y 0 (fun _ => T.u i) (T.k i) z]
  unfold slot GraphKernel.phased
  ring

theorem frozen_integral (T : Tuple I m) (j : I → ℕ) (b : ℂ) (x : ℝ) (y : domain T.ε) :
    let D := maskedDensity T (fun _ => b) j x y
    Integrable D strip ∧
    (∫ z, D z ∂strip) = (GraphKernel.phase ((∑ i, T.k i)*x) * b^(∑ i, j i)) *
      coordCLM (domain T.ε) m 0 y T.output := by
  intro D
  let F := GraphKernel.modeDensity T.α T.c T.χ T.q T.ω T.k (fun i => value 0 (T.u i)) y
  have hF : Integrable F strip := by
    have hi := T.integrable (j := 0) (by simp) y.property
    rw [Pi.zero_apply,iteratedDeriv_zero] at hi
    exact hi
  have he : D = fun z => (GraphKernel.phase ((∑ i, T.k i)*x) * b^(∑ i, j i)) * F z := by
    funext z
    simp only [D,F,maskedDensity,frozen_input,GraphKernel.modeDensity,prod_mul_distrib,
      prod_pow_eq_pow_sum,GraphKernel.phase_sum]
    ring
  rw [he,integral_const_mul,coordCLM_apply,T.output_apply]
  exact ⟨hF.const_mul _,rfl⟩

end GsqgSingular.PacketBudget
