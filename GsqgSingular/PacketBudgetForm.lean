/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSeries
public import GsqgSingular.CarrierPotential
public import GsqgSingular.GraphKernelFourier

@[expose] public section

/-!
# Coefficients of the actual graph potential

Summing the phases only after taking each frequency fibre retains
the zero harmonic in every shell. No inverse derivative is used here.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Finset

def phasedTerm (α ε ω : ℝ) (φ : ℝ → ℝ) (Z : Carrier.Coeff) (x y : ℝ) : wordValue ℂ :=
  fun _ v => GraphKernel.phase (Carrier.freq v * x) * Carrier.term α ε ω φ Z v y

theorem norm_phasedTerm {α ε ω x y : ℝ} {φ : ℝ → ℝ} {Z : Carrier.Coeff}
    {n : ℕ} (v : Carrier.Word n) :
    ‖phasedTerm α ε ω φ Z x y n v‖ = ‖Carrier.term α ε ω φ Z v y‖ := by
  rw [phasedTerm,norm_mul,GraphKernel.norm_phase,one_mul]

theorem coefficient_form (α ε ω : ℝ) (φ : ℝ → ℝ) (Z : Carrier.Coeff)
    (x y : ℝ) (p j : ℕ) :
    coefficient p (phasedTerm α ε ω φ Z x y) j =
      ∑ k ∈ Carrier.shell j, GraphKernel.phase (k*x) * Carrier.form α ε ω φ p Z j k y := by
  rw [coefficient_shell]
  refine sum_congr rfl fun k _ => ?_
  simp only [Carrier.form,Finset.sum_apply,mul_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun v hv => ?_
  rw [phasedTerm,(Carrier.mem_fiber.mp hv).2.2]

/-- The underlying majorant includes one marked amplitude derivative. -/
theorem form_remainder {p m : ℕ} {X : ℕ × ℤ → ℝ} {α ε ω x y B L C T : ℝ}
    {φ : ℝ → ℝ} {Z : Carrier.Coeff} (hL : 1 ≤ L) (hp : 1 ≤ p)
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hs : T*L^(-40:ℝ) ≤ 1/2)
    (hX : ∀ z ∈ Carrier.pairs p, 0 ≤ X z)
    (hM : ∀ n ≥ 2, ∀ v ∈ Carrier.tuples p n,
      ‖Carrier.term α ε ω φ Z v y‖ ≤ C * ((n:ℝ)+1)^m * ∏ i, X (v i))
    (hsmall : ∑ z ∈ Carrier.pairs p, (B*L^(-40:ℝ))^z.1 * X z ≤ T*L^(-40:ℝ))
    {r : ℝ} (hr₀ : |r| ≤ L^(-78:ℝ)) :
    let U := phasedTerm α ε ω φ Z x y
    let f := fun j : ℕ => (r:ℂ)^j * ∑ k ∈ Carrier.shell j,
      GraphKernel.phase (k*x) * Carrier.form α ε ω φ p Z j k y
    Summable (evaluate p U r) ∧ Summable f ∧
    (∑' n, evaluate p U r n) = ∑' j, f j ∧
    ‖(∑' n, evaluate p U r n) - ∑ j ∈ Icc 1 p, f j‖ ≤
      majorant p m C T * r^2 * L^defect p := by
  intro U f
  let M : wordCost := fun _ v => ‖Carrier.term α ε ω φ Z v y‖
  have hU (n) (_ : 2 ≤ n) (v) (_ : v ∈ Carrier.tuples p n) :
      ‖U n v‖ ≤ M n v := (norm_phasedTerm v).le
  have he : (fun j : ℕ => r^j • coefficient p U j) = f := by
    ext1 j
    dsimp only [U,f]
    rw [coefficient_form,Complex.real_smul,Complex.ofReal_pow]
  have H := potential_remainder hL hp hB hC hT hs hX hU hM hsmall hr₀
  change Summable (evaluate p U r) ∧ Summable (fun j => r^j • coefficient p U j) ∧
    (∑' n, evaluate p U r n) = ∑' j, r^j • coefficient p U j ∧
    ‖(∑' n, evaluate p U r n) - ∑ j ∈ range (p+1), r^j • coefficient p U j‖ ≤
      majorant p m C T * r^2 * L^defect p at H
  have hg : range (p+1) = insert 0 (Icc 1 p) := by
    ext j
    rw [mem_range,mem_insert,mem_Icc]
    omega
  have hf : f 0 = 0 := by simp [f,Carrier.form_low (j := 0) (by norm_num)]
  simp_rw [show ∀ j, r^j • coefficient p U j = f j from congrFun he] at H
  rwa [hg,sum_insert (by simp),hf,zero_add] at H

end GsqgSingular.PacketBudget
