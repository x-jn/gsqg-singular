/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierNormal
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
# Half-period translation and signed normal velocity estimates

A half-period horizontal translation changes the sign of the amplitude.
This holds for the full uncut graph potential without a smallness
assumption, and commutes with the actual normal error.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset GraphKernel Horizontal.VerticalJet PacketBudget
open scoped Real

theorem phase_shell {j : ℕ} {k : ℤ} (hk : k ∈ shell j) (x : ℝ) :
    phase (k*(x+π)) = phase (k*x) * (-1:ℂ)^j := by
  obtain ⟨n,hn⟩ := Int.modEq_iff_add_fac.mp (mem_shell.mp hk).2.symm
  have he : (k:ℝ) = (j:ℝ) + 2*(n:ℝ) := by exact_mod_cast hn
  unfold phase
  rw [show ((↑((k:ℝ)*(x+π)) : ℂ)*Complex.I) =
      (↑((k:ℝ)*x):ℂ)*Complex.I + j*(π*Complex.I) + n*(2*π*Complex.I) by
        rw [he]; push_cast; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,
    Complex.exp_add,Complex.exp_natCast_mul,Complex.exp_pi_mul_I]

theorem polynomial_half (p : ℕ) (Z : Coeff) (r x y : ℝ) :
    polynomial p Z r (x+π) y = polynomial p Z (-r) x y := by
  rw [polynomial,polynomial]
  refine sum_congr rfl fun j _ => ?_
  rw [synth,synth,mul_sum,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [phase_shell hk,Complex.ofReal_neg,show -(r:ℂ) = -1*(r:ℂ) by ring,mul_pow]
  ring

theorem displacement_half (p : ℕ) (Z : Coeff) (r x y : ℝ) :
    displacement p Z r (x+π,y) = displacement p Z (-r) (x,y) :=
  congrArg Complex.re (polynomial_half p Z r x y)

theorem potential_half (α κ : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (r x y : ℝ) :
    potentialChange α κ φ p Z r (x+π) y = potentialChange α κ φ p Z (-r) x y := by
  have hs (t u : ℝ) :
      GraphLevel.separation κ (displacement p Z r) (x+π,y) (t,u) =
      GraphLevel.separation κ (displacement p Z (-r)) (x,y) (t,u) := by
    simp only [GraphLevel.separation,show x+π-κ*t = x-κ*t+π by ring,displacement_half]
  simp only [potentialChange,GraphLevel.graphPotential,hs,
    show ∀ x t u : ℝ, GraphLevel.separation κ 0 (x,y) (t,u) = y-u by
      intros; simp [GraphLevel.separation]]

theorem normal_half (α κ μ : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (r x y : ℝ) :
    normalError α κ μ φ p Z r (x+π,y) = normalError α κ μ φ p Z (-r) (x,y) := by
  have h₁ := deriv_comp_add_const (fun t => potentialChange α κ φ p Z r t y) π x
  simp only [potential_half] at h₁
  have h₂ := deriv_comp_neg (fun t => displacement p Z t (x,y)) r
  simp only [←displacement_half] at h₂
  simp only [normalError,h₁,h₂]
  ring

theorem mixed_normal_half (α ε κ μ : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (a b : ℕ) (r x y : ℝ) :
    mixed ε a b (normalError α κ μ φ p Z r) (x+π) y =
      mixed ε a b (normalError α κ μ φ p Z (-r)) x y := by
  have he (v : ℝ) := congrFun
    (iteratedDeriv_comp_add_const a (fun z => normalError α κ μ φ p Z r (z,v)) π) x
  simp only [normal_half] at he
  simp only [mixed,he]

theorem WaveAt.signed_normal {α ε R ρ B L Ω c κ r y : ℝ} {φ : ℝ → ℝ}
    {h : Band.Bump ε φ} {p : ℕ} {D : coefficientData}
    {C₂ C₁ CQ : ℕ → ℕ → ℝ} {Z : Coeff} {f : ℝ → ℂ}
    (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z)
    (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hr : |r| ≤ L^(-78:ℝ))
    (a b : ℕ) (x : ℝ) (hy : y ∈ domain ε) :
    ‖mixed ε a b (normalError α κ (L^(-40:ℝ)) φ p Z r) x y‖ ≤
      κ * (CQ (a+1) b * |r|^2 * (|r|/L^(-40:ℝ))^(p-1)) := by
  have hm := fun z => (w.mixed_normal hρ hB ⟨abs_nonneg _,hr⟩ a b z hy).1
  rcases le_total 0 r with h | h
  · simpa only [abs_of_nonneg h] using hm x
  simpa only [mixed_normal_half,abs_of_nonpos h,neg_neg] using hm (x+π)

end GsqgSingular.Carrier
