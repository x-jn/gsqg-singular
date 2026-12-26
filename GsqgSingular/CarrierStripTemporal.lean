/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripSpatial

@[expose] public section

/-!
# Horizontal and physical-time differentiation of the exact primitive

The physical clock rate ν may vary in time. Only the amplitude law
r′ = νωμr enters, at fixed horizontal reference coordinate and label.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {α ε ω μ b y : ℝ} {p d : ℕ} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {I : Set ℝ} {r ν : ℝ → ℝ} {s : ℝ}

theorem space_derivative (p : ℕ) (Z : Coeff) (b x y : ℝ) :
    HasDerivAt (fun z => excess p Z b (z,y)) (excess p (dx Z) b (x,y)) x :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_x p Z b x y)).sub
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_x 1 Z b x y))

theorem primitive_space (u : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hω : 0 < ω) (hμ : 0 < μ) (hp : 1 ≤ p) (b x : ℝ) (hy : y ∈ domain ε) :
    HasDerivAt (fun z => excess p (prim α ε ω μ φ p Z) b (z,y))
      (excess p Z b (x,y)) x := by
  have he (d : ℕ) (hd : d ≤ p) :
      HasDerivAt (fun z => polynomial d (prim α ε ω μ φ p Z) b z y)
        (polynomial d Z b x y) x := by
    unfold polynomial
    apply HasDerivAt.fun_sum
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
    exact (u.primitive_derivative H hω hμ (Finset.mem_Icc.mpr ⟨hj,hj'.trans hd⟩) x hy).const_mul _
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (he p le_rfl)).sub
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (he 1 hp))

theorem radial (α ε : ℝ) (φ : ℝ → ℝ) (p d : ℕ) (Z : Coeff)
    (hω : 0 < ω) (hμ : 0 < μ) (b x y : ℝ) :
    ((ω*μ*b:ℝ):ℂ) * dr d (prim α ε ω μ φ p Z) b x y =
      (ω:ℂ) * polynomial d (bundle α ε ω φ p Z) b x y := by
  rw [rate_dr,polynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_left_comm (ω:ℂ)]
  congr 1
  rw [synth,synth,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm,primitive_rate hω hμ (Finset.mem_Icc.mp hj).1,mul_left_comm]


theorem primitive_time (α ε : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (hω : 0 < ω) (hμ : 0 < μ)
    (hr : HasDerivWithinAt r (ν s * (ω*μ*r s)) I s) (x y : ℝ) :
    HasDerivWithinAt (fun t => excess p (prim α ε ω μ φ p Z) (r t) (x,y))
      (ν s * ω * excess p (bundle α ε ω φ p Z) (r s) (x,y)) I s := by
  have he (d : ℕ) : HasDerivWithinAt
      (fun t => displacement d (prim α ε ω μ φ p Z) (r t) (x,y))
      (ν s * ω * displacement d (bundle α ε ω φ p Z) (r s) (x,y)) I s := by
    have hz : HasDerivAt (fun b => displacement d (prim α ε ω μ φ p Z) b (x,y))
        (dr d (prim α ε ω μ φ p Z) (r s) x y).re (r s) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_r _ _ _ _ _)
    have hx := congrArg Complex.re (radial α ε φ p d Z hω hμ (r s) x y)
    simp only [Complex.re_ofReal_mul] at hx
    refine (hz.comp_hasDerivWithinAt s hr).congr_deriv ?_
    change _ = ν s * ω * (polynomial d (bundle α ε ω φ p Z) (r s) x y).re
    rw [mul_assoc (ν s) ω,← hx]
    ring
  simp only [excess,Pi.sub_apply,mul_sub]
  exact (he p).sub (he 1)

theorem excess_continuous (p : ℕ) (Z : Coeff) (hr : ContinuousOn r I) (y : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => excess p Z (r z.2) (z.1,y)) (univ ×ˢ I) := by
  have hc (d : ℕ) : ContinuousOn (fun z : ℝ × ℝ => displacement d Z (r z.2) (z.1,y))
      (univ ×ˢ I) := by
    have hu : ContinuousOn (fun z : ℝ × ℝ => r z.2) (univ ×ˢ I) :=
      hr.comp continuous_snd.continuousOn
        (show MapsTo (fun z : ℝ × ℝ => z.2) (univ ×ˢ I) I from fun _ h => h.2)
    have hv (j : ℕ) : Continuous (fun z : ℝ × ℝ => synth Z j z.1 y) := by
      unfold synth GraphKernel.phase
      fun_prop
    exact Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum (Finset.Icc 1 d)
      fun j _ => ((Complex.continuous_ofReal.comp_continuousOn hu).pow j).mul
        (hv j).continuousOn)
  exact (hc p).sub (hc 1)

theorem source_continuous (p : ℕ) (Z : Coeff) (ω : ℝ)
    (hr : ContinuousOn r I) (hν : ContinuousOn ν I) (y : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => ν z.2 * ω * excess p Z (r z.2) (z.1,y)) (univ ×ˢ I) ∧
    ContinuousOn (fun z : ℝ × ℝ =>
      deriv (fun x => ν z.2 * ω * excess p Z (r z.2) (x,y)) z.1) (univ ×ˢ I) := by
  have hv : ContinuousOn (fun z : ℝ × ℝ => ν z.2) (univ ×ˢ I) :=
    hν.comp continuous_snd.continuousOn
      (show MapsTo (fun z : ℝ × ℝ => z.2) (univ ×ˢ I) I from fun _ h => h.2)
  have hu : ContinuousOn (fun z : ℝ × ℝ => ν z.2 * ω) (univ ×ˢ I) :=
    hv.mul continuousOn_const
  refine ⟨hu.mul (excess_continuous p Z hr y),?_⟩
  exact (hu.mul (excess_continuous p (dx Z) hr y)).congr
    (fun z _ => ((space_derivative p Z (r z.2) z.1 y).const_mul (ν z.2 * ω)).deriv)

end GsqgSingular.Carrier.Lift
