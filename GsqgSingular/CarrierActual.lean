/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierBudget
public import GsqgSingular.CarrierSmall

@[expose] public section

/-!
# Equality with the full primitive and the exact potential error
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal Horizontal.VerticalJet GraphKernel PacketBudget Finset

/-- The j-th amplitude term of the nonlinear part, including the mean. -/
def correction (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (r x y : ℝ) (j : ℕ) :=
  (r:ℂ)^j * synth (form α ε ω φ p Z) j x y

/-- Only used together with convergence of the displayed series. -/
def truncationError (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (r x y : ℝ) :=
  ∑' n : ℕ, correction α ε ω φ p Z r x y (n+(p+1))

variable {α ε ω μ Ω L r x y : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {p : ℕ} {Z : Coeff} {D : coefficientData}

theorem evaluate_eq (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (r x y : ℝ) (n : ℕ) :
    evaluate p (phasedTerm α ε ω φ Z x y) r n =
      row α ε ω φ p Z r x y (n+1) := by
  simp only [evaluate,phasedTerm,row,Complex.real_smul,Complex.ofReal_pow]

theorem tail_identity
    (h : HasSum (correction α ε ω φ p Z r x y)
      ((potentialChange α ω φ p Z r x y : ℂ) - polynomial p (line α ε ω φ Z) r x y)) :
    HasSum (fun n => correction α ε ω φ p Z r x y (n+(p+1)))
      ((potentialChange α ω φ p Z r x y : ℂ) - polynomial p (bundle α ε ω φ p Z) r x y) := by
  have h0 : correction α ε ω φ p Z r x y 0 = 0 := by
    simp [correction,synth,form_low (by decide : 0 < 2)]
  have hr : range (p+1) = insert 0 (Icc 1 p) := by
    ext i
    rw [mem_range,mem_insert,mem_Icc]
    omega
  have hh := (hasSum_nat_add_iff' (p+1)).mpr h
  rw [hr,sum_insert (by simp),h0,zero_add,sub_sub] at hh
  rw [bundle,polynomial_add]
  exact hh

theorem actual_series_of_bounds (H : Region α ε ω φ)
    (hω : ω ≤ Ω) (hL : 1 ≤ L) (hp : 1 ≤ p)
    (hZ : ∀ j k, Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hre : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (hD : ∀ b, ∀ a ∈ pairs p, 0 ≤ D b a)
    (hc : Controlled p ε (L^(-40:ℝ)) Z D)
    (hs : 2 * waveRadius p 1 Ω D * L^(-40:ℝ) ≤ 1/2)
    (hr : |r| ≤ L^(-78:ℝ)) (x : ℝ) (hy : y ∈ domain ε) :
    HasSum (correction α ε ω φ p Z r x y)
      ((potentialChange α ω φ p Z r x y : ℂ) - polynomial p (line α ε ω φ Z) r x y) := by
  choose u hu using fun z : ℕ × ℤ => hZ z.1 z.2 1
  have hval (z) (_ : z ∈ pairs p) : value 0 (u z) = Z z.1 z.2 := hu z
  have hμ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) (-40:ℝ)
  have hu' : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hr' : |r| ≤ L^(-40:ℝ) :=
    hr.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hM := (entry_sum H hω hμ hu' hD hc hval hr').trans (entry_threshold hμ.le hs)
  have hsmall := small_of_entries H hZ hz hre hval hM x hy
  have hi := potential_series H hZ hz hre
    hy (by norm_num : (1:ℝ)/16 ≤ 1) hsmall
  obtain ⟨Q,hq⟩ := signed_profileJet H.profile 1
  let t := highFactor p 1 Ω D 0
  have ht : 1 ≤ t := one_le_high _ _ _ _ _
  have ht' : 0 ≤ waveRadius p 1 Ω D :=
    firstRadius_nonneg zero_le_one (lifted_nonneg Ω hD 0)
  have hb : waveRadius p 1 Ω D * L^(-40:ℝ) ≤ 1/2 := by linarith
  have hm := wave_input H hω (B := 1) zero_le_one hD hμ hu' hc (m := 0) hval

  have hn : 0 ≤ tameConstant (H.data (by decide : 0 < 1) hq) t :=
    tameConstant_nonneg _ ht
  obtain ⟨_,ha,he,_⟩ := form_remainder (x := x) (y := y) (m := 1) (X := mixedEntry (by decide : 0 < 1) t ω u) hL hp (B := 1) le_rfl hn ht' hb
    (fun a _ => mixed_nonneg (by decide : 0 < 1) ht H.scale u a)
    (fun n hn v hv => kernel_term H (by decide : 0 < 1) hq ht hval hv (by omega) y)
    hm hr
  change Summable (correction α ε ω φ p Z r x y) at ha
  change (∑' n, evaluate p (phasedTerm α ε ω φ Z x y) r n) =
    ∑' j, correction α ε ω φ p Z r x y j at he
  simp_rw [evaluate_eq] at he
  rw [←hi.tsum_eq,he]
  exact ha.hasSum

namespace Solution

variable (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (hω : ω ≤ Ω) (hL : 1 ≤ L) (hp : 1 ≤ p)
    (hf : Band.SmoothWave ε φ (α-1) ω (L^(-40:ℝ)) f)
    (R : Resolves α ε ω (L^(-40:ℝ)) φ)
    (hD : ∀ b, ∀ a ∈ pairs p, 0 ≤ D b a)
    (hc : Controlled p ε (L^(-40:ℝ)) Z D)
    (hs : 2 * waveRadius p 1 Ω D * L^(-40:ℝ) ≤ 1/2)

include s H hω hL hp hf R hD hc hs

theorem actual_series (hr : |r| ≤ L^(-78:ℝ)) (x : ℝ) (hy : y ∈ domain ε) :
    HasSum (correction α ε ω φ p Z r x y)
      ((potentialChange α ω φ p Z r x y : ℂ) - polynomial p (line α ε ω φ Z) r x y) := by
  exact actual_series_of_bounds H hω hL hp s.regular (s.mean H R) (s.real H R hf)
    hD hc hs hr x hy

theorem actual_error (hr : |r| ≤ L^(-78:ℝ)) (x : ℝ) (hy : y ∈ domain ε) :
    Summable (fun n => correction α ε ω φ p Z r x y (n+(p+1))) ∧
    potentialChange α ω φ p Z r x y - (truncationError α ε ω φ p Z r x y).re =
      displacement p (bundle α ε ω φ p Z) r (x,y) := by
  have he := tail_identity (s.actual_series H hω hL hp hf R hD hc hs hr x hy)
  refine ⟨he.summable,?_⟩
  rw [truncationError,he.tsum_eq,Complex.sub_re,Complex.ofReal_re,sub_sub_cancel]
  rfl

/-- The exact identity of (nl:truncated) with the real, uncut primitive.
The preceding theorem supplies convergence at every point of evaluation. -/
theorem actual_truncated (hr : |r| ≤ L^(-78:ℝ)) (x : ℝ) (hy : y ∈ domain ε) :
    ω*L^(-40:ℝ)*r * deriv (fun t => displacement p Z t (x,y)) r =
      ω * deriv (fun t => potentialChange α ω φ p Z r t y -
        (truncationError α ε ω φ p Z r t y).re) x := by
  have he := fun t => (s.actual_error H hω hL hp hf R hD hc hs hr t hy).2
  simp_rw [he]
  exact s.truncated H r x hy

end Solution
end GsqgSingular.Carrier
