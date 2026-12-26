/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentNear

@[expose] public section

/-!
# Positive derivatives of the long-range potential

Use the exterior velocity at two radii. The full velocity cancels.
Every remaining component has an integrable kernel, with a uniform
order-two Gevrey bound. The powers of the smaller radius absorb
all the long test directions, including the velocity slot.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent

open PV (radius norm_le_radius)
open PV.Convolution (component exteriorVelocity exteriorVelocity_eq exterior_gevrey square_regular)

def ext (α r : ℝ) (O : Point →L[ℝ] Point) (f : Field) (i : Bool) : Field :=
  fun x => component i (exteriorVelocity α r O f x)

/-- A convenient normalization of the exterior kernel estimate. -/
def ExteriorEstimate (α C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ r : ℝ, 0 < r → ∀ O : Point →L[ℝ] Point, (∀ z, radius (O z) = radius z) →
  ∀ f : Field, SmoothPeriodic f → ∀ M : ℝ, (∀ x, |f x| ≤ M) → ∀ i : Bool, ∀ x : Point,
    ‖iteratedFDeriv ℝ n (ext α r O f i) x‖ ≤ C^(n+1)*(n.factorial:ℝ)^2*M*r^(1-α-n)

variable {α C δ h R A M r : ℝ} {O : Point →L[ℝ] Point} {f : Field}
variable {n m : ℕ} {S : Set Point} {V : Point → Set Point}

theorem exterior_estimate (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ExteriorEstimate α C := by
  obtain ⟨C,hC,h⟩ := exterior_gevrey ha hb
  refine ⟨C,hC,fun n r hr O hO f hf M hM i x => ?_⟩
  unfold ext
  simpa only [Real.one_rpow, one_mul] using
    h n 1 zero_lt_one r hr O hO f hf.1.continuous.measurable M
      (by simpa only [Real.one_rpow, mul_one] using hM) i x

theorem ext_smooth (ha : 1 < α) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (i : Bool) :
    ContDiff ℝ ∞ (ext α r O f i) := by
  have h : ContDiff ℝ ∞ (exteriorVelocity α r O f) := by
    rw [exteriorVelocity_eq ha hb hr hO hf]
    exact (Synthesis.velocity_smooth hb.le hf).sub (square_regular ha hb hr hO hf).1
  cases i
  · exact h.fst
  · exact h.snd

theorem radius_cancel (α : ℝ) (n : ℕ) (hδ : 0 < δ) (hh : 0 < h) :
    δ^(α-2) * (δ*h)^(1-α-n) * (δ*h)^(n+1) = h^(2-α) := by
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (mul_pos hδ hh)]
  push_cast
  rw [show 1-α-(n:ℝ)+(n+1) = 2-α by ring, Real.mul_rpow hδ.le hh.le,
    ← mul_assoc, ← Real.rpow_add hδ, show α-2+(2-α) = 0 by ring, Real.rpow_zero, one_mul]

theorem exterior_scalar (ha : 1 < α) (n : ℕ) (hδ : 0 < δ) (hh : 0 < h)
    (hR : 0 ≤ R) (hC : 0 < C) (hM : 0 ≤ M) (hA : C*R ≤ A) (hr : δ*h ≤ r) :
    δ^(α-2) * (h*R*δ) * (C^(n+1)*(n.factorial:ℝ)^2*M*r^(1-α-n) * (h*R*δ)^n) ≤
      h^(2-α)*M*weight A (n+1) := by
  have h₁ := Real.rpow_le_rpow_of_nonpos (mul_pos hδ hh) hr
    (show 1-α-(n:ℝ) ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h₂ : (n.factorial:ℝ)^2 ≤ ((n+1).factorial:ℝ)^4 := by
    have ht : (1:ℝ) ≤ (n+1).factorial := by
      exact_mod_cast Nat.factorial_pos (n+1)
    exact (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ n) :
        (n.factorial:ℝ) ≤ (n+1).factorial) 2).trans (pow_le_pow_right₀ ht (by decide))
  calc
    _ ≤ δ^(α-2) * (h*R*δ) *
          (C^(n+1)*(n.factorial:ℝ)^2*M*(δ*h)^(1-α-n) * (h*R*δ)^n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)) (by positivity)
    _ = (δ^(α-2) * (δ*h)^(1-α-n) * (δ*h)^(n+1)) *
        M * ((C*R)^(n+1) * (n.factorial:ℝ)^2) := by ring
    _ ≤ _ := by
      rw [radius_cancel α n hδ hh]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hA _) h₂ (by positivity)
          (pow_nonneg ((mul_nonneg hC.le hR).trans hA) _)) (by positivity)

def extTerm (α δ r : ℝ) (O : Point →L[ℝ] Point) (f : Field) (b : ℝ) (i : Bool) : Field :=
  (δ^(α-2)*b) • ext α r O f i

theorem extTerm_smooth (δ : ℝ) (ha : 1 < α) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (b : ℝ) (i : Bool) :
    ContDiff ℝ ∞ (extTerm α δ r O f b i) :=
  (ext_smooth ha hb hr hO hf i).const_smul (δ^(α-2)*b)

theorem exterior_term (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hh : 0 < h)
    (hR : 0 ≤ R) (hC : 0 < C) (hM : 0 ≤ M) (hA : C*R ≤ A) (hr : δ*h ≤ r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (hF : ∀ x, |f x| ≤ M)
    (he : ExteriorEstimate α C) {b : ℝ} (hb' : |b| ≤ h*R*δ)
    (i : Bool) (z : Point) (v : Fin n → Point) (hv : ∀ j, ‖v j‖ ≤ h*R*δ) :
    |iteratedFDeriv ℝ n (extTerm α δ r O f b i) z v| ≤ h^(2-α)*M*weight A (n+1) := by
  have hr' := (mul_pos hδ hh).trans_le hr
  have h₁ := he n r hr' O hO f hf M hF i z
  have h₂ : ∏ j, ‖v j‖ ≤ (h*R*δ)^n := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun j => ‖v j‖)
      (g := fun _ => h*R*δ) (fun _ _ => norm_nonneg _) (fun j _ => hv j)
  rw [extTerm, iteratedFDeriv_const_smul_apply
    ((ext_smooth ha hb hr' hO hf i).of_le (by simp)).contDiffAt,
    smul_apply, smul_eq_mul, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hδ _),
    ← Real.norm_eq_abs (iteratedFDeriv ℝ n (ext α r O f i) z v)]
  refine le_trans ?_ (exterior_scalar ha n hδ hh hR hC hM hA hr)
  refine mul_le_mul (mul_le_mul_of_nonneg_left hb' (by positivity)) ?_
    (norm_nonneg _) (by positivity)
  exact ((iteratedFDeriv ℝ n (ext α r O f i) z).le_opNorm v).trans
    (mul_le_mul h₁ h₂ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      ((norm_nonneg _).trans h₁))

/-- Freeze u first. The derivative of the larger cutoff potential is
the inner derivative plus four terms from the two exterior fields. -/
theorem potential_split (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hh : 0 < h)
    (hr : δ*h ≤ r) (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (u : Point) :
    d (potential α δ r O f) u =
      d (potential α δ (δ*h) O f) u +
      (extTerm α δ (δ*h) O f u.1 true - extTerm α δ r O f u.1 true) -
      (extTerm α δ (δ*h) O f u.2 false - extTerm α δ r O f u.2 false) := by
  have hd := mul_pos hδ hh
  have hr' := hd.trans_le hr
  funext x
  have hu (f : Field) : d f u x =
      u.1 * (Synthesis.rotatedGradient f x).2 - u.2 * (Synthesis.rotatedGradient f x).1 := by
    unfold d
    rw [eval_dual (fderiv ℝ f x)]
    simp only [dual, Synthesis.rotatedGradient]
    ring
  simp only [Pi.add_apply, Pi.sub_apply, hu, potential_velocity δ ha hb hr' hO hf,
    potential_velocity δ ha hb hd hO hf, extTerm, Pi.smul_apply, ext,
    exteriorVelocity_eq ha hb hr' hO hf, exteriorVelocity_eq ha hb hd hO hf,
    component, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
    Bool.false_eq_true, ↓reduceIte]
  ring

end GsqgSingular.BareTangent
