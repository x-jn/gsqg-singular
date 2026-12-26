/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyLower
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# A one-sided Sobolev inequality on the plane

To control the horizontal tail we use a ray pointing away from the
central plateau. Two applications of the fundamental theorem of calculus
give a pointwise bound without differentiating any spatial weight.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (axis step)

variable {f g Ω : Field} {A M : ℝ}

/-- Horizontal rays use the sign of their starting point. -/
def outward (r : ℝ) : Set ℝ := if 0 ≤ r then Ioi r else Iic r

theorem measurable_outward (r : ℝ) : MeasurableSet (outward r) := by
  unfold outward
  split
  · exact measurableSet_Ioi
  · exact measurableSet_Iic

theorem outward_abs {x r : ℝ} (hx : x ∈ outward r) : |r| ≤ |x| := by
  unfold outward at hx
  split at hx
  · rename_i hr
    exact (abs_of_nonneg hr).trans_le ((show r < x from hx).le.trans (le_abs_self _))
  · rename_i hr
    rw [abs_of_neg (not_le.mp hr)]
    exact (neg_le_neg (show x ≤ r from hx)).trans (neg_le_abs x)

private theorem ray_sq {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hv : ∀ x, HasDerivAt u (v x) x) (r : ℝ) :
    u r ^ 2 ≤ ∫ x in outward r, u x ^ 2 + v x ^ 2 := by
  have he : v = deriv u := funext fun x => (hv x).deriv.symm
  have hd := hu.pow 2
  have hs : HasCompactSupport (fun x => u x ^ 2) := by
    simp only [pow_two]
    exact hc.mul_right
  have H : |∫ x in outward r, deriv (fun y => u y ^ 2) x| = u r ^ 2 := by
    unfold outward
    split
    · rw [hs.integral_Ioi_deriv_eq hd, abs_neg, abs_of_nonneg (sq_nonneg _)]
    · rw [hs.integral_Iic_deriv_eq hd, abs_of_nonneg (sq_nonneg _)]
  have hi : Integrable (fun x => u x ^ 2 + v x ^ 2) := by
    rw [he]
    have ht : HasCompactSupport (fun x => deriv u x ^ 2) := by
      simp only [pow_two]
      exact hc.deriv.mul_right
    exact (hd.continuous.integrable_of_hasCompactSupport hs).add
      (((hu.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport ht)
  refine H.ge.trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi.integrableOn (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  change |deriv (u ^ 2) x| ≤ _
  rw [((hv x).pow 2).deriv]
  have hab (a b : ℝ) : |2*a*b| ≤ a^2 + b^2 := by
    rw [abs_le]
    constructor
    · nlinarith only [sq_nonneg (a+b)]
    · nlinarith only [sq_nonneg (a-b)]
  simpa using hab (u x) (v x)

theorem horizontal_support (hf : HasCompactSupport f) (y : ℝ) :
    HasCompactSupport (fun x => f (x,y)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image continuous_fst)
  intro x hx
  exact ⟨(x,y), subset_tsupport f hx,rfl⟩

theorem vertical_support (hf : HasCompactSupport f) (x : ℝ) :
    HasCompactSupport (fun y => f (x,y)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image continuous_snd)
  intro y hy
  exact ⟨(x,y), subset_tsupport f hy,rfl⟩

theorem horizontal_sq (hf : Test f) (hd : ContDiff ℝ 1 f) (r s : ℝ) :
    f (r,s) ^ 2 ≤ ∫ x in outward r, f (x,s)^2 + step 1 false f (x,s)^2 := by
  refine ray_sq (hd.comp (contDiff_id.prodMk contDiff_const))
    (horizontal_support hf.compact s) (fun x => ?_) r
  rw [GlobalEnergy.step_apply, one_mul]
  exact (hd.differentiable one_ne_zero (x,s)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x s))

theorem vertical_int (hf : Test f) (x : ℝ) : Integrable (fun y => f (x,y)^2) :=
  ((hf.cont.comp (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport
    (vertical_support hf.sq.compact x)

theorem horizontal_int (hf : Test f) (y : ℝ) : Integrable (fun x => f (x,y)^2) :=
  ((hf.cont.comp (continuous_id.prodMk continuous_const)).pow 2).integrable_of_hasCompactSupport
    (horizontal_support hf.sq.compact y)

theorem vertical_sq (hf : Test f) (hd : ContDiff ℝ 1 f) (x s : ℝ) :
    f (x,s)^2 ≤ (∫ y, f (x,y)^2) + ∫ y, step 1 true f (x,y)^2 := by
  have hf' := test_step hf hd true
  have hi := (vertical_int hf x).add (vertical_int hf' x)
  rw [← integral_add (vertical_int hf x) (vertical_int hf' x)]
  refine le_trans ?_ (setIntegral_le_integral hi
    (Eventually.of_forall fun y => add_nonneg (sq_nonneg _) (sq_nonneg _)) (s := outward s))
  refine ray_sq (hd.comp (contDiff_const.prodMk contDiff_id))
    (vertical_support hf.compact x) (fun y => ?_) s
  rw [GlobalEnergy.step_apply, one_mul]
  exact (hd.differentiable one_ne_zero (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))


private theorem vertical_transfer (hf : Test f) (hw : Continuous Ω)
    (x : ℝ) (hA : 0 ≤ A) (hx : ∀ y, A ≤ Ω (x,y)) :
    A^2 * (∫ y, f (x,y)^2) ≤ ∫ y, (Ω*f) (x,y)^2 := by
  rw [← integral_const_mul]
  refine integral_mono ((vertical_int hf x).const_mul _) (vertical_int (hf.left hw) x) ?_
  intro y
  change A^2 * f (x,y)^2 ≤ (Ω*f) (x,y)^2
  rw [Pi.mul_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA (hx y) 2) (sq_nonneg _)

theorem trace_ray (hf : Test f) (hd : ContDiff ℝ 1 f) (hw : Continuous Ω)
    (r s : ℝ) (hA : 0 ≤ A) (hx : ∀ x ∈ outward r, ∀ y, A ≤ Ω (x,y)) :
    A^2 * (∫ x in outward r, f (x,s)^2) ≤ area (Ω*f) + area (Ω * step 1 true f) := by
  have hf' := test_step hf hd true
  have hi : Integrable (fun z : Point => (Ω*f) z ^ 2)
      ((volume : Measure ℝ).prod volume) := (hf.left hw).int_sq
  have hj : Integrable (fun z : Point => (Ω * step 1 true f) z ^ 2)
      ((volume : Measure ℝ).prod volume) := (hf'.left hw).int_sq
  rw [area, area, Measure.volume_eq_prod ℝ ℝ, integral_prod _ hi, integral_prod _ hj,
    ← integral_const_mul,
    ← integral_add hi.integral_prod_left hj.integral_prod_left]
  have hp := hi.integral_prod_left.add hj.integral_prod_left
  refine le_trans ?_ (setIntegral_le_integral hp (Eventually.of_forall
    (fun x => add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))) (s := outward r))
  refine setIntegral_mono_on ((horizontal_int hf s).const_mul _).integrableOn hp.integrableOn
    (measurable_outward r) ?_
  intro x h
  refine (mul_le_mul_of_nonneg_left (vertical_sq hf hd x s) (sq_nonneg A)).trans ?_
  rw [mul_add]
  exact add_le_add (vertical_transfer hf hw x hA (hx x h))
    (vertical_transfer hf' hw x hA (hx x h))

/-- Apply the same result both with A=1 and with A=exp(10^5 M_a) on
the outward rays at the edge of the velocity cutoff. -/
theorem point_weighted (hf : Test f) (hd : ContDiff ℝ 2 f) (hw : Continuous Ω)
    (r s : ℝ) (hA : 0 ≤ A) (hx : ∀ x ∈ outward r, ∀ y, A ≤ Ω (x,y)) :
    (A * |f (r,s)|)^2 ≤ area (Ω*f) + area (Ω * step 1 true f) +
      (area (Ω * step 1 false f) + area (Ω * step 1 true (step 1 false f))) := by
  have hd₁ : ContDiff ℝ 1 f := hd.of_le (by norm_num)
  have hd₂ : ContDiff ℝ 1 (step 1 false f) :=
    (hd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hf' := test_step hf hd₁ false
  rw [mul_pow, sq_abs]
  refine (mul_le_mul_of_nonneg_left (horizontal_sq hf hd₁ r s) (sq_nonneg _)).trans ?_
  rw [integral_add (horizontal_int hf s).integrableOn (horizontal_int hf' s).integrableOn,
    mul_add]
  exact add_le_add (trace_ray hf hd₁ hw r s hA hx) (trace_ray hf' hd₂ hw r s hA hx)

theorem point_bound (hf : Test f) (hd : ContDiff ℝ 2 f) (hw : Continuous Ω)
    (r s : ℝ) (hA : 0 ≤ A) (hx : ∀ x ∈ outward r, ∀ y, A ≤ Ω (x,y))
    (hM : 0 ≤ M) (h₀ : norm₂ (Ω*f) ≤ M)
    (h₁ : ∀ i, norm₂ (Ω * step 1 i f) ≤ M)
    (h₂ : norm₂ (Ω * step 1 true (step 1 false f)) ≤ M) :
    A * |f (r,s)| ≤ 2 * M := by
  have h {v : Field} (hv : norm₂ v ≤ M) : area v ≤ M^2 := by
    rw [← norm₂_sq]
    exact pow_le_pow_left₀ (norm₂_nonneg _) hv 2
  have hh := (point_weighted hf hd hw r s hA hx).trans
    (add_le_add (add_le_add (h h₀) (h (h₁ true))) (add_le_add (h (h₁ false)) (h h₂)))
  nlinarith only [hh, hM, mul_nonneg hA (abs_nonneg (f (r,s)))]

end GsqgSingular.EarlyEnergy
