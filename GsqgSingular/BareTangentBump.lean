/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BandProfile
public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# Gevrey-two initial data with a common flat maximum

The vertical profile is built from a normalized bump with the exact
support required by the spectral problem. The horizontal cutoff is
one up to radius 3/5 and vanishes beyond 9/10.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent
open PV.Convolution (taper taper_mem)
open PV.Convolution.Growth (Gevrey taper_gevrey smoothTransition_gevrey)
open Band (Bump b)

variable {φ : ℝ → ℝ} {e : ℝ}

theorem gevrey_shift (hf : Gevrey univ φ) (a : ℝ) :
    Gevrey univ (fun t => φ (t+a)) := by
  obtain ⟨hf,A,B,hA,hB,h⟩ := hf
  refine ⟨((contDiffOn_univ.mp hf).comp
    (contDiff_id.add contDiff_const)).contDiffOn,A,B,hA,hB,fun n t _ => ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  exact h n _ (mem_univ _)

theorem gevrey_affine (hf : Gevrey univ φ) (a c : ℝ) :
    Gevrey univ (fun t => φ (c*t+a)) :=
  (gevrey_shift hf a).linear (c • ContinuousLinearMap.id ℝ ℝ)

def cutoff (x : ℝ) :=
  Real.smoothTransition ((-10/3)*x+3) * Real.smoothTransition ((10/3)*x+3)

theorem cutoff_gevrey : Gevrey univ cutoff :=
  Gevrey.mul isOpen_univ (gevrey_affine smoothTransition_gevrey 3 (-10/3))
    (gevrey_affine smoothTransition_gevrey 3 (10/3))

theorem cutoff_even : Function.Even cutoff := by
  intro x
  rw [cutoff, cutoff, show (-10/3)*(-x)+3 = (10/3)*x+3 by ring,
    show (10/3)*(-x)+3 = (-10/3)*x+3 by ring, mul_comm]

theorem cutoff_range (x : ℝ) : cutoff x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem cutoff_one {x : ℝ} (hx : |x| ≤ 3/5) : cutoff x = 1 := by
  rw [abs_le] at hx
  rw [cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ (-10/3)*x+3 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ (10/3)*x+3 by linarith),one_mul]

theorem cutoff_zero {x : ℝ} (hx : 9/10 ≤ |x|) : cutoff x = 0 := by
  rcases le_abs.mp hx with h|h
  · rw [cutoff, Real.smoothTransition.zero_of_nonpos (show (-10/3)*x+3 ≤ 0 by linarith),
      zero_mul]
  · rw [cutoff, Real.smoothTransition.zero_of_nonpos (show (10/3)*x+3 ≤ 0 by linarith),
      mul_zero]

theorem taper_active (x : ℝ) : taper x ≠ 0 ↔ |x| < 1 := by
  rw [taper, ne_eq, mul_eq_zero, Real.smoothTransition.zero_iff_nonpos,
    Real.smoothTransition.zero_iff_nonpos, not_or, not_le, not_le, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

theorem bump_gevrey (he : 0 < e) : ∃ φ : ℝ → ℝ, Bump e φ ∧ Gevrey univ φ := by
  let f : ℝ → ℝ := fun y => taper ((y-1)/e)
  have hg : Gevrey univ f := by
    rw [show f = fun y => taper (e⁻¹*y+(-e⁻¹)) from funext fun y => by
      unfold f; congr 1; ring]
    exact gevrey_affine taper_gevrey _ _
  have hc := contDiffOn_univ.mp hg.1
  have hs (y : ℝ) : f y ≠ 0 ↔ |y-1| < e := by
    rw [show f y = taper ((y-1)/e) from rfl, taper_active, abs_div, abs_of_pos he,
      div_lt_iff₀ he, one_mul]
  have hk : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := 1-e) (b := 1+e))
    intro y hy
    obtain ⟨h₁,h₂⟩ := abs_lt.mp ((hs y).mp hy)
    exact ⟨by linarith,by linarith⟩
  let M := ∫ y, f y ^ 2
  have hi : Integrable (fun y => f y^2) := by
    apply (hc.continuous.pow 2).integrable_of_hasCompactSupport
    simp only [sq]
    exact hk.mul_right
  have hM : 0 < M := by
    apply integral_pos_of_integrable_nonneg_ne_zero (hc.continuous.pow 2) hi
      (fun y => sq_nonneg _) (x := 1)
    exact pow_ne_zero _ ((hs 1).mpr (by simpa using he))
  have hp := Real.sqrt_pos.mpr hM
  refine ⟨fun y => f y / Real.sqrt M,⟨hc.div_const _,fun y =>
    div_nonneg (taper_mem _).1 hp.le,fun y => ?_,?_⟩,?_⟩
  · rw [div_ne_zero_iff, hs]
    exact ⟨fun h => h.1,fun h => ⟨h,hp.ne'⟩⟩
  · simp_rw [div_pow, Real.sq_sqrt hM.le]
    rw [integral_div]
    exact div_self hM.ne'
  · simp_rw [div_eq_mul_inv]
    exact Gevrey.mul isOpen_univ hg (Gevrey.const _ _)

theorem primitive_range (hp : Bump e φ) (he : e ≤ 1/10) (x : ℝ) :
    Band.primitive φ x ∈ Icc (0:ℝ) 1 := by
  rcases le_total x 0 with hx|hx
  · rw [hp.primitive_left he (by linarith : x ≤ 1-e)]
    exact left_mem_Icc.mpr zero_le_one
  rw [Band.primitive, intervalIntegral.integral_of_le hx]
  exact ⟨integral_nonneg (fun _ => sq_nonneg _),
    (setIntegral_le_integral hp.integrable
      (Eventually.of_forall (fun _ => sq_nonneg _))).trans_eq hp.normalized⟩

theorem band_range (hp : Bump e φ) (he : e ≤ 1/10) (x : ℝ) :
    b φ x ∈ Icc (0:ℝ) 1 := by
  have hx := primitive_range hp he x
  have hn := primitive_range hp he (-x)
  unfold b
  rcases le_total x 0 with hx'|hx'
  · rw [hp.primitive_left he (by linarith : x ≤ 1-e)]
    exact ⟨by linarith [hn.2], by linarith [hn.1]⟩
  · rw [hp.primitive_left he (by linarith : -x ≤ 1-e)]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

end GsqgSingular.BareTangent
