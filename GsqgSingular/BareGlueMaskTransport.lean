/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueMask
public import GsqgSingular.BareGlueInteraction

@[expose] public section

/-!
# The affine drift and the remaining velocity
-/

noncomputable section
open Set Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue

variable {D d t B b G s χ W H : ℝ} {n i : ℕ} {x y v : Point}

def drift (χ b : ℝ) : Point → Point := fun x => (2*χ*x.1+b*x.2,0)

theorem quadratic_outward (hb : b^2 ≤ 2*G) (hB : 1 ≤ B)
    (χ t : ℝ) (x : Point) :
    0 ≤ timeRate B (2*χ*B-G) x + spatialRate t B x (drift χ b x) := by
  have hp := zero_lt_one.trans_le hB
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero]
  calc
    0 ≤ (2*G-b^2)*(x.1/B)^2 + (b*(x.1/B)+x.2)^2 + (B-1)*x.2^2 :=
      add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg _))
    _ = B * (timeRate B (2*χ*B-G) x + spatialRate t B x (drift χ b x)) := by
      simp only [timeRate,spatialRate,drift]
      field_simp
      ring

theorem mask_affine (hD : 0 < D) (hn : 1 ≤ n) (hb : b^2 ≤ 2*G) (hB : 1 ≤ B)
    (i : ℕ) (χ t : ℝ) (x : Point) :
    maskRate D n i t B (2*χ*B-G) x + advect (drift χ b) (mask D n i t B) x ≤ 0 := by
  rw [maskRate,advect,mask_derivative,← mul_add,← mul_add]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr smoothTransition.monotone.deriv_nonneg)
    (mul_nonneg (frequency_pos hD hn).le (quadratic_outward hb hB χ t x))


theorem mask_transport (hD : 0 < D) (hn : 1 ≤ n) (hb : b^2 ≤ 2*G)
    (hB : 1 ≤ B) (ht : t ∈ Icc (0:ℝ) 1) (i : ℕ) (χ : ℝ)
    (U : Point → Point) (hu : ‖U x - drift χ b x‖ ≤ H)
    (hc : 66*rampCost*n*H ≤ D) :
    maskRate D n i t B (2*χ*B-G) x + advect U (mask D n i t B) x ≤ 1 := by
  have hp := zero_lt_one.trans_le rampCost_one
  have hd := (mask_fderiv hD hn ht hB i x _).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [map_sub,div_mul_eq_mul_div] at hd
  have hv := (le_abs_self _).trans (hd.trans ((div_le_one hD).mpr hc))
  have hk := mask_affine hD hn hb hB i χ t x
  unfold advect at hk ⊢
  linarith only [hv,hk]

end GsqgSingular.BareGlue
