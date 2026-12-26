/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeExpansion

@[expose] public section

/-!
# Geometric bounds for omitted degrees and spatial frequencies

The degree error is independent of every mesh and cap. It applies
equally to the derivative in operator norm, with the same radius gap.
The bound on omitted frequencies is taken after the sum over all input
tuples. A finite cap affects only this latter exponential gain.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal

namespace Series

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {p : FormalMultilinearSeries ℂ X Y} {m : ℕ} {B A R : ℝ} {x : X}

theorem Bound.degree_tail (hp : Bound p m B A) (hR : 0 < R) (hr : A*R < 1)
    (hx : ‖x‖ ≤ R) (d : ℕ) :
    ‖p.sum x - ∑ n ∈ Finset.range d, p n (fun _ => x)‖ ≤
      (‖x‖ / R)^d * majorant m B A R := by
  let f := fun n : ℕ => B * (n + 1 : ℝ)^m * (A*R)^n
  let q := ‖x‖ / R
  have hA := hp.A_nonneg
  have hB := hp.B_nonneg
  have hf : Summable f := summable_majorant m B hB (mul_nonneg hA hR.le) hr
  have hno (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have hq : 0 ≤ q := div_nonneg (norm_nonneg _) hR.le
  have hq' : q ≤ 1 := (div_le_one hR).mpr hx
  have h (n : ℕ) : ‖p (n+d) (fun _ => x)‖ ≤ q^d * f (n+d) := by
    refine ((p (n+d)).le_opNorm _).trans ?_
    rw [Fin.prod_const]
    refine (mul_le_mul_of_nonneg_right (hp.coeff (n+d)) (pow_nonneg (norm_nonneg _) _)).trans ?_
    calc
      _ = q^(n+d) * f (n+d) := by
        unfold f q
        rw [mul_pow A R, div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq hq' (Nat.le_add_left d n)) (hno _)
  have hfs := ((summable_nat_add_iff d).mpr hf).mul_left (q^d)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hfs
  have hx' := hp.in_radius ((mul_le_mul_of_nonneg_left hx hA).trans_lt hr)
  have ha := (hasSum_nat_add_iff' d).mpr (p.hasSum (x := x) (by simpa using hx'))
  rw [← ha.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum h hfs).trans ?_)
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
  change (∑' n, f (n+d)) ≤ ∑' n, f n
  rw [← hf.sum_add_tsum_nat_add d]
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => hno _))

theorem Bound.derivative_tail (hp : Bound p m B A) (hR : 0 < R) (hr : A*R < 1)
    (hx : ‖x‖ ≤ R) (d : ℕ) :
    ‖fderiv ℂ p.sum x - ∑ n ∈ Finset.range d, p.derivSeries n (fun _ => x)‖ ≤
      (‖x‖ / R)^d * majorant (m+1) (B*2^m*A) A R := by
  rw [FormalMultilinearSeries.fderiv_sum
    (hp.in_radius ((mul_le_mul_of_nonneg_left hx hp.A_nonneg).trans_lt hr))]
  exact hp.deriv.degree_tail hR hr hx d

end Series

namespace Capped
open VerticalJet
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W V : Weights T} {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {a b d R r : ℝ}

theorem Expansion.high_lipschitz (F : Expansion G W E m b a)
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hω : ∀ t, V.ω t ≤ W.ω t)
    (hρ : ∀ t, V.ρ t + d ≤ W.ρ t) (hw : ∀ t, W.w t ≤ V.w t)
    (hr : a*r < 1) {x y : Space G K W E m} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(high G K hd hR hω hρ hw).map E m ((F.series K).sum x - (F.series K).sum y)‖ ≤
      Real.exp (-(d * height K R)) *
        (Series.majorant (m+1) (b * 2^m * a) a r * ‖x-y‖) :=
  ((high G K hd hR hω hρ hw).sum_bound _).trans
    (mul_le_mul_of_nonneg_left (F.lipschitz hr hx hy) (Real.exp_pos _).le)

end Capped
end GsqgSingular.Horizontal
