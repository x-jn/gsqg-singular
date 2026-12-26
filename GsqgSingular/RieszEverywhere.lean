/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszUError
public import GsqgSingular.RieszGParameter
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Pointwise convergence of the frozen image sums

These statements are for every point of every period L > 10.
The unbounded block still follows the specified convention at its
diagonal. No singular horizontal integral is evaluated there.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace GsqgSingular.Riesz

variable {q ε L k x y R : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem base_diff (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hx : R ≤ x) (hy : R ≤ y) :
    ‖Band.base q x - Band.base q y‖ ≤ Band.d q * R^(-q-1) * ‖x-y‖ := by
  have hd := Band.d_pos hq
  have hu (t : ℝ) (ht : t ∈ Ici R) :=
    (hasDerivAt_rpow_const (p:=-q) (Or.inl (hR.trans_le ht).ne')).const_mul (Band.d q)
  have hb (t : ℝ) (ht : t ∈ Ici R) :
      ‖Band.d q * (-q * t^(-q-1))‖ ≤ Band.d q * R^(-q-1) := by
    have hp := hR.trans_le ht
    rw [norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg hd.le,Real.norm_of_nonneg hq.1.le,
      Real.norm_of_nonneg (rpow_pos_of_pos hp _).le]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (by positivity) hq.2.le).trans
        (rpow_le_rpow_of_nonpos hR ht (by linarith [hq.1]))) hd.le
  rw [Band.base_eq (hR.trans_le hx),Band.base_eq (hR.trans_le hy),
    div_eq_mul_inv,div_eq_mul_inv,← rpow_neg (hR.trans_le hx).le,← rpow_neg (hR.trans_le hy).le]
  exact (convex_Ici R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hu t ht).hasDerivWithinAt) hb hy hx

private theorem abs_source (he : ε ≤ 1/4) {z : ℝ} (hz : z ∈ Band.I ε) :
    |z| ≤ 5/4 := by
  change 1-ε ≤ z ∧ z ≤ 1+ε at hz
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem U_decay (hq : q ∈ Ioo (0:ℝ) 1) (he : ε ≤ 1/4) (p : Band.Profile ε ν)
    (hy : 4 ≤ |y|) :
    ‖Band.U ν q y‖ ≤ 3*Band.d q*(|y|/2)^(-q-1) := by
  have h : ∀ᵐ z ∂ν, ‖pair q z y‖ ≤ 3*Band.d q*(|y|/2)^(-q-1) := by
    filter_upwards [p.strip] with z hz
    have ht := abs_source he hz
    have hs : |y|/2 ≤ |y-z| := by linarith [abs_sub_abs_le_abs_sub y z]
    have hu : |y|/2 ≤ |y+z| := by
      have hh := abs_sub_abs_le_abs_sub y (-z)
      rw [abs_neg,sub_neg_eq_add] at hh
      linarith
    have hv : ‖|y-z| - |y+z|‖ ≤ 3 := by
      rw [Real.norm_eq_abs]
      apply (abs_abs_sub_abs_le_abs_sub _ _).trans
      rw [show y-z-(y+z)=-(z+z) by ring,abs_neg]
      exact (abs_add_le _ _).trans (by linarith)
    have hd := Band.d_pos hq
    have hp : 0 < |y|/2 := by linarith
    exact (base_diff hq hp hs hu).trans
      ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring))
  simpa [Band.U,pair] using norm_integral_le_of_norm_le_const h

private theorem fold_absolute {f : ℝ → ℝ} {b : ℤ → ℝ} (hL : 10 < L)
    (hb : Summable b) (hb₀ : 0 ≤ b 0)
    (H : ∀ t : ℝ, ∀ j : ℤ, 1 ≤ |(j:ℝ)| → 5*|(j:ℝ)| ≤ |t| → ‖f t‖ ≤ b j)
    (y : ℝ) : Summable (fun j : ℤ => ‖f (y+(j:ℝ)*L)‖) := by
  have hL' : 0 < L := by linarith
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ioc hL' y (-(L/2))
  rw [zsmul_eq_mul,show -(L/2)+L=L/2 by ring] at hi
  let t := y - (i:ℝ)*L
  have ht : |t| ≤ L/2 := abs_le.mpr ⟨hi.1.le,hi.2⟩
  have h0 : Summable (fun j : ℤ => if j = 0 then ‖f t‖ else 0) :=
    (hasSum_ite_eq _ _).summable
  have hs : Summable (fun j : ℤ => ‖f (t+(j:ℝ)*L)‖) := by
    refine (h0.add hb).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    by_cases hj : j = 0
    · subst j
      simp only [Int.cast_zero,zero_mul,add_zero,ite_true]
      exact le_add_of_nonneg_right hb₀
    rw [ite_eq_right hj,zero_add]
    have hj' : 1 ≤ |(j:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |j| from abs_pos.mpr hj)
    refine H _ j hj' ?_
    have hd : |(j:ℝ)*L| ≤ |t+(j:ℝ)*L| + |t| := by
      simpa using abs_sub (t+(j:ℝ)*L) t
    rw [abs_mul,abs_of_pos hL'] at hd
    linarith only [hd,ht,mul_le_mul_of_nonneg_left hL.le (abs_nonneg (j:ℝ)),
      mul_le_mul_of_nonneg_right hj' hL'.le]
  refine ((Equiv.addLeft i).summable_iff.mpr hs).congr fun j => ?_
  simp only [Function.comp_apply,Equiv.coe_addLeft,Int.cast_add,t]
  rw [show y-(i:ℝ)*L+((i:ℝ)+j)*L=y+j*L by ring]

theorem U_summable (hq : q ∈ Ioo (0:ℝ) 1) (he : ε ≤ 1/4) (p : Band.Profile ε ν)
    (hL : 10 < L) (y : ℝ) :
    Summable (fun j : ℤ => ‖Band.U ν q (y+(j:ℝ)*L)‖) := by
  have hs : Summable (fun j : ℤ => |(j:ℝ)|^(-q-1)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using (Real.summable_nat_rpow.mpr (show -q-1 < -1 by linarith [hq.1]))
  have hd := Band.d_pos hq
  refine fold_absolute hL (hs.mul_left (3*Band.d q)) (by positivity) ?_ y
  intro t j hj ht
  exact (U_decay hq he p (by linarith : 4 ≤ |t|)).trans
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith [hq.1])) (by positivity))

theorem block_summable (hq : q ∈ Ioo (0:ℝ) 1) (hk : k ≠ 0) (hL : 10 < L) (y : ℝ) :
    Summable (fun j : ℤ => ‖block q k (y+(j:ℝ)*L)‖) := by
  have hs : Summable (fun j : ℤ => exp (|(j:ℝ)| * -|k|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hk)))
  have hd := Band.d_pos hq
  refine fold_absolute hL (hs.mul_right (Band.d q)) (by positivity) ?_ y
  intro t j hj ht
  have ht' : 0 < |t| := by linarith
  rw [Real.norm_of_nonneg (block_nonneg hq _ _)]
  refine (G_exp_le hq |k| ht').trans (mul_le_mul (exp_le_exp.mpr ?_) ?_
    (Band.base_nonneg hq (half_pos ht').le) (by positivity))
  · linarith only [mul_le_mul_of_nonneg_left
      (show 2*|(j:ℝ)| ≤ |t| by linarith) (abs_nonneg k)]
  · rw [Band.base_eq (half_pos ht')]
    exact div_le_self hd.le (Real.one_le_rpow (by linarith) hq.1.le)

theorem periodicU_series (hq : q ∈ Ioo (0:ℝ) 1) (he : ε ≤ 1/4) (p : Band.Profile ε ν)
    (hL : 10 < L) (y : ℝ) :
    HasSum (fun j : ℤ => Band.U ν q (y+(j:ℝ)*L)) (periodicU ν q L y) :=
  (U_summable hq he p hL y).of_norm.hasSum

theorem periodicBlock_series (hq : q ∈ Ioo (0:ℝ) 1) (hk : k ≠ 0) (hL : 10 < L) (y : ℝ) :
    HasSum (fun j : ℤ => block q k (y+(j:ℝ)*L)) (periodicBlock q L k y) :=
  (block_summable hq hk hL y).of_norm.hasSum

end GsqgSingular.Riesz
