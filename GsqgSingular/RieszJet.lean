/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPointwise
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# Vertical derivatives of the periodic correction

On each vertical line in the closed horizontal cell all the derivatives
of the noncentral image series are locally uniform in the vertical
variable. A single summable lattice weight works in every order.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α r v : ℝ} {j : Mode}

private theorem in_cell (hr : |r| ≤ π) (hv : |v| ≤ π) : (r,v) ∈ cell :=
  ⟨⟨(abs_le.mp hr).1,(abs_le.mp hv).1⟩,⟨(abs_le.mp hr).2,(abs_le.mp hv).2⟩⟩

private theorem origin_mem : (0:Point) ∈ cell := by
  exact in_cell (by simpa using pi_pos.le) (by simpa using pi_pos.le)

private theorem image_radius (hr : |r| ≤ π) (hv : |v| ≤ π) (hj : j ≠ 0) :
    1+freq j^2 ≤ PV.radius (r+(lattice j).1,v+(lattice j).2)^2 := by
  rw [GraphKernel.radius_sq]
  exact image_sq_lower (in_cell hr hv) hj

private theorem image_ne (hr : |r| ≤ π) (hv : |v| ≤ π) (hj : j ≠ 0) :
    (r+(lattice j).1,v+(lattice j).2) ≠ (0,0) := by
  intro h
  have hl := image_radius hr hv hj
  rw [h,GraphKernel.radius_sq] at hl
  nlinarith [sq_nonneg (freq j)]

private theorem radius_pow {R : ℝ} (ha : 1 < α) (hR : 0 ≤ R) (hs : 1+freq j^2 ≤ R^2)
    {n : ℕ} (hn : 1 ≤ n) :
    R ^ (-α-(n:ℝ)) ≤ (1+freq j^2) ^ (-((α+1)/2)) := by
  have hN : (1:ℝ) ≤ R := by nlinarith [sq_nonneg (freq j)]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ R ^ (-(α+1)) := rpow_le_rpow_of_exponent_le hN (by linarith)
    _ = (R ^ 2) ^ (-((α+1)/2)) := by
      rw [← rpow_natCast_mul hR,show (↑(2:ℕ):ℝ) * (-((α+1)/2)) = -(α+1) by norm_num; ring]
    _ ≤ _ := rpow_le_rpow_of_nonpos (by positivity) hs (by linarith)

private def imageJet (α r : ℝ) : ℕ → Mode → ℝ → ℝ
  | 0, j, v => otherImages α (r,v) 0 j
  | n+1, j, v => if j = 0 then 0 else iteratedDeriv (n+1)
      (G α (r+(lattice j).1)) (v+(lattice j).2)

private theorem imageJet_bound (ha : 1 < α) (hb : α < 2) (hr : |r| ≤ π) (hv : |v| ≤ π)
    (n : ℕ) (j : Mode) :
    ‖imageJet α r (n+1) j v‖ ≤ (↑((n+1).factorial) * 4^(n+1)) * imageWeight α j := by
  have hc := GraphKernel.greenConstant_pos ha hb
  rw [imageJet]
  by_cases hj : j = 0
  · rw [ite_eq_left hj,norm_zero]
    exact mul_nonneg (by positivity) (imageWeight_nonneg ha hb _)
  rw [ite_eq_right hj,Real.norm_eq_abs]
  apply le_trans (GraphKernel.vertical_bound (n+1) (zero_lt_one.trans ha) hb hc.le (image_ne hr hv hj))
  have hp := radius_pow ha (PV.radius_nonneg _) (image_radius hr hv hj)
    (show 1 ≤ n+1 by omega)
  apply le_trans (mul_le_mul_of_nonneg_left hp (by positivity))
  unfold imageWeight
  have he : (4:ℝ) ≤ 12*π := by linarith [two_le_pi]
  convert mul_le_mul_of_nonneg_right he
    (show 0 ≤ GraphKernel.greenConstant α * (↑((n+1).factorial) * 4^(n+1)) *
      (1+freq j^2) ^ (-((α+1)/2)) by positivity) using 1 <;> ring

private theorem imageJet_deriv (α : ℝ) (hr : |r| ≤ π) (hv : |v| ≤ π) (n : ℕ) (j : Mode) :
    HasDerivAt (imageJet α r n j) (imageJet α r (n+1) j v) v := by
  change HasDerivAt (fun t => imageJet α r n j t) (imageJet α r (n+1) j v) v
  by_cases hj : j = 0
  · cases n <;> simpa [imageJet,otherImages,hj] using hasDerivAt_const v (0:ℝ)
  have hd := (GraphKernel.potential_iterated_differentiable α (GraphKernel.greenConstant α)
    n (image_ne hr hv hj)).hasDerivAt
  have he := hd.comp v ((hasDerivAt_id' v).add_const (lattice j).2)
  rw [mul_one] at he
  cases n with
  | zero =>
    have hh := he.sub_const (plane α (0+lattice j))
    simp only [imageJet,otherImages,hj,imagePair,plane,G,Function.comp_def,iteratedDeriv_succ,
      ite_false,Prod.fst_add,Prod.snd_add,iteratedDeriv_zero] at hh ⊢
    exact hh
  | succ n =>
    simp only [imageJet,hj,Function.comp_def,iteratedDeriv_succ,ite_false] at he ⊢
    exact he

private theorem imageJet_summable (ha : 1 < α) (hb : α < 2) (hr : |r| ≤ π) (hv : |v| ≤ π)
    (n : ℕ) : Summable (fun j => imageJet α r n j v) := by
  cases n with
  | zero => exact otherImages_summable ha hb (in_cell hr hv) origin_mem
  | succ n =>
    exact ((imageWeight_summable ha).mul_left ((↑((n+1).factorial):ℝ) * 4^(n+1))).of_norm_bounded
      (imageJet_bound ha hb hr hv n)

private def sumJet (α r : ℝ) (n : ℕ) (v : ℝ) := ∑' j, imageJet α r n j v

private theorem sumJet_deriv (ha : 1 < α) (hb : α < 2) (hr : |r| ≤ π) (hv : |v| < π)
    (n : ℕ) : HasDerivAt (sumJet α r n) (sumJet α r (n+1) v) v := by
  apply hasDerivAt_tsum_of_isPreconnected (g:=imageJet α r n) (g':=imageJet α r (n+1))
    (y₀:=v) ((imageWeight_summable ha).mul_left ((↑((n+1).factorial):ℝ) * 4^(n+1)))
    (show IsOpen (Ioo (-π) π) from isOpen_Ioo) (convex_Ioo (-π) π).isPreconnected
  · exact fun j t ht => imageJet_deriv α hr (abs_lt.mpr ht).le n j
  · exact fun j t ht => imageJet_bound ha hb hr (abs_lt.mpr ht).le n j
  · exact abs_lt.mp hv
  · exact imageJet_summable ha hb hr hv.le n
  · exact abs_lt.mp hv

/-- The difference of the two kernels, with matching conventions at zero. -/
def correction (α r v : ℝ) := periodicGreen α (r,v) - G α r v

private theorem correction_eq (ha : 1 < α) (hb : α < 2) (hr : |r| ≤ π) (hv : |v| ≤ π) :
    correction α r v = correction α 0 0 + sumJet α r 0 v := by
  have he := periodicGreen_diff ha hb (in_cell hr hv) origin_mem
  change periodicGreen α (r,v) - plane α (r,v) =
    (periodicGreen α 0 - plane α 0) + ∑' j, otherImages α (r,v) 0 j
  linarith only [he]

private theorem correction_first (ha : 1 < α) (hb : α < 2) (hr : |r| ≤ π) (hv : |v| < π) :
    HasDerivAt (correction α r) (sumJet α r 1 v) v := by
  apply ((sumJet_deriv ha hb hr hv 0).const_add (correction α 0 0)).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with t ht
  exact correction_eq ha hb hr (le_of_lt ht)

private theorem correction_succ (ha : 1 < α) (hb : α < 2) (hr : |r| ≤ π)
    (n : ℕ) (hv : |v| < π) :
    iteratedDeriv (n+1) (correction α r) v = sumJet α r (n+1) v := by
  induction n generalizing v with
  | zero => simpa [iteratedDeriv_succ] using (correction_first ha hb hr hv).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (sumJet_deriv ha hb hr hv (n+1)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with t ht
    exact ih ht

theorem correction_hasDerivAt (ha : 1 < α) (hb : α < 2) (hr : |r| ≤ π) (hv : |v| < π)
    (n : ℕ) :
    HasDerivAt (iteratedDeriv n (correction α r)) (iteratedDeriv (n+1) (correction α r) v) v := by
  rw [correction_succ ha hb hr n hv]
  cases n with
  | zero => simpa only [iteratedDeriv_zero] using correction_first ha hb hr hv
  | succ n =>
    apply (sumJet_deriv ha hb hr hv (n+1)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with t ht
    exact correction_succ ha hb hr n ht

def correctionConstant (α : ℝ) :=
  |correction α 0 0| + (1+π) * ∑' j, imageWeight α j

theorem correctionConstant_nonneg (ha : 1 < α) (hb : α < 2) : 0 ≤ correctionConstant α :=
  add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (tsum_nonneg (imageWeight_nonneg ha hb)))

theorem correction_bound (ha : 1 < α) (hb : α < 2) (hr : |r| ≤ π) (hv : |v| < π) (n : ℕ) :
    |iteratedDeriv n (correction α r) v| ≤
      correctionConstant α * 4^n * n.factorial := by
  have hp : 0 ≤ ∑' j, imageWeight α j := tsum_nonneg (imageWeight_nonneg ha hb)
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
    have hx : ‖(r,v) - (0:Point)‖ ≤ π := by
      rw [sub_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le hr hv.le
    have he : |correction α r v - correction α 0 0| ≤ π * ∑' j, imageWeight α j :=
      (correction_lipschitz ha hb (in_cell hr hv.le) origin_mem).trans
        (mul_le_mul_of_nonneg_right hx hp)
    unfold correctionConstant
    linarith only [he,abs_sub_abs_le_abs_sub (correction α r v) (correction α 0 0),hp]
  | succ n =>
    rw [correction_succ ha hb hr _ hv,← Real.norm_eq_abs,sumJet]
    have hs := (imageJet_summable ha hb hr hv.le (n+1)).norm
    refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
      (imageJet_bound ha hb hr hv.le n) ((imageWeight_summable ha).mul_left _)).trans ?_)
    rw [tsum_mul_left]
    have hc : (∑' j, imageWeight α j) ≤ correctionConstant α := by
      unfold correctionConstant
      linarith only [mul_nonneg pi_pos.le hp,abs_nonneg (correction α 0 0)]
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)

end GsqgSingular.Riesz
