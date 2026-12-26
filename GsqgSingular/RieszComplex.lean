/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszComplexBound

@[expose] public section

/-!
# The normalized periodic Green kernel in a complex tube

Absolute summation of the subtracted images gives one holomorphic
function which equals the actual periodic kernel on real points. The
horizontal seam identity is proved by reindexing absolutely convergent
differences, including at the two ends of a complex contour.
-/

noncomputable section

open Set Real Filter
open scoped Topology
namespace GsqgSingular.Riesz

variable {α δ : ℝ} {x y u v : ℂ} {j : Mode}

def complexGreen (α : ℝ) (x y : ℂ) :=
  (periodicGreen α 0:ℂ) + ∑' j, cImage α j x y

theorem cPlane_real (α : ℝ) (j : Mode) (r v : ℝ) :
    cPlane α j r v = (plane α ((r,v)+lattice j):ℂ) := by
  unfold cPlane cSquare plane G GraphKernel.potential
  simp only [Prod.fst_add,Prod.snd_add,Complex.ofReal_mul,
    Complex.ofReal_cpow (show 0 ≤ (r+(lattice j).1)^2+(v+(lattice j).2)^2 by positivity),
    Complex.ofReal_add,Complex.ofReal_pow]

theorem complexGreen_real (ha : 1 < α) (hb : α < 2) {r v : ℝ}
    (hr : |r| ≤ π) (hv : |v| ≤ π) :
    complexGreen α r v = (periodicGreen α (r,v):ℂ) := by
  have hz : (r,v) ∈ cell := ⟨⟨(abs_le.mp hr).1,(abs_le.mp hv).1⟩,
    ⟨(abs_le.mp hr).2,(abs_le.mp hv).2⟩⟩
  have h₀ : (0:Point) ∈ cell := ⟨⟨neg_nonpos.mpr pi_pos.le,neg_nonpos.mpr pi_pos.le⟩,
    ⟨pi_pos.le,pi_pos.le⟩⟩
  have hs := imagePair_sum_of (otherImages_summable ha hb hz h₀)
  rw [← periodicGreen_diff ha hb hz h₀] at hs
  have he (k : Mode) : cImage α k r v = (imagePair α (r,v) 0 k:ℂ) := by
    rw [cImage,cPlane_real,show cPlane α k 0 0 = (plane α (0+lattice k):ℂ) by
      simpa only [Complex.ofReal_zero,show ((0,0):Point) = 0 by rfl] using cPlane_real α k 0 0,imagePair,Complex.ofReal_sub]
  simp only [complexGreen,he,← Complex.ofReal_tsum,hs.tsum_eq,Complex.ofReal_sub]
  ring

theorem cImage_summable (ha : 1 < α) (hb : α < 2)
    (hx : tile x) (hy : tile y) : Summable (fun j => cImage α j x y) := by
  have h := (hasSum_ite_eq (0:Mode) ‖cImage α 0 x y‖).summable.add
    ((imageWeight_summable ha).mul_left 10)
  refine h.of_norm_bounded fun j => ?_
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_left (rfl : (0:Mode) = 0)]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (imageWeight_nonneg ha hb _))
  rw [ite_eq_right hj,zero_add]
  exact cImage_bound ha hb hx hy hj

theorem complexGreen_diff (ha : 1 < α) (hb : α < 2)
    (hx : tile x) (hy : tile y) (hu : tile u) (hv : tile v) :
    complexGreen α x y - complexGreen α u v =
      ∑' j, (cPlane α j x y - cPlane α j u v) := by
  rw [complexGreen,complexGreen,add_sub_add_left_eq_sub,
    ← (cImage_summable ha hb hx hy).tsum_sub (cImage_summable ha hb hu hv)]
  simp only [cImage,sub_sub_sub_cancel_right]

theorem complexGreen_seam (ha : 1 < α) (hb : α < 2)
    {t : ℝ} (ht : |t| ≤ 1/2) (hy : tile y) :
    complexGreen α ((π:ℂ)+(t:ℂ)*Complex.I) y =
      complexGreen α ((-π:ℝ)+(t:ℂ)*Complex.I) y := by
  have ht' (r : ℝ) (hr : |r| ≤ π) : tile ((r:ℂ)+(t:ℂ)*Complex.I) := by
    simpa [tile] using And.intro (hr.trans pi_le_four) ht
  have hr' (r : ℝ) (hr : |r| ≤ π) : tile (r:ℂ) := by
    norm_num [tile]
    exact hr.trans pi_le_four
  have hp : |π| ≤ π := (abs_of_pos pi_pos).le
  have hm : |-π| ≤ π := by rwa [abs_neg]
  have he : complexGreen α (π:ℂ) 0 = complexGreen α ((-π:ℝ):ℂ) 0 := by
    have h := periodicGreen_periodic ha hb (-π,0) (1,0)
    rw [show (-π,0)+lattice (1,0) = (π,0) by ext <;> simp [lattice]; ring] at h
    simpa using (complexGreen_real ha hb hp (v:=0) (by simp [pi_pos.le])).trans
      ((congrArg Complex.ofReal h).trans (complexGreen_real ha hb hm (v:=0) (by simp [pi_pos.le])).symm)
  suffices h : complexGreen α ((π:ℂ)+(t:ℂ)*Complex.I) y - complexGreen α (π:ℂ) 0 =
      complexGreen α ((-π:ℝ)+(t:ℂ)*Complex.I) y - complexGreen α ((-π:ℝ):ℂ) 0 by
    rw [he] at h
    exact sub_left_inj.mp h
  rw [complexGreen_diff ha hb (ht' _ hp) hy (hr' _ hp) tile_zero,
    complexGreen_diff ha hb (ht' _ hm) hy (hr' _ hm) tile_zero]
  rw [← (Equiv.addLeft ((1,0):Mode)).tsum_eq (fun j =>
    cPlane α j ((-π:ℝ)+(t:ℂ)*Complex.I) y - cPlane α j ((-π:ℝ):ℂ) 0)]
  refine tsum_congr fun j => ?_
  simp only [Equiv.coe_addLeft,cPlane,cSquare,lattice,Prod.fst_add,Prod.snd_add]
  push_cast
  ring_nf

structure Tube (δ : ℝ) (x y : ℂ) : Prop where
  left : tile x
  right : tile y
  gap : (δ/16)^2 ≤ (x^2+y^2).re

theorem Tube.pos (hδ : 0 < δ) (h : Tube δ x y) (j : Mode) :
    0 < (cSquare j x y).re := by
  by_cases hj : j = 0
  · subst j
    simpa [cSquare,lattice] using lt_of_lt_of_le (by positivity) h.gap
  exact lt_of_lt_of_le (by positivity) (cSquare_lower h.left h.right hj)

def majorant (α δ : ℝ) (j : Mode) :=
  (if j = 0 then 256*GraphKernel.greenConstant α*δ^(-α) else 0) + 10 * imageWeight α j

theorem majorant_sum (ha : 1 < α) (δ : ℝ) :
    HasSum (majorant α δ)
      (256*GraphKernel.greenConstant α*δ^(-α) + 10 * ∑' j, imageWeight α j) :=
  (hasSum_ite_eq _ _).add ((imageWeight_summable ha).hasSum.mul_left 10)

theorem cImage_majorant (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (h : Tube δ x y) (j : Mode) : ‖cImage α j x y‖ ≤ majorant α δ j := by
  by_cases hj : j = 0
  · subst j
    rw [majorant,ite_eq_left (rfl : (0:Mode) = 0)]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (imageWeight_nonneg ha hb _))
    have hz : cPlane α 0 0 0 = 0 := by
      simp [cPlane,cSquare,lattice,show α ≠ 0 by linarith]
    have hc := GraphKernel.greenConstant_pos ha hb
    rw [cImage,hz,sub_zero,cPlane,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le,
      Complex.norm_cpow_real]
    have hp : (δ/16)^2 ≤ ‖cSquare 0 x y‖ := by
      simpa [cSquare,lattice] using h.gap.trans (Complex.re_le_norm _)
    have hh := rpow_le_rpow_of_nonpos (by positivity) hp (show -α/2 ≤ 0 by linarith)
    rw [← rpow_natCast_mul (by positivity : 0 ≤ δ/16),
      show (↑(2:ℕ):ℝ)*(-α/2) = -α by norm_num; ring,div_rpow hδ.le (by norm_num),
      rpow_neg (by norm_num : (0:ℝ) ≤ 16),div_inv_eq_mul] at hh
    have h16 : (16:ℝ)^α ≤ 256 :=
      (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16) hb.le).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left h16 (by positivity))) hc.le).trans_eq (by ring)
  rw [majorant,ite_eq_right hj,zero_add]
  exact cImage_bound ha hb h.left h.right hj

def complexConstant (α : ℝ) :=
  |periodicGreen α 0| + 256*GraphKernel.greenConstant α + 10 * ∑' j, imageWeight α j

theorem complexConstant_pos (ha : 1 < α) (hb : α < 2) : 0 < complexConstant α := by
  have hc := GraphKernel.greenConstant_pos ha hb
  have ht : 0 ≤ ∑' j, imageWeight α j := tsum_nonneg (imageWeight_nonneg ha hb)
  unfold complexConstant
  positivity

theorem complexGreen_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hd : δ ≤ 1) (h : Tube δ x y) :
    ‖complexGreen α x y‖ ≤ complexConstant α * δ^(-α) := by
  have hs := (cImage_summable ha hb h.left h.right).norm
  have ht := (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (cImage_majorant ha hb hδ h) (majorant_sum ha δ).summable).trans_eq
      (majorant_sum ha δ).tsum_eq)
  have hu : 1 ≤ δ^(-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hd (by linarith)
  have hv : 0 ≤ ∑' j, imageWeight α j := tsum_nonneg (imageWeight_nonneg ha hb)
  refine (norm_add_le _ _).trans ((add_le_add le_rfl ht).trans ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,complexConstant]
  linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (periodicGreen α 0)),
    mul_le_mul_of_nonneg_left hu hv]

end GsqgSingular.Riesz
