/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPointwise
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# The complex sum of noncentral images

Subtract the value of each power at the lattice vector before summing.
The principal power is used only in the right half plane except at real
lattice points, where its assigned value agrees with the real definition.
All complex squares are algebraic squares.
-/

noncomputable section
open Set Real Filter
open scoped Topology
namespace GsqgSingular.Riesz

variable {α A : ℝ} {x y : ℂ} {j : Mode}

def tile (z : ℂ) : Prop := |z.re| ≤ 4 ∧ |z.im| ≤ 1/2

theorem tile_zero : tile 0 := by norm_num [tile]

def cSquare (j : Mode) (x y : ℂ) :=
  (x+((lattice j).1:ℂ))^2 + (y+((lattice j).2:ℂ))^2

def cPlane (α : ℝ) (j : Mode) (x y : ℂ) :=
  (GraphKernel.greenConstant α:ℂ) * (cSquare j x y) ^ ((-α/2:ℝ):ℂ)

def cImage (α : ℝ) (j : Mode) (x y : ℂ) :=
  cPlane α j x y - cPlane α j 0 0

private theorem coord_far (hx : tile x) (n : ℤ) :
    2 * |(n:ℝ)| ≤ |x.re+2*π*n| := by
  by_cases hn : n = 0
  · simp [hn]
  have h : 1 ≤ |(n:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |n| from abs_pos.mpr hn)
  have he : |2*π*(n:ℝ)| ≤ |x.re+2*π*n| + |x.re| := by
    simpa using abs_sub (x.re+2*π*(n:ℝ)) x.re
  rw [abs_mul,abs_of_pos two_pi_pos] at he
  linarith only [he,h,hx.1,mul_le_mul_of_nonneg_right pi_gt_three.le (abs_nonneg (n:ℝ))]

theorem cSquare_lower (hx : tile x) (hy : tile y) (hj : j ≠ 0) :
    1 + freq j ^ 2 ≤ (cSquare j x y).re := by
  have h₁ := pow_le_pow_left₀ (by positivity) (coord_far hx j.1) 2
  have h₂ := pow_le_pow_left₀ (by positivity) (coord_far hy j.2) 2
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hx.2 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) hy.2 2
  simp only [mul_pow,sq_abs] at h₁ h₂ h₃ h₄
  simp only [cSquare,pow_two,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.add_im,Complex.ofReal_im,add_zero,lattice]
  nlinarith only [h₁,h₂,h₃,h₄,one_le_freq hj,freq_sq j]

private theorem coord_near (hx : tile x) {a R : ℝ} (hr : 1 ≤ R)
    (ha : |a| ≤ 8*R) : ‖(x+(a:ℂ))^2-((a:ℂ))^2‖ ≤ 105*R := by
  have h : ‖x‖ ≤ 5 := (Complex.norm_le_abs_re_add_abs_im x).trans (by linarith [hx.1,hx.2])
  rw [sq_sub_sq,norm_mul,add_sub_cancel_right]
  have hh := (norm_add_le (x+(a:ℂ)) (a:ℂ)).trans
    (add_le_add_left (norm_add_le x (a:ℂ)) _)
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by linarith)

theorem cSquare_diff (hx : tile x) (hy : tile y) (hj : j ≠ 0) :
    ‖cSquare j x y - cSquare j 0 0‖ ≤ 210 * √(1 + freq j ^ 2) := by
  have h : freq j ≤ √(1+freq j^2) := le_sqrt_of_sq_le (by linarith)
  have ht := (one_le_freq hj).trans h
  have hv (n : ℤ) (hn : |(n:ℝ)| ≤ freq j) : |2*π*(n:ℝ)| ≤ 8*√(1+freq j^2) := by
    rw [abs_mul,abs_of_pos two_pi_pos]
    linarith only [mul_le_mul_of_nonneg_right pi_le_four (abs_nonneg (n:ℝ)),hn,h]
  simp only [cSquare,zero_add,add_sub_add_comm,lattice]
  exact (norm_add_le _ _).trans ((add_le_add
    (coord_near hx ht (hv j.1 (abs_fst_le_freq j)))
    (coord_near hy ht (hv j.2 (abs_snd_le_freq j)))).trans_eq (by ring))

theorem cpow_diff (ha : 1 < α) (hb : α < 2)
    (hA : 0 < A) (hx : A ≤ x.re) (hy : A ≤ y.re) :
    ‖x^((-α/2:ℝ):ℂ) - y^((-α/2:ℝ):ℂ)‖ ≤ A^(-α/2-1) * ‖x-y‖ := by
  let p := (-α/2:ℝ)
  have hd (u : ℂ) (hu : u ∈ {w : ℂ | A ≤ w.re}) :=
    (Complex.hasStrictDerivAt_cpow_const (x:=u) (c:=(p:ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hA.trans_le hu)))).hasDerivAt
  apply (convex_halfSpace_re_ge A).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) _ hy hx
  intro u hu
  have hu' := (show A ≤ u.re from hu).trans (Complex.re_le_norm _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_cpow_real]
  have hp : |p| ≤ 1 := abs_le.mpr ⟨by unfold p; linarith,by unfold p; linarith⟩
  exact (mul_le_of_le_one_left (by positivity) hp).trans
    (rpow_le_rpow_of_nonpos hA hu' (by unfold p; linarith))

theorem cImage_bound (ha : 1 < α) (hb : α < 2)
    (hx : tile x) (hy : tile y) (hj : j ≠ 0) :
    ‖cImage α j x y‖ ≤ 10 * imageWeight α j := by
  have hc := GraphKernel.greenConstant_pos ha hb
  have hp : 0 < 1+freq j^2 := by positivity
  have h := cpow_diff ha hb hp (cSquare_lower hx hy hj)
    (cSquare_lower tile_zero tile_zero hj)
  rw [cImage,cPlane,cPlane,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]
  refine (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left (cSquare_diff hx hy hj) (by positivity))) hc.le).trans ?_
  rw [imageWeight,Real.sqrt_eq_rpow,mul_left_comm ((1+freq j^2)^(-α/2-1)) (210:ℝ),
    ← rpow_add hp,show -α/2-1+(1/2:ℝ) = -((α+1)/2) by ring]
  have hπ : 210 ≤ 10*(12*π) := by linarith [pi_gt_three]
  convert mul_le_mul_of_nonneg_right hπ
    (show 0 ≤ GraphKernel.greenConstant α * (1+freq j^2)^(-((α+1)/2)) by positivity)
      using 1 <;> ring

end GsqgSingular.Riesz
