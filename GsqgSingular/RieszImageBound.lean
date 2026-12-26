/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszNormalization
public import GsqgSingular.FlowH3
public import GsqgSingular.Symbol

@[expose] public section

/-!
# Summable translation bounds away from the central image

The radial difference gains a full power of lattice distance. This is
where α > 1 permits absolute summation of all first differences on a
closed cell, including the boundary.
-/

noncomputable section
open Set Filter MeasureTheory Real
namespace GsqgSingular.Riesz

variable {α N A B δ : ℝ} {z y : Point} {j : Mode}

def plane (α : ℝ) (z : Point) := G α z.1 z.2

private theorem pow_one_sided (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hN : 0 < N)
    (hA : N ≤ A) (hB : N ≤ B) :
    A ^ (-δ) - B ^ (-δ) ≤ |A-B| / (N * N ^ δ) := by
  have ha := hN.trans_le hA
  have hb := hN.trans_le hB
  by_cases hh : 0 ≤ A ^ (-δ) - B ^ (-δ)
  · apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (A ^ (-δ) - B ^ (-δ)) * (A * B ^ δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA (rpow_le_rpow hN.le hB hd)
          (by positivity) ha.le) hh
      _ = A * (A ^ (-δ) - B ^ (-δ)) * B ^ δ := by ring
      _ ≤ δ * (B-A) := (le_div_iff₀ (by positivity)).mp
        (radial_difference_le hd hd' ha hb)
      _ ≤ δ * |A-B| := mul_le_mul_of_nonneg_left (by linarith [neg_le_abs (A-B)]) hd
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hd'
  · exact (not_le.mp hh).le.trans (by positivity)

private theorem pow_diff (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hN : 0 < N)
    (hA : N ≤ A) (hB : N ≤ B) :
    |A ^ (-δ) - B ^ (-δ)| ≤ |A-B| / (N * N ^ δ) := by
  have hh := pow_one_sided hd hd' hN hB hA
  rw [abs_sub_comm B A] at hh
  exact abs_sub_le_iff.mpr ⟨pow_one_sided hd hd' hN hA hB,hh⟩

private theorem coord_lower {x : ℝ} (hx : |x| ≤ π) (n : ℤ) :
    (2:ℝ) * |(n:ℝ)| ≤ |x+2*π*n| := by
  by_cases hn : n = 0
  · simp [hn]
  have hi : (1:ℝ) ≤ |(n:ℝ)| := by
    have hh : (1:ℤ) ≤ |n| := abs_pos.mpr hn
    exact_mod_cast hh
  have he : |2*π*(n:ℝ)| ≤ |x+2*π*n| + |x| := by
    simpa using abs_sub (x+2*π*(n:ℝ)) x
  rw [abs_mul,abs_of_pos two_pi_pos] at he
  nlinarith only [he,hx,mul_le_mul_of_nonneg_right two_le_pi (abs_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left hi pi_pos.le]

theorem image_sq_lower (hz : z ∈ cell) (hj : j ≠ 0) :
    1 + freq j ^ 2 ≤ (z.1+(lattice j).1)^2 + (z.2+(lattice j).2)^2 := by
  have h₁ := pow_le_pow_left₀ (by positivity)
    (coord_lower (abs_le.mpr ⟨hz.1.1,hz.2.1⟩) j.1) 2
  have h₂ := pow_le_pow_left₀ (by positivity)
    (coord_lower (abs_le.mpr ⟨hz.1.2,hz.2.2⟩) j.2) 2
  simp only [mul_pow,sq_abs] at h₁ h₂
  change 1 + freq j ^ 2 ≤ (z.1 + 2*π*j.1)^2 + (z.2 + 2*π*j.2)^2
  nlinarith only [h₁,h₂,one_le_freq hj,freq_sq j]

private theorem coord_upper {x : ℝ} (hx : |x| ≤ π) {n : ℤ} (hn : |(n:ℝ)| ≤ freq j)
    (hj : j ≠ 0) : |x + 2*π*n| ≤ 3 * π * √(1+freq j^2) := by
  have hs : freq j ≤ √(1+freq j^2) :=
    le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos two_pi_pos]
  nlinarith only [hx,mul_le_mul_of_nonneg_left (hn.trans hs) pi_pos.le,
    mul_le_mul_of_nonneg_left ((one_le_freq hj).trans hs) pi_pos.le]

private theorem coord_sq_diff {a b : ℝ} {n : ℤ} (ha : |a| ≤ π) (hb : |b| ≤ π)
    (hn : |(n:ℝ)| ≤ freq j) (hj : j ≠ 0) (hab : |a-b| ≤ N) :
    |(a+2*π*n)^2 - (b+2*π*n)^2| ≤ N * (6 * π * √(1+freq j^2)) := by
  rw [sq_sub_sq,abs_mul]
  have hg := (abs_add_le _ _).trans
    (add_le_add (coord_upper ha hn hj) (coord_upper hb hn hj))
  rw [add_sub_add_right_eq_sub]
  rw [mul_comm N]
  exact mul_le_mul (by linarith only [hg]) hab (abs_nonneg _) (by positivity)

private theorem sq_diff (hz : z ∈ cell) (hy : y ∈ cell) (hj : j ≠ 0) :
    |((z.1+(lattice j).1)^2 + (z.2+(lattice j).2)^2) -
      ((y.1+(lattice j).1)^2 + (y.2+(lattice j).2)^2)| ≤
        ‖z-y‖ * (12 * π * √(1+freq j^2)) := by
  have h₁ := coord_sq_diff (abs_le.mpr ⟨hz.1.1,hz.2.1⟩)
    (abs_le.mpr ⟨hy.1.1,hy.2.1⟩) (abs_fst_le_freq j) hj
    (show |z.1-y.1| ≤ ‖z-y‖ by simpa only [Prod.fst_sub,Real.norm_eq_abs] using norm_fst_le (z-y))
  have h₂ := coord_sq_diff (abs_le.mpr ⟨hz.1.2,hz.2.2⟩)
    (abs_le.mpr ⟨hy.1.2,hy.2.2⟩) (abs_snd_le_freq j) hj
    (show |z.2-y.2| ≤ ‖z-y‖ by simpa only [Prod.snd_sub,Real.norm_eq_abs] using norm_snd_le (z-y))
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

def imageWeight (α : ℝ) (j : Mode) : ℝ :=
  12 * π * GraphKernel.greenConstant α * (1+freq j^2) ^ (-((α+1)/2))

theorem imageWeight_summable (ha : 1 < α) : Summable (imageWeight α) := by
  have hs := Wiener.summable_h3_factor (α:=(5-α)/2) (by linarith)
  rw [show (5-α)/2 - 3 = -((α+1)/2) by ring] at hs
  exact hs.mul_left _

theorem imageWeight_nonneg (ha : 1 < α) (hb : α < 2) (j : Mode) : 0 ≤ imageWeight α j := by
  have hc := GraphKernel.greenConstant_pos ha hb
  unfold imageWeight
  positivity

theorem image_diff_le (ha : 1 < α) (hb : α < 2)
    (hz : z ∈ cell) (hy : y ∈ cell) (hj : j ≠ 0) :
    ‖plane α (z+lattice j) - plane α (y+lattice j)‖ ≤ ‖z-y‖ * imageWeight α j := by
  have hN : 0 < 1+freq j^2 := by positivity
  have hc := GraphKernel.greenConstant_pos ha hb
  have h := pow_diff (show 0 ≤ α/2 by linarith) (by linarith) hN (image_sq_lower hz hj) (image_sq_lower hy hj)
  simp only [plane,G,GraphKernel.potential,Prod.fst_add,Prod.snd_add,neg_div]
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_left (h.trans
    (div_le_div_of_nonneg_right (sq_diff hz hy hj) (by positivity))) hc.le).trans_eq ?_
  rw [imageWeight,show -((α+1)/2) = 1/2-(1+α/2) by ring,rpow_sub hN,
    rpow_add hN,rpow_one,sqrt_eq_rpow]
  ring

end GsqgSingular.Riesz
