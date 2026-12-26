/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszAnalytic

@[expose] public section

/-!
# Common complex neighborhood of the exterior bands

The closed target is deliberately larger than the two discs and the
real bands. A radius of 1/64 remains for vertical Cauchy estimates
after shifting the horizontal contour by ±δ/8.
-/

noncomputable section
open Set Real Filter Metric
open scoped Topology
namespace GsqgSingular.PeriodicYoung

variable {δ s t : ℝ} {w Y : ℂ}

def domain : Set ℂ := {z | 15/32 < |z.re| ∧ |z.re| < 2 ∧ |z.im| < 9/32}

def target : Set ℂ := {z | 1/2 ≤ |z.re| ∧ |z.re| ≤ 3/2 ∧ |z.im| ≤ 1/4}

def strip (δ : ℝ) : Set ℂ := {w | |w.re| < 4 ∧ |w.im| < 5*δ/32}

theorem domain_open : IsOpen domain :=
  (isOpen_lt continuous_const Complex.continuous_re.abs).inter
    ((isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))

theorem strip_open (δ : ℝ) : IsOpen (strip δ) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem target_real (hs : 1/2 ≤ |s|) (ht : |s| ≤ 3/2) : (s:ℂ) ∈ target := by
  exact ⟨by simpa only [Complex.ofReal_re] using hs,by simpa only [Complex.ofReal_re] using ht, by norm_num⟩

theorem target_disc {a : ℝ} (ha : |a| = 1) (hy : Y ∈ closedBall (a:ℂ) (1/4)) :
    Y ∈ target := by
  have h := mem_closedBall_iff_norm.mp hy
  have h₁ := (Complex.abs_re_le_norm _).trans h
  have h₂ := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at h₁ h₂
  have he := abs_le.mp ((abs_abs_sub_abs_le_abs_sub Y.re a).trans h₁)
  exact ⟨by linarith,by linarith,h₂⟩

theorem target_ball (hy : Y ∈ target) : closedBall Y (1/64) ⊆ domain := by
  intro z hz
  have h := mem_closedBall_iff_norm.mp hz
  have h₁ := (Complex.abs_re_le_norm _).trans h
  have h₂ := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.sub_re,Complex.sub_im] at h₁ h₂
  have he := abs_le.mp ((abs_abs_sub_abs_le_abs_sub z.re Y.re).trans h₁)
  have hi := abs_sub_abs_le_abs_sub z.im Y.im
  obtain ⟨hy₁,hy₂,hy₃⟩ := hy
  exact ⟨by linarith,by linarith,by linarith⟩

theorem target_subset : target ⊆ domain :=
  fun _ hy => target_ball hy (mem_closedBall_self (by norm_num))

theorem strip_shift (hδ : 0 < δ) (hs : |s| ≤ π) (ht : |t| ≤ δ/8) :
    (s:ℂ)+(t:ℂ)*Complex.I ∈ strip δ := by
  simp only [strip,mem_ofPred_eq,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,zero_add,add_zero,sub_zero]
  exact ⟨hs.trans_lt pi_lt_four,by linarith⟩

theorem strip_real (hδ : 0 < δ) (hs : |s| ≤ π) : (s:ℂ) ∈ strip δ := by
  simpa using strip_shift (t:=0) hδ hs (by rw [abs_zero]; positivity)

theorem separated (hδ : 0 < δ) (hd : δ ≤ 1) (hs : |s| ≤ δ/8)
    (hw : w ∈ strip δ) (hY : Y ∈ domain) : Riesz.Tube δ w (δ*Y-s) := by
  obtain ⟨hx,hx'⟩ := hw
  obtain ⟨hy,hy',hi⟩ := hY
  let v := (δ:ℂ)*Y-s
  have hr : v.re = δ*Y.re-s := by simp [v]
  have him : v.im = δ*Y.im := by simp [v]
  have h₁ : 11*δ/32 ≤ |v.re| := by
    rw [hr]
    have hu := abs_sub_abs_le_abs_sub (δ*Y.re) s
    rw [abs_mul,abs_of_pos hδ] at hu
    linarith only [hu,hs,mul_le_mul_of_nonneg_left hy.le hδ.le]
  have h₂ : |v.re| ≤ 3*δ := by
    rw [hr]
    have hu := abs_sub (δ*Y.re) s
    rw [abs_mul,abs_of_pos hδ] at hu
    linarith only [hu,hs,mul_le_mul_of_nonneg_left hy'.le hδ.le,hδ]
  have h₃ : |v.im| ≤ 9*δ/32 := by
    rw [him,abs_mul,abs_of_pos hδ]
    linarith only [mul_le_mul_of_nonneg_left hi.le hδ.le]
  refine ⟨⟨hx.le,by linarith⟩,⟨h₂.trans (by linarith),h₃.trans (by linarith)⟩,?_⟩
  have h₄ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₅ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  have h₆ := pow_le_pow_left₀ (abs_nonneg _) hx'.le 2
  simp only [sq_abs] at h₄ h₅ h₆
  change (δ/16)^2 ≤ (w^2+v^2).re
  simp only [pow_two,Complex.add_re,Complex.mul_re]
  nlinarith only [h₄,h₅,h₆,sq_nonneg w.re,sq_nonneg δ]

end GsqgSingular.PeriodicYoung
