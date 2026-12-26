/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszModeJet
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# An interpolation inequality on a fixed real interval

A one-sided Taylor estimate works at both endpoints. The order j is
weighted by h^j times 8^((N-j)^2). The resulting sequence cannot have a
positive maximum at an interior order. With N = 2n this gives a common
exponential rate for all fixed derivative orders n.
-/

noncomputable section
open Set Metric Real
namespace GsqgSingular.Riesz

variable {F : ℕ → ℝ → ℂ} {M : ℕ → ℝ} {d h x : ℝ} {N i : ℕ}

private theorem step (hd : 0 < d) (hd' : d ≤ 1) (hx : |x| ≤ 1) :
    ∃ y : ℝ, |y| ≤ 1 ∧ ‖y-x‖ = d := by
  have hx' := abs_le.mp hx
  by_cases h : x ≤ 0
  · exact ⟨x+d,abs_le.mpr ⟨by linarith,by linarith⟩,by
      rw [add_sub_cancel_left,Real.norm_of_nonneg hd.le]⟩
  exact ⟨x-d,abs_le.mpr ⟨by linarith,by linarith⟩,by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,Real.norm_of_nonneg hd.le]⟩

private theorem one_step (D : ∀ j t, |t| ≤ 1 → HasDerivAt (F j) (F (j+1) t) t)
    (B : ∀ j t, |t| ≤ 1 → ‖F j t‖ ≤ M j)
    (hd : 0 < d) (hd' : d ≤ 1) (hx : |x| ≤ 1) (i : ℕ) :
    d * ‖F (i+1) x‖ ≤ 2*M i + d^2*M (i+2) := by
  obtain ⟨y,hy,hxy⟩ := step hd hd' hx
  let S := Icc (-1:ℝ) 1 ∩ closedBall x d
  have hs : Convex ℝ S := (convex_Icc _ _).inter (convex_closedBall x d)
  have hxs : x ∈ S := ⟨abs_le.mp hx,mem_closedBall_self hd.le⟩
  have hys : y ∈ S := ⟨abs_le.mp hy,by rw [mem_closedBall,dist_eq_norm]; exact hxy.le⟩
  have hM : 0 ≤ M (i+2) := (norm_nonneg _).trans (B _ x hx)
  let R := fun t => F i t - (t-x) • F (i+1) x
  have hR (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt R (F (i+1) t - F (i+1) x) S t := by
    have he := (D i t (abs_le.mpr ht.1)).sub
      (((hasDerivAt_id' t).sub_const x).smul_const (F (i+1) x))
    rw [one_smul] at he
    exact he.hasDerivWithinAt
  have hD (t : ℝ) (ht : t ∈ S) : ‖F (i+1) t - F (i+1) x‖ ≤ M (i+2)*d := by
    have hu := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s:=S) (f:=F (i+1)) (f':=F (i+2))
      (fun u hu => (D (i+1) u (abs_le.mpr hu.1)).hasDerivWithinAt)
      (fun u hu => B (i+2) u (abs_le.mpr hu.1)) hxs ht
    exact hu.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact ht.2) hM)
  have he := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hR hD hxs hys
  rw [hxy] at he
  have hR' : (y-x) • F (i+1) x = F i y - F i x - (R y - R x) := by
    simp only [R,sub_self,zero_smul,sub_zero]
    abel
  conv_lhs => rw [← hxy,← norm_smul,hR']
  exact (norm_sub_le _ _).trans
    ((add_le_add ((norm_sub_le _ _).trans (add_le_add (B i y hy) (B i x hx))) he).trans_eq (by ring))

private def scale (N : ℕ) (h : ℝ) (i : ℕ) : ℝ := h^i * 8^((N-i)^2)

private theorem scale_pos (hh : 0 < h) (N i : ℕ) : 0 < scale N h i := by
  unfold scale
  positivity

private theorem scale_next (hi : i+1 ≤ N) :
    h * scale N h i = scale N h (i+1) * (8^(2*(N-(i+1))+1)) := by
  have hn : (N-i)^2 = (N-(i+1))^2 + (2*(N-(i+1))+1) := by
    rw [show N-i=N-(i+1)+1 by omega]
    ring
  rw [scale,scale,hn,pow_add,pow_succ h]
  ring

private theorem adjacent (hh : 0 < h) (hh' : h ≤ 1) (hi : i+2 ≤ N) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d * scale N h i = 4*scale N h (i+1) ∧
      d * scale N h (i+1) = scale N h (i+2)/16 := by
  let a := (8:ℝ)^(2*(N-(i+2))+1)
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hp : 0 < a := by linarith
  have he : (8:ℝ)^(2*(N-(i+1))+1) = a*64 := by
    unfold a
    rw [show 2*(N-(i+1))+1 = (2*(N-(i+2))+1)+2 by omega,pow_add]
    norm_num
  have h₁ := scale_next (h:=h) (show i+1≤N by omega)
  rw [he] at h₁
  have h₂ : h * scale N h (i+1) = scale N h (i+2) * a := scale_next hi
  refine ⟨h/(16*a),by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),?_,?_⟩
  · rw [div_mul_eq_mul_div,h₁,div_eq_iff (by positivity)]
    ring
  · rw [div_mul_eq_mul_div,h₂,div_eq_iff (by positivity)]
    ring

private theorem max_order {U : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (h₀ : U 0 ≤ A) (hN : U N ≤ A)
    (hstep : ∀ i, i+2 ≤ N → 4 * U (i+1) ≤ 2*U i + U (i+2)/4)
    (j : ℕ) (hj : j ≤ N) : U j ≤ A := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (N+1)) U
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hi' := Finset.mem_range.mp hi
  apply le_trans (hm j (Finset.mem_range.mpr (by omega)))
  by_cases hz : i = 0
  · rwa [hz]
  by_cases hn : i = N
  · rwa [hn]
  have h := hstep (i-1) (by omega)
  rw [show i-1+1 = i by omega] at h
  linarith only [hA,h,hm (i-1) (Finset.mem_range.mpr (by omega)),
    hm (i-1+2) (Finset.mem_range.mpr (by omega))]

/-- Interpolation of order n between orders zero and 2n. -/
theorem jet_interpolation (D : ∀ j t, |t| ≤ 1 → HasDerivAt (F j) (F (j+1) t) t)
    (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (hh : 0 < h) (hh' : h ≤ 1)
    (B₀ : ∀ t, |t| ≤ 1 → ‖F 0 t‖ ≤ A*h^(2*n))
    (B₂ : ∀ t, |t| ≤ 1 → ‖F (2*n) t‖ ≤ A) (hx : |x| ≤ 1) :
    ‖F n x‖ ≤ 8^((2*n)^2) * A * h^n := by
  have hc (i : ℕ) : ContinuousOn (F i) (Icc (-1) 1) :=
    fun _ ht => (D i _ (abs_le.mpr ht)).continuousAt.continuousWithinAt
  have hmax (i : ℕ) : ∃ t : ℝ, |t| ≤ 1 ∧ ∀ y : ℝ, |y| ≤ 1 → ‖F i y‖ ≤ ‖F i t‖ := by
    obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num)) (hc i).norm
    exact ⟨z,abs_le.mpr hz,fun y hy => hm (abs_le.mp hy)⟩
  choose t ht hB using hmax
  let U := fun i => scale (2*n) h i * ‖F i (t i)‖
  let C : ℝ := 8^((2*n)^2) * A * h^(2*n)
  have h₀ : U 0 ≤ C := by
    simp only [U,scale,pow_zero,one_mul,Nat.sub_zero,C]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (B₀ _ (ht _)) (by positivity)
  have hN : U (2*n) ≤ C := by
    simp only [U,scale,Nat.sub_self,zero_pow (by decide : 2 ≠ 0),pow_zero,mul_one,C]
    rw [mul_comm (h^(2*n))]
    exact mul_le_mul_of_nonneg_right ((B₂ _ (ht _)).trans
      (le_mul_of_one_le_left hA (one_le_pow₀ (by norm_num)))) (by positivity)
  have hs (i : ℕ) (hi : i+2 ≤ 2*n) : 4 * U (i+1) ≤ 2*U i + U (i+2)/4 := by
    obtain ⟨d,hd,hd',h₁,h₂⟩ := adjacent hh hh' hi
    have he := mul_le_mul_of_nonneg_left (one_step D hB hd hd' (ht (i+1)) i)
      (scale_pos hh (2*n) i).le
    have h₃ : d^2 * scale (2*n) h i = scale (2*n) h (i+2)/4 := by
      rw [sq,mul_assoc,h₁,mul_left_comm,h₂]
      ring
    unfold U
    linear_combination he - ‖F (i+1) (t (i+1))‖ * h₁ + ‖F (i+2) (t (i+2))‖ * h₃
  have hu := max_order (show 0 ≤ C by unfold C; positivity) h₀ hN hs n (by omega)
  apply (mul_le_mul_iff_right₀ (pow_pos hh n)).mp
  apply le_trans (mul_le_mul_of_nonneg_left (hB n x hx) (pow_pos hh n).le)
  apply le_trans (b:=U n)
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (pow_pos hh n).le (one_le_pow₀ (by norm_num))) (norm_nonneg _)
  exact hu.trans_eq (by unfold C; rw [two_mul n,pow_add]; ring)

end GsqgSingular.Riesz
