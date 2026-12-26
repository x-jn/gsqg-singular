/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldProjection

@[expose] public section

/-!
# Full mixed derivatives of the prepared coefficients

Keeping only |ξ| ≤ 1 makes the same bound valid for every positive
derivative order in physical coordinates. For i = 0, j > 0 the small
factor comes from the vertical jet. For i > 0 it follows from just
one horizontal integration by parts, including when j = N.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff ComplexConjugate Topology
namespace GsqgSingular.PreparedOld
open GlobalEnergy

variable {N : ℕ} {Ξ h C B d R : ℝ} {G : Jets} {φ : Field}

def bandHeight (Ξ h : ℝ) (n : ℤ) : ℝ := if |h*n| ≤ 2*Ξ then h else 0

theorem bandHeight_nonneg (Ξ : ℝ) (hh : 0 ≤ h) (n : ℤ) : 0 ≤ bandHeight Ξ h n :=
  by unfold bandHeight; split; exact hh; exact le_rfl

def gradientUnit (C B d R : ℝ) (N : ℕ) := exp 2 * (2*R*C*B) * ratio C d N

theorem Data.unit_nonneg (hG : Data C B d R N G) : 0 ≤ gradientUnit C B d R N := by
  have hR := hG.pos
  have hC := hG.C_nonneg
  have hB := hG.B_nonneg
  have ha := ratio_nonneg hC hG.d_pos N
  unfold gradientUnit
  positivity

def mixedHat (N : ℕ) (Ξ h : ℝ) (G : Jets) (n : ℤ) (i j : ℕ) (z : ℂ) :=
  (((h*n:ℝ):ℂ)*Complex.I)^i * iteratedDeriv j (sharpHat N Ξ h G n) z

theorem mixedHat_series (N : ℕ) (Ξ h : ℝ) (G : Jets) (n : ℤ) (i j : ℕ) (z : ℂ) :
    mixedHat N Ξ h G n i j z = series (N+1-j)
      (fun q => (((h*n:ℝ):ℂ)*Complex.I)^i * cut Ξ h (G (q+j)) n) z := by
  rw [mixedHat,sharpHat,series_deriv_iter,series,series,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mixedHat_zero (hΞ : 0 < Ξ) {n : ℤ} (hn : 2*Ξ ≤ |h*n|) (i j : ℕ) (z : ℂ) :
    mixedHat N Ξ h G n i j z = 0 := by
  simp [mixedHat_series,series,cut_zero hΞ hn]

theorem Data.moment_grad (hG : Data C B d R N G) (hsc : Scales C d Ξ N)
    (hh : 0 ≤ h) (n : ℤ) {i q : ℕ} (hq : q ≤ N) (hi : 0 < i+q) :
    ‖(((h*n:ℝ):ℂ)*Complex.I)^i * cut Ξ h (G q) n‖ ≤
      (2*R*C*B) * ratio C d N * bandHeight Ξ h n := by
  unfold bandHeight
  split
  case isFalse hn =>
    rw [cut_zero hsc.pos (not_le.mp hn).le, mul_zero,norm_zero,mul_zero]
  case isTrue hn =>
    have h₁ := hG.pos
    have h₂ := hG.C_nonneg
    have h₃ := hG.B_nonneg
    have hr := ratio_nonneg h₂ hG.d_pos N
    have ha := hsc.ratio_le
    have hx := hn.trans hsc.le
    have hnpos := hG.size
    let b := min i 1
    have hb : b ≤ i := min_le_left _ _
    have hb₀ : 1 ≤ q+b := by unfold b; omega
    have hb₁ : q+b ≤ 2*N := by unfold b; omega
    rw [norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    refine (mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) hx hb)
        (cut_bound _ _ _ _) (norm_nonneg _) (by positivity)).trans ?_
    have hm := (hG.gevrey _ hq).moment_le (hG.slice _ hq)
      h₁ h₂ h₃ hG.d_pos hb₁ hh n
    refine hm.trans ?_
    have he := pow_le_pow_of_le_one hr ha hb₀
    rw [pow_one] at he
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ h*(2*R*C*B))).trans_eq (by ring)

theorem Data.mixedHat_le (hG : Data C B d R N G) (hsc : Scales C d Ξ N)
    (hh : 0 ≤ h) (n : ℤ) {i j : ℕ} (hi : 0 < i+j) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖mixedHat N Ξ h G n i j z‖ ≤ gradientUnit C B d R N * bandHeight Ξ h n := by
  have h₁ := hG.pos
  have h₂ := hG.C_nonneg
  have h₃ := hG.B_nonneg
  have hr := ratio_nonneg h₂ hG.d_pos N
  have hw := bandHeight_nonneg Ξ hh n
  rw [mixedHat_series,gradientUnit]
  refine (series_le (A := 2*R*C*B*ratio C d N*bandHeight Ξ h n)
    hz (by positivity) ?_).trans_eq (by ring)
  intro q hq
  exact hG.moment_grad hsc hh n (by omega) (by omega)

theorem Data.gradient_hat (hG : Data C B d R N G) (hsc : Scales C d Ξ N)
    (hh : 0 ≤ h) (n : ℤ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    |h*n| * ‖sharpHat N Ξ h G n z‖ + ‖deriv (sharpHat N Ξ h G n) z‖ ≤
       2 * gradientUnit C B d R N * bandHeight Ξ h n := by
  have hx := hG.mixedHat_le hsc hh n (i := 1) (j := 0) (by decide) hz
  have hy := hG.mixedHat_le hsc hh n (i := 0) (j := 1) (by decide) hz
  rw [mixedHat,pow_one,iteratedDeriv_zero,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at hx
  rw [mixedHat,pow_zero,one_mul,iteratedDeriv_one] at hy
  exact (add_le_add hx hy).trans_eq (by ring)

theorem cut_iter {g : ℝ → ℂ} (hs : Slice R g) (Ξ h : ℝ) (n : ℤ) (i : ℕ) :
    cut Ξ h (iteratedDeriv i g) n = (((h*n:ℝ):ℂ)*Complex.I)^i * cut Ξ h g n := by
  rw [cut,cut,sample_iteratedDeriv hs.smooth hs.int,mul_left_comm]

theorem plane_mixed_sum (hG : ∀ q ≤ N, Slice R (evalJets φ q))
    (hΞ : 0 < Ξ) (hh : 0 < h) (i j : ℕ) (x y : ℝ) :
    (mixed i j (plane N Ξ h φ) (x,y) : ℂ) =
      ∑ n ∈ modes Ξ h, mixedHat N Ξ h (evalJets φ) n i j y * phase h n x := by
  rw [plane_mixed hG hΞ hh]
  simp only [mixedHat_series,series,low_eq_sum hΞ hh le_rfl,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl fun q hq => ?_)
  have hq' := Finset.mem_range.mp hq
  rw [cut_iter (hG (q+j) (by omega)),mul_assoc]

theorem plane_mixed_hasSum (hG : ∀ q ≤ N, Slice R (evalJets φ q))
    (hΞ : 0 < Ξ) (hh : 0 < h) (i j : ℕ) (x y : ℝ) :
    HasSum (fun n => mixedHat N Ξ h (evalJets φ) n i j y * phase h n x)
      (mixed i j (plane N Ξ h φ) (x,y) : ℂ) := by
  rw [plane_mixed_sum hG hΞ hh]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have ht := not_le.mp (fun h' => hn (mem_modes hh le_rfl h'))
  rw [mixedHat_zero hΞ ht.le,zero_mul]

theorem mixed_bound (hG : Data C B d R N (evalJets φ)) (hsc : Scales C d Ξ N)
    (hh : 0 < h) {i j : ℕ} (hi : 0 < i+j) (x : ℝ) {y : ℝ} (hy : |y| ≤ 2)
    {W : ℤ → ℝ} (hw : Summable W)
    (hb : ∀ n, gradientUnit C B d R N * bandHeight Ξ h n ≤ W n) :
    |mixed i j (plane N Ξ h φ) (x,y)| ≤ ∑' n, W n := by
  have hs := plane_mixed_hasSum hG.slice hsc.pos hh i j x y
  rw [← Real.norm_eq_abs,← Complex.norm_real,← hs.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans (hs.summable.norm.tsum_le_tsum ?_ hw)
  intro n
  rw [norm_mul,norm_phase,mul_one]
  exact (hG.mixedHat_le hsc hh.le n hi (by simpa [Real.norm_eq_abs] using hy)).trans (hb n)

end GsqgSingular.PreparedOld
