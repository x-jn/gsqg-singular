/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldCut
public import GsqgSingular.PacketBudgetLatticeSum

@[expose] public section

/-!
# Loss from truncating the Fourier series in the central cell

This estimate is uniform in both the physical mesh and the order i
as long as i+2 ≤ N. Both signs and the zero coefficient are included.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld

variable {R C B d Ξ h : ℝ} {g : ℝ → ℂ} {N q i : ℕ}

theorem grid_even_le {f : ℤ → ℝ} {K : ℝ} (hf : ∀ n, f (-n) = f n) (h₀ : 0 ≤ f 0)
    (hp : Summable fun n : ℕ => f n) (hk : ∑' n : ℕ, f n ≤ K) :
    Summable f ∧ ∑' n, f n ≤ 2*K := by
  have hn : Summable (fun n : ℕ => f (-n)) := hp.congr fun n => (hf n).symm
  refine ⟨Summable.of_nat_of_neg hp hn,?_⟩
  rw [Summable.tsum_of_nat_of_neg hp hn]
  simp_rw [hf]
  linarith

def tailProfile (Ξ h : ℝ) (n : ℤ) := h * (Ξ/(Ξ+|h*n|))^2

theorem tailProfile_sum (hΞ : 0 < Ξ) (hh : 0 < h) (hs : h ≤ Ξ) :
    Summable (tailProfile Ξ h) ∧ ∑' n, tailProfile Ξ h n ≤ 4*Ξ := by
  have he (n : ℕ) : tailProfile Ξ h n = h * (Ξ/(Ξ+n*h))^2 := by
    rw [tailProfile, Int.cast_natCast, abs_of_nonneg (by positivity), mul_comm h (n:ℝ)]
  have hm := PacketBudget.mesh_series hΞ hh hs (le_refl Ξ)
  rw [show 4*Ξ = 2*(2*Ξ) by ring]
  apply grid_even_le
  · intro n
    simp [tailProfile]
  · unfold tailProfile
    positivity
  · simp_rw [he]
    exact hm.1
  · simp_rw [he]
    exact hm.2

theorem discard_power {x a : ℝ} (hΞ : 0 < Ξ) (h₁ : Ξ ≤ 1) (hx : Ξ ≤ x)
    (ha : 0 ≤ a) (hs : a ≤ exp (-2)*Ξ) (hi : i+2 ≤ N) :
    x^i * (a/x)^N ≤ 4*exp (-2*N) * (Ξ/(Ξ+x))^2 := by
  have hx₀ := hΞ.trans_le hx
  have hp := div_pos hΞ hx₀
  have hp' : Ξ/x ≤ 1 := (div_le_one hx₀).mpr hx
  have he : a/x ≤ exp (-2)*(Ξ/x) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs hx₀.le
  have hshift : Ξ/x ≤ 2 * (Ξ/(Ξ+x)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hx₀ (by positivity)]
    nlinarith
  calc
    _ ≤ x^i * (exp (-2)*(Ξ/x))^N := by gcongr
    _ = exp (-2*N) * (x^i * (Ξ/x)^N) := by
      rw [mul_pow,Real.exp_mul_natCast]
      ring
    _ ≤ exp (-2*N) * (x^i * (Ξ/x)^(i+2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hp.le hp' hi) (by positivity)) (by positivity)
    _ = exp (-2*N) * (Ξ^i * (Ξ/x)^2) := by
      rw [pow_add, ← mul_assoc (x^i), ← mul_pow, mul_div_cancel₀ _ hx₀.ne']
    _ ≤ exp (-2*N) * (1 * (2*(Ξ/(Ξ+x)))^2) := by
      have hq := pow_le_one₀ hΞ.le h₁ (n := i)
      gcongr
    _ = _ := by ring

theorem discard_sample (hG : Gevrey C B d q g) (hs : Slice R g)
    (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    (hsc : Scales C d Ξ N) (hh : 0 < h) (hq : q ≤ N) (hi : i+2 ≤ N)
    (n : ℤ) :
    ‖sample h (iteratedDeriv i g) n - cut Ξ h (iteratedDeriv i g) n‖ ≤
      (4*(2*R*C*B)*exp (-2*N)) * tailProfile Ξ h n := by
  have hΞ := hsc.pos
  have h₁ : Ξ ≤ 1 := by linarith [hsc.le]
  have ha := ratio_nonneg hC hd N
  let a := ratio C d N
  let x := |h*n|
  by_cases hx : |h*n| ≤ Ξ
  · rw [cut,window_in hΞ hx,Complex.ofReal_one,one_mul,sub_self,norm_zero,tailProfile]
    positivity
  have hxx : Ξ ≤ x := (not_le.mp hx).le
  have hx₀ := hΞ.trans_le hxx
  have hm := hG.moment_le hs hR hC hB hd (N := N) (n := N) (by omega) hh.le n
  have hpow : a^(q+N) ≤ a^N :=
    pow_le_pow_of_le_one ha hsc.ratio_le (by omega)
  have hbase : ‖sample h g n‖ ≤ h*(2*R*C*B)*(a/x)^N := by
    rw [div_pow, ← mul_div_assoc,le_div_iff₀ (by positivity), mul_comm]
    exact hm.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  calc
    _ ≤ ‖sample h (iteratedDeriv i g) n‖ := by
      rw [cut,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
        norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.mpr (by constructor <;> linarith [(window_range Ξ (h*n)).1,
          (window_range Ξ (h*n)).2]))
    _ = x^i * ‖sample h g n‖ := by
      rw [sample_iteratedDeriv hs.smooth hs.int,norm_mul,norm_pow,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    _ ≤ x^i * (h*(2*R*C*B)*(a/x)^N) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = h*(2*R*C*B)*(x^i*(a/x)^N) := by ring
    _ ≤ h*(2*R*C*B)*(4*exp (-2*N)*(Ξ/(Ξ+x))^2) :=
      mul_le_mul_of_nonneg_left (discard_power hΞ h₁ hxx ha hsc.small hi) (by positivity)
    _ = _ := by unfold tailProfile x; ring

theorem Gevrey.truncation (hG : Gevrey C B d q g) (hs : Slice R g)
    (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    (hsc : Scales C d Ξ N) (hh : 0 < h) (hhΞ : h ≤ Ξ)
    (hcell : 4*R < 2*π/h) (hq : q ≤ N) (hi : i+2 ≤ N)
    {x : ℝ} (hx : |x| ≤ 2*R) :
    ‖iteratedDeriv i g x - low Ξ h (iteratedDeriv i g) x‖ ≤
      16*(2*R*C*B)*Ξ*exp (-2*N) := by
  have hs' := hs.iter i
  have hs₀ := sample_inversion hh hs'.smooth hs'.support hcell hx
  have he := hs₀.sub (low_hasSum hsc.pos hh (iteratedDeriv i g) x)
  obtain ⟨ht,hk⟩ := tailProfile_sum hsc.pos hh hhΞ
  let A := 4*(2*R*C*B)*exp (-2*N)
  have hA : 0 ≤ A := by unfold A; positivity
  have hsum := ht.mul_left A
  rw [← he.tsum_eq]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans
    ((he.summable.norm.tsum_le_tsum ?_ hsum).trans ?_)
  · intro n
    rw [← sub_mul,norm_mul,norm_phase,mul_one]
    exact discard_sample hG hs hR hC hB hd hsc hh hq hi n
  · rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hk hA).trans_eq ?_
    unfold A
    ring

end GsqgSingular.PreparedOld
