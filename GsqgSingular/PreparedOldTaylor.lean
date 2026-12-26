/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/ExteriorSmooth.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldSlice
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-!
# Vertical Taylor projection of all fixed derivatives

A single use of the remainder for ∂Xⁱ∂Yʲ gives a bound depending on
the ratio to the power i+N+1. The degree tested is N−j, and only
derivatives of total order at most 2N enter.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open GlobalEnergy

variable {R C B d Ξ : ℝ} {φ : Field} {N : ℕ}

def series (m : ℕ) (a : ℕ → ℂ) (z : ℂ) :=
  ∑ q ∈ Finset.range m, (z^q / (Nat.factorial q : ℂ)) * a q

theorem series_deriv (m : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    HasDerivAt (series (m+1) a) (series m (fun q => a (q+1)) z) z := by
  have he : series (m+1) a = fun t =>
      (∑ q ∈ Finset.range m, t^(q+1) / (Nat.factorial (q+1) : ℂ) * a (q+1)) + a 0 := by
    funext t
    simp [series, Finset.sum_range_succ']
  rw [he,series]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun q _ => ?_)
  convert ((hasDerivAt_pow (q+1) z).div_const (Nat.factorial (q+1) : ℂ)).mul_const
    (a (q+1)) using 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  have hz : ((q+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  field_simp

theorem series_le {m : ℕ} {a : ℕ → ℂ} {z : ℂ} {A : ℝ}
    (hz : ‖z‖ ≤ 2) (hA : 0 ≤ A) (ha : ∀ q < m, ‖a q‖ ≤ A) :
    ‖series m a z‖ ≤ Real.exp 2 * A := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Finset.range m, ((2:ℝ)^q / (Nat.factorial q : ℝ))*A := by
      apply Finset.sum_le_sum
      intro q hq
      rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
      gcongr
      exact ha _ (Finset.mem_range.mp hq)
    _ ≤ Real.exp 2*A := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by norm_num) _) hA

theorem series_sub (m : ℕ) (a b : ℕ → ℂ) (z : ℂ) :
    series m a z - series m b z = series m (fun q => a q-b q) z := by
  simp only [series,mul_sub,Finset.sum_sub_distrib]

theorem series_iter (m j : ℕ) (a : ℕ → ℂ) (y : ℝ) :
    iteratedDeriv j (fun v : ℝ => series m a v) y =
      series (m-j) (fun q => a (q+j)) y := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,funext ih,← Nat.sub_sub]
    cases h : m-j with
    | zero => simp [series]
    | succ k =>
      simpa only [Nat.add_right_comm _ 1 j,Nat.add_assoc,Nat.succ_sub_one] using
        (series_deriv k (fun q => a (q+j)) (y:ℂ)).comp_ofReal.deriv

theorem Scales.power (hs : Scales C d Ξ N) (hC : 0 ≤ C) (hd : 0 < d)
    {n : ℕ} (hn : N ≤ n) : ratio C d N ^ n ≤ Real.exp (-2*N) := by
  rw [Real.exp_mul_natCast]
  exact (pow_le_pow_of_le_one (ratio_nonneg hC hd N) hs.ratio_le hn).trans
    (pow_le_pow_left₀ (ratio_nonneg hC hd N)
      (hs.small.trans (mul_le_of_le_one_right (Real.exp_pos _).le (by linarith [hs.le]))) _)


theorem series_deriv_iter (m j : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    iteratedDeriv j (series m a) z = series (m-j) (fun q => a (q+j)) z := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,funext ih,← Nat.sub_sub]
    cases h : m-j with
    | zero =>
      have he (b : ℕ → ℂ) : series 0 b = fun _ => 0 := by funext t; simp [series]
      simp [he]
    | succ k =>
      simpa only [Nat.add_right_comm _ 1 j,Nat.add_assoc,Nat.succ_sub_one] using
        (series_deriv k (fun q => a (q+j)) z).deriv

theorem smooth_series (m : ℕ) (a : ℕ → ℂ) : ContDiff ℂ ∞ (series m a) := by
  unfold series
  fun_prop

theorem taylor_error {f : ℝ → ℝ} {y : ℝ} (hy : |y| ≤ 2) {n p : ℕ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-2) 2)) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    (hs : Scales C d Ξ N) (h₀ : N ≤ p) (h₁ : p ≤ 2*N)
    (hb : ∀ t ∈ Icc (-2:ℝ) 2,
      |iteratedDeriv (n+1) f t| ≤ C*B*(C/d)^p * (Nat.factorial p : ℝ)^2) :
    ‖(f y : ℂ) - series (n+1) (fun q => (Complex.ofReal (iteratedDeriv q f (0:ℝ)))) y‖ ≤
      Real.exp 2 * (C*B * Real.exp (-2*N)) := by
  have hseg : uIcc 0 y ⊆ Icc (-2:ℝ) 2 := by
    exact uIcc_subset_Icc (by norm_num) (abs_le.mp hy)
  have hnorm (t : ℝ) (ht : t ∈ uIcc 0 y) :
      |iteratedDeriv (n+1) f t| ≤ C*B * Real.exp (-2*N) := by
    have hfac : (Nat.factorial p : ℝ) ≤ (2*(N:ℝ))^p := by
      exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left h₁ _)
    calc
      _ ≤ _ := hb t (hseg ht)
      _ ≤ C*B*(C/d)^p * ((2*(N:ℝ))^p)^2 := by gcongr
      _ = C*B*(C/d * (2*(N:ℝ))^2)^p := by
        rw [mul_pow _ ((2*(N:ℝ))^2),pow_right_comm]
        ring
      _ ≤ _ := by
        rw [show C/d * (2*(N:ℝ))^2 = ratio C d N by unfold ratio; ring]
        exact mul_le_mul_of_nonneg_left (hs.power hC hd h₀) (by positivity)
  by_cases hz : 0 = y
  · subst y
    simp [series,Finset.sum_range_succ']
    positivity
  have hu := uniqueDiffOn_uIcc hz
  have he : series (n+1) (fun q => (Complex.ofReal (iteratedDeriv q f (0:ℝ)))) y =
      ↑(taylorWithinEval f n (uIcc 0 y) 0 y) := by
    rw [taylor_within_apply,Complex.ofReal_sum,series]
    apply Finset.sum_congr rfl
    intro q _
    have hc : ContDiffAt ℝ q f 0 :=
      (hf.of_le (by simp)).contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hc left_mem_uIcc,smul_eq_mul,sub_zero]
    push_cast
    ring
  obtain ⟨t,ht,ht'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n)
    hz ((hf.mono hseg).of_le (by simp))
  rw [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,ht',sub_zero,
    abs_div,abs_mul,abs_pow,Nat.abs_cast,mul_div_assoc,mul_comm]
  exact mul_le_mul
    ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hy _) (by positivity)).trans
      (Real.pow_div_factorial_le_exp 2 (by norm_num) _))
    (hnorm t (Ioo_subset_Icc_self ht)) (by positivity) (by positivity)


theorem Potential.taylor (h : Potential C B d R φ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d) (hs : Scales C d Ξ N)
    {i j : ℕ} (hi : i < N) (hj : j ≤ N) (x : ℝ) {y : ℝ} (hy : |y| ≤ 2) :
    ‖(mixed i j φ (x,y) : ℂ) -
        series (N+1-j) (fun k => iteratedDeriv i (evalJets φ (k+j)) x) y‖ ≤
      Real.exp 2 * (C*B * Real.exp (-2*N)) := by
  have he : (fun k => iteratedDeriv i (evalJets φ (k+j)) x) =
      (fun k => Complex.ofReal (iteratedDeriv k (fun t => mixed i j φ (x,t)) (0:ℝ))) := by
    funext k
    rw [jet_mixed h.smooth,vertical_mixed h.smooth,Nat.add_comm k j]
  rw [he, show N+1-j = N-j+1 by omega]
  apply taylor_error (f := fun t => mixed i j φ (x,t)) hy
    (((smooth_mixed h.smooth i j).comp (contDiff_const.prodMk contDiff_id)).contDiffOn)
    hC hB hd hs (p := i+(N+1)) (by omega) (by omega)
  intro t ht
  rw [vertical_mixed h.smooth,show j+(N-j+1) = N+1 by omega]
  exact h.bound i (N+1) x t (abs_le.mpr ht)

end GsqgSingular.PreparedOld
