/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierSynthesis
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Horizontal derivatives of a localized integer mode

A fixed finite degree is used. No growth assumption on the sequence of
cutoff bounds is used.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset GraphKernel
open scoped ContDiff

variable {a n j : ℕ} {k : ℤ} {η : ℝ → ℝ} {T A B : ℝ} {u v : ℝ → ℂ}

def Cutoff (η : ℝ → ℝ) (a : ℕ) (T : ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ ∀ i ≤ a, ∀ x, |iteratedDeriv i η x| ≤ T

def localizedMode (η : ℝ → ℝ) (j : ℕ) (k : ℤ) (x : ℝ) : ℂ :=
  (η x : ℂ)^j * phase (k*x)

def modeCost (a : ℕ) (T : ℝ) (j : ℕ) (k : ℤ) :=
  2^a * (2^a*T)^j * (1+|(k:ℝ)|)^a

theorem modeCost_nonneg (hT : 0 ≤ T) (a j : ℕ) (k : ℤ) : 0 ≤ modeCost a T j k := by
  unfold modeCost
  positivity

theorem Cutoff.one (a : ℕ) : Cutoff (fun _ => 1) a 1 := by
  refine ⟨contDiff_const,fun i _ x => ?_⟩
  rw [iteratedDeriv_const]
  split <;> simp

theorem Cutoff.nonneg (h : Cutoff η a T) : 0 ≤ T :=
  (abs_nonneg _).trans (h.2 0 (Nat.zero_le _) 0)


theorem phase_smooth (k : ℤ) : ContDiff ℝ ∞ (fun x : ℝ => phase (k*x)) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => (↑((k:ℝ)*x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact (h.mul (contDiff_const (c := Complex.I))).cexp

theorem localizedMode_smooth (hη : ContDiff ℝ ∞ η) (j : ℕ) (k : ℤ) :
    ContDiff ℝ ∞ (localizedMode η j k) := by
  exact ((Complex.ofRealCLM.contDiff.comp hη).pow j).mul (phase_smooth k)

theorem cast_iterated (hη : ContDiff ℝ ∞ η) (n : ℕ) :
    iteratedDeriv n (fun t => (η t:ℂ)) = fun t => (↑(iteratedDeriv n η t):ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    exact (hη.differentiable_iteratedDeriv n (by simp) x).hasDerivAt.ofReal_comp.deriv

theorem derivative_product (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ i ≤ a, ∀ x, ‖iteratedDeriv i u x‖ ≤ A)
    (h₂ : ∀ i ≤ a, ∀ x, ‖iteratedDeriv i v x‖ ≤ B)
    (hn : n ≤ a) (x : ℝ) :
    ‖iteratedDeriv n (fun x => u x * v x) x‖ ≤ 2^a * A * B := by
  have hu' : ContDiff ℝ n u := hu.of_le (by simp)
  have hv' : ContDiff ℝ n v := hv.of_le (by simp)
  rw [iteratedDeriv_fun_mul hu'.contDiffAt hv'.contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (n+1), (n.choose i : ℝ) * A * B := by
      refine sum_le_sum fun i hi => ?_
      have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i (hi'.trans hn) x) (Nat.cast_nonneg _))
        (h₂ (n-i) (by omega) x) (norm_nonneg _) (by positivity)
    _ = 2^n * A * B := by
      rw [← sum_mul,← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) hA) hB


theorem derivative_power (h : Cutoff η a T) (j : ℕ) :
    ∀ n ≤ a, ∀ x, ‖iteratedDeriv n (fun t => (η t:ℂ)^j) x‖ ≤ (2^a*T)^j := by
  have ht := h.nonneg
  have hh : ContDiff ℝ ∞ (fun x => (η x : ℂ)) := Complex.ofRealCLM.contDiff.comp h.1
  induction j with
  | zero =>
    intro n _ x
    simp only [pow_zero,iteratedDeriv_const]
    split <;> simp
  | succ j ih =>
    intro n hn x
    have he (i) (hi : i ≤ a) (y) : ‖iteratedDeriv i (fun t => (η t:ℂ)) y‖ ≤ T := by
      rw [cast_iterated h.1,Complex.norm_real,Real.norm_eq_abs]
      exact h.2 i hi y
    simp_rw [pow_succ]
    exact (derivative_product (hh.pow j) hh (by positivity) ht ih he hn x).trans_eq (by ring)

theorem phase_iterated (k : ℤ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t => phase (k*t)) x =
      (↑(k:ℝ) * Complex.I)^n * phase (k*x) := by
  have h (x : ℝ) : HasDerivAt (fun t => phase (k*t))
      (phase (k*x) * ((k:ℝ) * Complex.I)) x := by
    have h' : HasDerivAt (fun t : ℝ => (k:ℝ)*t) (k:ℝ) x := by
      simpa using ((hasDerivAt_id' x).const_mul (k:ℝ))
    exact (h'.ofReal_comp.mul_const Complex.I).cexp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',show deriv (fun t => phase (k*t)) =
      (fun t => phase (k*t) * ((k:ℝ) * Complex.I)) from funext fun t => (h t).deriv,
      iteratedDeriv_mul_const_field,ih,pow_succ]
    ring


theorem localizedMode_bound (h : Cutoff η a T) (j : ℕ) (k : ℤ)
    (hn : n ≤ a) (x : ℝ) :
    ‖iteratedDeriv n (localizedMode η j k) x‖ ≤ modeCost a T j k := by
  have ht := h.nonneg
  have hh : ContDiff ℝ ∞ (fun x => (η x : ℂ)^j) := (Complex.ofRealCLM.contDiff.comp h.1).pow j
  have hp := phase_smooth k
  refine derivative_product hh hp (by positivity : 0 ≤ (2^a*T)^j)
    (by positivity : 0 ≤ (1+|(k:ℝ)|)^a) (derivative_power h j) ?_ hn x
  intro i hi t
  simp only [phase_iterated,norm_mul,norm_pow,norm_phase,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) i).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hi)

end GsqgSingular.Carrier
