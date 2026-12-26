/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.VerticalSmooth
public import GsqgSingular.PeriodicYoungTube

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Uniform Taylor estimates on both bands

Cauchy circles of radius 1/8 in the scaled coordinate Y lead to a
common geometric ratio 16 at every finite vertical jet order.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Metric Horizontal.Compactness

variable {ε y B : ℝ} {f g : ℂ → ℂ} {n m : ℕ}

abbrev Holomorphic (f : ℂ → ℂ) := DifferentiableOn ℂ f PeriodicYoung.domain

theorem circle_inside (he : ε ≤ 1/10) (hy : y ∈ domain ε) :
    closedBall (y : ℂ) (1/8) ⊆ PeriodicYoung.target := by
  intro z hz
  have hn := mem_closedBall_iff_norm.mp hz
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hn)
  have hi := (Complex.abs_im_le_norm _).trans hn
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hr hi
  have him : |z.im| ≤ 1/4 := by linarith
  rcases hy with ⟨ha,hb⟩|⟨ha,hb⟩
  · refine ⟨?_,?_,him⟩
    · linarith [neg_le_abs z.re]
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · refine ⟨?_,?_,him⟩
    · linarith [le_abs_self z.re]
    · exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem in_tube (he : ε ≤ 1/10) (hy : y ∈ domain ε) :
    (y : ℂ) ∈ PeriodicYoung.domain :=
  PeriodicYoung.target_subset (circle_inside he hy (mem_closedBall_self (by norm_num)))

theorem analytic_y (he : ε ≤ 1/10) (hy : y ∈ domain ε) (hf : Holomorphic f) :
    AnalyticAt ℂ f y :=
  hf.analyticAt (PeriodicYoung.domain_open.mem_nhds (in_tube he hy))

theorem analytic_derivative (he : ε ≤ 1/10) (hy : y ∈ domain ε)
    (hf : Holomorphic f) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n f) y := by
  induction n with
  | zero => simpa using analytic_y he hy hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

def vertical (n r : ℕ) (f : ℂ → ℂ) (y : ℝ) :=
  iteratedDeriv (n+r) f (y : ℂ) / (n.factorial : ℂ)

theorem vertical_derivative (he : ε ≤ 1/10) (hy : y ∈ domain ε)
    (hf : Holomorphic f) (n r : ℕ) :
    HasDerivAt (vertical n r f) (vertical n (r+1) f y) y := by
  unfold vertical
  rw [← Nat.add_assoc,iteratedDeriv_succ]
  exact ((analytic_derivative he hy hf _).differentiableAt.hasDerivAt.comp_ofReal).div_const _

def profile (he : ε ≤ 1/10) (hf : Holomorphic f) (n r : ℕ) : C(domain ε,ℂ) :=
  ⟨fun y => vertical n r f y,continuous_iff_continuousAt.mpr fun y =>
    (vertical_derivative he y.property hf n r).continuousAt.comp continuousAt_subtypeVal⟩

def jet (he : ε ≤ 1/10) (hf : Holomorphic f) (m n : ℕ) : Jet (domain ε) m :=
  VerticalJet.mk (domain ε) m (fun i => profile he hf n i.val) (by
    intro i y hy
    rw [rep_of_mem _ hy]
    exact (vertical_derivative he hy hf n i.val).hasDerivWithinAt.congr_of_mem
      (fun _ hz => rep_of_mem _ hz) hy)

theorem coord_jet (he : ε ≤ 1/10) (hf : Holomorphic f)
    (m n : ℕ) (i : Fin (m+1)) (y : domain ε) :
    coord (domain ε) m i (jet he hf m n) y = vertical n i.val f y := rfl

theorem jet_sub (he : ε ≤ 1/10) (hf : Holomorphic f) (hg : Holomorphic g) (m n : ℕ) :
    jet he hf m n - jet he hg m n = jet he (hf.sub hg) m n := by
  refine VerticalJet.ext _ _ fun i => ContinuousMap.ext fun y => ?_
  rw [map_sub,sub_apply,coord_jet,coord_jet,coord_jet]
  unfold vertical
  rw [iteratedDeriv_sub (analytic_y he y.property hf).contDiffAt
    (analytic_y he y.property hg).contDiffAt,sub_div]

theorem factorial_estimate (n r : ℕ) (hB : 0 ≤ B) :
    ((n+r).factorial : ℝ) * B / (1/8)^(n+r) / n.factorial ≤
      16^r * (r.factorial : ℝ) * 16^n * B := by
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hc : ((n+r).choose r : ℝ) ≤ 2^(n+r) := by
    exact_mod_cast Nat.choose_le_two_pow (n+r) r
  calc
    _ = ((n+r).choose r : ℝ) * (r.factorial : ℝ) * 8^(n+r) * B := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul,Nat.cast_mul,
        one_div, inv_pow,div_inv_eq_mul]
      field_simp
    _ ≤ 2^(n+r) * (r.factorial : ℝ) * 8^(n+r) * B := by gcongr
    _ = _ := by
      rw [show (16:ℝ) = 2*8 by norm_num,pow_add,pow_add,mul_pow,mul_pow]
      ring

theorem vertical_bound (he : ε ≤ 1/10) (hy : y ∈ domain ε) (hf : Holomorphic f)
    (hB : 0 ≤ B) (hb : ∀ z ∈ PeriodicYoung.target, ‖f z‖ ≤ B) (n r : ℕ) :
    ‖vertical n r f y‖ ≤ 16^r * (r.factorial : ℝ) * 16^n * B := by
  have h := circle_inside he hy
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n+r)
    (by norm_num : (0:ℝ) < 1/8)
    (hf.diffContOnCl_ball (h.trans PeriodicYoung.target_subset))
    (fun z hz => hb z (h (sphere_subset_closedBall hz)))
  rw [vertical,norm_div,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans (factorial_estimate n r hB)

def jetCost (m : ℕ) := (m+1 : ℝ) * (16^m * (m.factorial : ℝ))

theorem jetCost_pos (m : ℕ) : 0 < jetCost m := by
  have : 0 < m.factorial := Nat.factorial_pos _
  unfold jetCost
  positivity

theorem jet_bound (he : ε ≤ 1/10) (hf : Holomorphic f)
    (hB : 0 ≤ B) (hb : ∀ z ∈ PeriodicYoung.target, ‖f z‖ ≤ B) (m n : ℕ) :
    ‖jet he hf m n‖ ≤ jetCost m * 16^n * B := by
  rw [norm_eq_sum]
  refine (Finset.sum_le_card_nsmul _ _ (16^m * (m.factorial : ℝ) * 16^n * B)
    (fun i _ => ?_)).trans_eq ?_
  · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
    rw [coord_jet]
    have hi : i.val ≤ m := by omega
    refine (vertical_bound he y.property hf hB hb n i.val).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) hi)
        (Nat.cast_le.mpr (Nat.factorial_le hi)) (by positivity) (by positivity))
        (by positivity)) hB
  · simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,jetCost,Nat.cast_add,Nat.cast_one]
    ring

theorem hasSum_vertical (he : ε ≤ 1/10) (hy : y ∈ domain ε) (hf : Holomorphic f)
    {w : ℂ} (hw : ‖w‖ ≤ 1/32) :
    HasSum (fun n => vertical n 0 f y * w^n) (f (y+w)) := by
  have h : (y:ℂ)+w ∈ ball (y:ℂ) (1/8) := by
    rw [mem_ball_iff_norm,add_sub_cancel_left]
    linarith
  refine (Complex.hasSum_taylorSeries_on_ball (hf.mono
    (ball_subset_closedBall.trans ((circle_inside he hy).trans PeriodicYoung.target_subset)))
    h).congr_fun ?_
  intro n
  rw [vertical,add_sub_cancel_left,smul_eq_mul,smul_eq_mul,Nat.add_zero,div_eq_mul_inv]
  ring

end GsqgSingular.YoungStrip
