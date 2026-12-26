module

public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.Horizontal.VerticalProduct
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! # The zero extension of the density times a vertical jet

The traces of the jet on the two closed bands need not vanish. Multiplication
by the flat density nevertheless gives a globally differentiable input for
the Green operator. In particular the last derivative only involves the
traces already included in the graph space.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open GraphKernel (ProfileJet weight_vanishes)
open scoped Topology

variable {ε Q : ℝ} {M i j : ℕ} {p : ℝ → ℂ}

def profileProduct (p : ℝ → ℂ) (u : Jet (domain ε) M) (y : ℝ) :=
  p y * value 0 u y

def densityTerm (p : ℝ → ℂ) (u : Jet (domain ε) M) (j i : ℕ) (y : ℝ) :=
  value i u y * iteratedDeriv (j-i) p y

def densityRow (p : ℝ → ℂ) (u : Jet (domain ε) M) (j : ℕ) (y : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (j+1), (j.choose i:ℂ) • densityTerm p u j i y

private theorem term_continuous (hp : ProfileJet ε M p Q) (u : Jet (domain ε) M)
    (hj : j ≤ M) (i : ℕ) : Continuous (densityTerm p u j i) := by
  have hr := (Nat.sub_le j i).trans hj
  have hc := hp.regular.continuous_iteratedDeriv (j-i) (Nat.cast_le.mpr hr)
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ interior (domain ε)
  · exact ((continuousOn_rep _ (component _ M i u)).continuousAt
      (mem_interior_iff_mem_nhds.mp hy)).mul hc.continuousAt
  have hz := weight_vanishes hp.regular hp.support hr hy
  have he : densityTerm p u j i y = 0 := by rw [densityTerm,hz,mul_zero]
  rw [ContinuousAt,he]
  refine squeeze_zero_norm'
    (a := fun t => ‖component _ M i u‖ * ‖iteratedDeriv (j-i) p t‖)
    (Eventually.of_forall fun t => ?_) ?_
  · rw [densityTerm,norm_mul]
    exact mul_le_mul_of_nonneg_right (value_le _ _ _) (norm_nonneg _)
  · simpa only [hz,norm_zero,mul_zero] using
      (hc.tendsto y).norm.const_mul ‖component _ M i u‖

private theorem term_deriv (hp : ProfileJet ε M p Q) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (u : Jet (domain ε) M) (hj : j < M) (hi : i ≤ j) (y : ℝ) :
    HasDerivAt (densityTerm p u j i) (densityTerm p u (j+1) (i+1) y + densityTerm p u (j+1) i y) y := by
  have hr := lt_of_le_of_lt (Nat.sub_le j i) hj
  have hd : HasDerivAt (iteratedDeriv (j-i) p) (iteratedDeriv (j-i+1) p y) y := by
    rw [iteratedDeriv_succ]
    exact (hp.regular.differentiable_iteratedDeriv _ (Nat.cast_lt.mpr hr) y).hasDerivAt
  simp only [densityTerm,Nat.add_sub_add_right,show j+1-i = j-i+1 by omega]
  by_cases hy : y ∈ interior (domain ε)
  · have hu := deriv_component _ M (domain_geometry h₀ hε).1 u
      (lt_of_le_of_lt hi hj) (interior_subset hy)
    exact (hu.hasDerivAt (mem_interior_iff_mem_nhds.mp hy)).mul hd
  have hz := weight_vanishes hp.regular hp.support hr.le hy
  have hz' := weight_vanishes hp.regular hp.support (Nat.succ_le_of_lt hr) hy
  rw [hz'] at hd
  rw [hz,hz',mul_zero,mul_zero,add_zero,hasDerivAt_iff_tendsto_slope]
  refine squeeze_zero_norm'
    (a := fun t => ‖component _ M i u‖ * ‖slope (iteratedDeriv (j-i) p) y t‖)
    (Eventually.of_forall fun t => ?_) ?_
  · simp only [slope_def_module,densityTerm,hz,mul_zero,sub_zero,norm_smul,norm_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (value_le i u t) (by positivity)
  · simpa only [norm_zero,mul_zero] using
      (hasDerivAt_iff_tendsto_slope.mp hd).norm.const_mul ‖component _ M i u‖

theorem densityRow_deriv (hp : ProfileJet ε M p Q) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (u : Jet (domain ε) M) (hj : j < M) (y : ℝ) :
    HasDerivAt (densityRow p u j) (densityRow p u (j+1) y) y := by
  let w (i : ℕ) := densityTerm p u (j+1) i y
  have he : densityRow p u (j+1) y =
      ∑ i ∈ Finset.range (j+1), (j.choose i:ℂ) • (w (i+1) + w i) :=
    (pascal_sum j w).symm
  rw [he]
  refine HasDerivAt.fun_sum (A := fun i t => (j.choose i:ℂ) • densityTerm p u j i t) ?_
  intro i hi
  exact (term_deriv hp h₀ hε u hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) y).const_smul (j.choose i:ℂ)

theorem profileProduct_regular (hp : ProfileJet ε M p Q) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (u : Jet (domain ε) M) :
    ContDiff ℝ M (profileProduct p u) ∧
      ∀ j ≤ M, iteratedDeriv j (profileProduct p u) = densityRow p u j := by
  have he (j : ℕ) (hj : j ≤ M) :
      iteratedDeriv j (profileProduct p u) = densityRow p u j := by
    induction j with
    | zero =>
      funext y
      simp [densityRow,densityTerm,profileProduct,mul_comm]
    | succ j ih =>
      rw [iteratedDeriv_succ,ih (Nat.le_of_succ_le hj)]
      exact funext fun y => (densityRow_deriv hp h₀ hε u hj y).deriv
  refine ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩,he⟩
  · intro j hj
    rw [he j hj]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const (y := (j.choose i:ℂ))).smul (term_continuous hp u hj i)
  · intro j hj
    rw [he j hj.le]
    exact fun y => (densityRow_deriv hp h₀ hε u hj y).differentiableAt

def rowBound (Q : ℝ) (u : Jet (domain ε) M) (j : ℕ) :=
  2^M * Q * ∑ i ∈ Finset.range (j+1), ‖component _ M i u‖

theorem profileProduct_bound (hp : ProfileJet ε M p Q) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (u : Jet (domain ε) M) (j : ℕ) (hj : j ≤ M) (y : ℝ) :
    ‖iteratedDeriv j (profileProduct p u) y‖ ≤ rowBound Q u j := by
  rw [(profileProduct_regular hp h₀ hε u).2 j hj,densityRow,rowBound,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hc : (j.choose i:ℝ) ≤ 2^M := by
    exact_mod_cast (Nat.choose_le_two_pow j i).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  rw [norm_smul,Complex.norm_natCast,densityTerm,norm_mul,mul_comm ‖value i u y‖,← mul_assoc]
  exact mul_le_mul (mul_le_mul hc (hp.bound _ ((Nat.sub_le j i).trans hj) y)
    (norm_nonneg _) (by positivity)) (value_le _ _ _) (norm_nonneg _)
    (mul_nonneg (by positivity) (hp.profile (Nat.zero_le M)).nonneg)

end GsqgSingular.Propagator
