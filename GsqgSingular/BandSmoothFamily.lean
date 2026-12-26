/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothWeight

@[expose] public section

/-!
# Uniform Fourier bounds for compact families of local multipliers

Joint smoothness in a parameter and the spatial variable gives uniform
bounds on all vertical derivatives on compact sets. Multipliers are
assumed to vanish away from a common compact set.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped FourierTransform ContDiff
namespace GsqgSingular.Band.Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Family (K : Set P) (m : P → ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry m)
  support : ∃ A : Set ℝ, IsCompact A ∧ ∀ p ∈ K, Function.support (m p) ⊆ A

variable {K : Set P} {m : P → ℝ → ℂ}

theorem Family.slice (h : Family K m) (p : P) : ContDiff ℝ ∞ (m p) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => (p,t)))

theorem Family.compact (h : Family K m) {p : P} (hp : p ∈ K) : HasCompactSupport (m p) := by
  obtain ⟨A,hA,ha⟩ := h.support
  exact HasCompactSupport.of_support_subset_isCompact hA (ha p hp)

theorem Family.vertical (h : Family K m) (n : ℕ) :
    ContDiff ℝ ∞ (fun w : P × ℝ => iteratedDeriv n (m w.1) w.2) := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact h.smooth
  | succ n ih =>
    let F := fun w : P × ℝ => iteratedDeriv n (m w.1) w.2
    have hf : ContDiff ℝ ∞ F := ih
    have he : (fun w : P × ℝ => iteratedDeriv (n+1) (m w.1) w.2) =
        fun w => (fderiv ℝ F w) (0,1) := by
      funext w
      rw [iteratedDeriv_succ]
      have hd : HasDerivAt (fun t : ℝ => (w.1,t)) (0,1) w.2 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
      exact (((hf.differentiable (by simp)) w).hasFDerivAt.comp_hasDerivAt _ hd).deriv
    rw [he]
    exact (hf.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

theorem compact_derivative_support {f : ℝ → ℂ} {A : Set ℝ} (hA : IsClosed A)
    (h : Function.support f ⊆ A) (n : ℕ) :
    Function.support (iteratedDeriv n f) ⊆ A := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact support_deriv_subset.trans (closure_minimal ih hA)

theorem Family.mass (h : Family K m) (hc : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, ∀ p ∈ K, (∫ z, ‖iteratedDeriv n (m p) z‖) ≤ C := by
  obtain ⟨A,hA,ha⟩ := h.support
  obtain ⟨C,hC⟩ := (hc.prod hA).exists_bound_of_continuousOn
    (h.vertical n).continuous.continuousOn
  let g := A.indicator (fun _ : ℝ => C)
  have hi : Integrable g := (integrableOn_const hA.measure_lt_top.ne).integrable_indicator
    hA.measurableSet
  refine ⟨∫ z, g z,fun p hp => ?_⟩
  refine integral_mono (smooth_iterated_integrable (h.slice p) (h.compact hp) n).norm hi ?_
  intro z
  by_cases hz : z ∈ A
  · rw [show g z = C from indicator_of_mem hz _]
    exact hC (p,z) ⟨hp,hz⟩
  have h₀ : iteratedDeriv n (m p) z = 0 := by
    by_contra hh
    exact hz (compact_derivative_support hA.isClosed (ha p hp) n hh)
  simp [g,hz,h₀]

theorem Family.decays (h : Family K m) (hc : IsCompact K) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, Decays (m p) r C := by
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨A,hA⟩ := h.mass hc 0
  obtain ⟨B,hB⟩ := h.mass hc n
  let C := A + ((2*π)^n)⁻¹ * B
  refine ⟨2^n * |C|,by positivity,fun p hp => ⟨by positivity,fun x => ?_⟩⟩
  have hi := smooth_iterated_integrable (h.slice p) (h.compact hp)
  have h₁ := Real.one_add_pow_mul_norm_fourier_le (n := n) ((h.slice p).of_le (by simp))
    (fun i _ => hi i) x
  have h₂ : (∫ z, ‖m p z‖) ≤ A := by simpa only [iteratedDeriv_zero] using hA p hp
  have h₃ : (1+|x|^n) * ‖𝓕 (m p) x‖ ≤ |C| :=
    h₁.trans ((add_le_add h₂ (mul_le_mul_of_nonneg_left (hB p hp) (by positivity))).trans
      (le_abs_self C))
  refine (mul_le_mul_of_nonneg_right ((W_mono hn.le x).trans (W_nat_le n x))
    (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

end GsqgSingular.Band.Smooth
