/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PVCommutator
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# The horizontal cutoff in the regularized equation

Reuse the one-dimensional taper in the square potential. Its derivative
bounds at all fixed orders hold uniformly over all radii R ≥ 1.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal

namespace GsqgSingular.EarlyProfile
open PV.Convolution (taper taper_smooth taper_zero taper_even taper_mem taper_one)
open GlobalEnergy (Word jet step axis)

variable {R x : ℝ}

def cutoff (R x : ℝ) := taper ((2*R)⁻¹ * x)

theorem cutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (cutoff R) :=
  taper_smooth.comp (contDiff_const.mul contDiff_id)

theorem cutoff_even (R x : ℝ) : cutoff R (-x) = cutoff R x := by
  rw [cutoff,cutoff,mul_neg,taper_even]

theorem cutoff_le (R x : ℝ) : ‖cutoff R x‖ ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := taper_mem ((2*R)⁻¹*x)
  rw [cutoff,Real.norm_of_nonneg h₁]
  exact h₂

theorem cutoff_one (hR : 0 < R) (hx : |x| ≤ R) : cutoff R x = 1 := by
  apply taper_one
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (2*R)⁻¹),
    inv_mul_le_iff₀ (by positivity)]
  linarith

theorem cutoff_zero (hR : 0 < R) (hx : 2*R ≤ |x|) : cutoff R x = 0 := by
  apply taper_zero
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (2*R)⁻¹),
    le_inv_mul_iff₀ (by positivity),mul_one]
  exact hx

theorem taper_compact : HasCompactSupport taper := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_
  intro y hy
  apply abs_le.mp
  exact le_of_not_gt fun hh => hy (taper_zero (by rw [Real.norm_eq_abs]; exact hh.le))

theorem cutoff_derivative (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ j ≤ m, ∀ x,
      |iteratedDeriv j (cutoff R) x| ≤ (2*R)⁻¹ ^ j * C := by
  obtain ⟨C,hC,h⟩ := taper_compact.exists_bound_iteratedFDeriv taper_smooth m
  refine ⟨C,hC,fun R hR j hj x => ?_⟩
  have hp := zero_lt_one.trans_le hR
  have hreg : ContDiff ℝ j taper := taper_smooth.of_le (by simp)
  unfold cutoff
  rw [iteratedDeriv_comp_const_mul hreg,abs_mul,abs_of_pos (by positivity : 0 < (2*R)⁻¹ ^ j)]
  have hu := h j hj ((2*R)⁻¹ * x)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hu
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem cutoff_lipschitz :
    ∃ J : ℝ≥0, ∀ R : ℝ, 1 ≤ R → LipschitzWith J (cutoff R) := by
  obtain ⟨C,hC,h⟩ := cutoff_derivative 1
  refine ⟨⟨C,hC⟩,fun R hR => lipschitzWith_of_nnNorm_deriv_le
    ((cutoff_smooth R).differentiable (by simp)) ?_⟩
  intro x
  have hb := h R hR 1 le_rfl x
  rw [iteratedDeriv_one,pow_one] at hb
  change ‖deriv (cutoff R) x‖ ≤ C
  rw [Real.norm_eq_abs]
  exact hb.trans (mul_le_of_le_one_left hC (inv_le_one_of_one_le₀ (by linarith)))

theorem step_fst {f : ℝ → ℝ} (hf : Differentiable ℝ f) (i : Bool) :
    step 1 i (fun z : Point => f z.1) =
      if i then 0 else fun z : Point => deriv f z.1 := by
  funext z
  have he := (hf z.1).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  change fderiv ℝ (f ∘ Prod.fst) z ((1:ℝ) • axis i) = _
  rw [he.fderiv,one_smul,ContinuousLinearMap.comp_apply]
  cases i
  · rfl
  · change fderiv ℝ f z.1 0 = 0
    exact map_zero _

theorem jet_fst {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (w : Word) :
    jet 1 w (fun z : Point => f z.1) =
      if true ∈ w then 0 else fun z : Point => iteratedDeriv w.length f z.1 := by
  induction w with
  | nil => simp [jet]
  | cons i w ih =>
    rw [jet, ih]
    by_cases h : true ∈ w
    · rw [ite_eq_left h, ite_eq_left (List.mem_cons_of_mem i h)]
      funext z
      simp [step]
    · rw [ite_eq_right h, step_fst (hf.differentiable_iteratedDeriv _ (by simp))]
      cases i <;> simp [h,iteratedDeriv_succ]

theorem cutoff_jet (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ w : Word, w.length ≤ m → ∀ z : Point,
      |jet 1 w (fun x => cutoff R x.1) z| ≤ C := by
  obtain ⟨C,hC,h⟩ := cutoff_derivative m
  refine ⟨C,hC,fun R hR w hw z => ?_⟩
  rw [jet_fst (cutoff_smooth R)]
  split
  · simpa using hC
  · have hp := zero_lt_one.trans_le hR
    exact (h R hR _ hw _).trans (mul_le_of_le_one_left hC
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))))

end GsqgSingular.EarlyProfile

