/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.StripMollify

@[expose] public section

/-!
# High derivative errors at the initial time

A single additional vertical or horizontal derivative pays for a factor
ε. The radius of the horizontal cut-off does not enter the estimate.
The argument works for the maximum norm on the plane, including in
the intermediate spaces of multilinear maps.
-/

noncomputable section
open MeasureTheory Function Metric Real Set ContinuousLinearMap
open scoped Convolution ContDiff
namespace GsqgSingular.StripMollify

variable {w R ε : ℝ} {W : Field}

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem error_conv (hε : 0 < ε) (k : ℕ) (x : Point)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Point → E} (hc : HasCompactSupport g) (hg : ContDiff ℝ (k+1 : ℕ) g)
    {K : ℝ} (hK : ∀ z, ‖iteratedFDeriv ℝ (k+1) g z‖ ≤ K) :
    ‖iteratedFDeriv ℝ k ((kernel ε ⋆[lsmul ℝ ℝ, volume] g) - g) x‖ ≤ K*ε := by
  induction k generalizing E with
  | zero =>
    have h₁ : ContDiff ℝ 1 g := by simpa using hg
    have hd (z : Point) : ‖fderiv ℝ g z‖ ≤ K := by
      simpa only [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] using hK z
    have hp := (norm_nonneg _).trans (hd 0)
    rw [norm_iteratedFDeriv_zero, Pi.sub_apply, ← dist_eq_norm_sub]
    apply dist_convolution_le (mul_nonneg hp hε.le) (kernel_support hε)
      (kernel_nonneg ε) (kernel_mass hε) h₁.continuous.aestronglyMeasurable
    intro y hy
    rw [dist_eq_norm_sub]
    exact ((convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => h₁.differentiable one_ne_zero z) (fun z _ => hd z)
      (mem_univ x) (mem_univ y)).trans
      (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hy).le hp)
  | succ k ih =>
    have h₁ : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_pos (k+1))
    have hd : fderiv ℝ ((kernel ε ⋆[lsmul ℝ ℝ, volume] g) - g) =
        (kernel ε ⋆[lsmul ℝ ℝ, volume] fderiv ℝ g) - fderiv ℝ g := by
      funext z
      have hl : LocallyIntegrable (kernel ε) volume :=
        (kernel_smooth ε).continuous.locallyIntegrable
      have hs := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hl h₁ z
      rw [(hs.sub (h₁.differentiable one_ne_zero z).hasFDerivAt).fderiv]
      rfl
    rw [← norm_iteratedFDeriv_fderiv, hd]
    refine ih (hc.fderiv ℝ) (hg.fderiv_right (by simp)) ?_
    intro z
    rw [norm_iteratedFDeriv_fderiv]
    exact hK z

def raw (R w : ℝ) (W : Field) (z : Point) : ℝ := truncate R W (w⁻¹ • z)

theorem raw_reg {m : ℕ} (hs : ContDiff ℝ m W) (R w : ℝ) :
    ContDiff ℝ m (raw R w W) :=
  (truncate_smooth hs R).comp (contDiff_id.const_smul w⁻¹)

theorem scale_jet {g : Field} {k : ℕ} (hg : ContDiff ℝ k g) (hw : 0 < w) (z : Point) :
    w^k * ‖iteratedFDeriv ℝ k (fun x => g (w⁻¹ • x)) z‖ =
      ‖iteratedFDeriv ℝ k g (w⁻¹ • z)‖ := by
  rw [iteratedFDeriv_comp_const_smul _ hg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (w⁻¹)^k), ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hw.ne', one_pow, one_mul]

theorem raw_bound {k : ℕ} (hs : ContDiff ℝ k W) (hR : 1 ≤ R)
    (hw : 0 < w) {C : ℕ → ℝ}
    (hC : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i W x‖ ≤ C i) (z : Point) :
    w^k * ‖iteratedFDeriv ℝ k (raw R w W) z‖ ≤ uniformBound C k := by
  unfold raw
  rw [scale_jet (truncate_smooth hs R) hw]
  exact truncate_derivative hs hR hC _

theorem initial_raw_error {k : ℕ} (h : Slice W) (hs : ContDiff ℝ (k+1 : ℕ) W)
    (hR : 1 ≤ R) (hw : 0 < w) (hε : 0 < ε) {C : ℕ → ℝ}
    (hC : ∀ i ≤ k+1, ∀ x, ‖iteratedFDeriv ℝ i W x‖ ≤ C i) (z : Point) :
    w^k * ‖iteratedFDeriv ℝ k (initial R ε w W - raw R w W) z‖ ≤
      uniformBound C (k+1) * ε := by
  have hs' := truncate_smooth hs R
  have hg : ContDiff ℝ k (average R ε W - truncate R W) :=
    ((average_smooth hs.continuous R hε).of_le (by simp)).sub (hs'.of_le (by simp))
  change w^k * ‖iteratedFDeriv ℝ k
    (fun x => (average R ε W - truncate R W) (w⁻¹ • x)) z‖ ≤ _
  rw [scale_jet hg hw]
  exact error_conv hε k _ (truncate_compact h hR) hs' (truncate_derivative hs hR hC)

end GsqgSingular.StripMollify
