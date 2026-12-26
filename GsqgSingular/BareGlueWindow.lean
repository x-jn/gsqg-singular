/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueInterpolation
public import GsqgSingular.BareGlueTransfer

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-!
# A fixed smooth localization for the pointwise comparison
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue
open EarlyEnergy
open GlobalEnergy (SupBound)
attribute [local instance] EarlyEnergy.planeHaar

variable {M D A : ℝ} {f ψ : Field} {x : Point}

def core : ContDiffBump (0:Point) := ⟨9/2,5,by norm_num,by norm_num⟩

def window (D : ℝ) : Field := fun x => core (D⁻¹ • x)

theorem window_smooth (D : ℝ) : ContDiff ℝ ∞ (window D) :=
  core.contDiff.comp (contDiff_const_smul (D⁻¹))

theorem window_bound (D : ℝ) (x : Point) : |window D x| ≤ 1 := by
  unfold window
  rw [abs_of_nonneg core.nonneg]
  exact core.le_one

theorem window_near (hd : 0 < D) (hx : ‖x‖ ≤ 4*D) : window D =ᶠ[𝓝 x] 1 := by
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by linarith : ‖x‖ < 9/2*D))] with y hy
  apply core.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < D⁻¹),
    inv_mul_le_iff₀ hd]
  change ‖y‖ ≤ D * (9/2)
  linarith

theorem window_zero (hd : 0 < D) (hx : 5*D ≤ ‖x‖) : window D x = 0 := by
  apply core.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < D⁻¹),
    le_inv_mul_iff₀ hd]
  change D*5 ≤ ‖x‖
  linarith


theorem window_compact (hd : 0 < D) : HasCompactSupport (window D) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (5*D))
    fun _ hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun hg => hx (window_zero hd hg.le))

theorem window_estimate : ∃ C : ℝ, 0 ≤ C ∧
    ∀ D : ℝ, 1 ≤ D → JetBound (5*D) 40 (window D) C := by
  obtain ⟨C,hC,h⟩ := core.hasCompactSupport.exists_bound_iteratedFDeriv
    (show ContDiff ℝ ∞ core from core.contDiff) 40
  refine ⟨C,hC,fun R hR => on_box_of_iterated ((window_smooth R).of_le (by simp)) ?_⟩
  intro j hj x _
  unfold window
  rw [iteratedFDeriv_comp_const_smul (R⁻¹) (show ContDiff ℝ (j:ℕ) core from core.contDiff),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hR)) j)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
    (inv_nonneg.mpr (zero_le_one.trans hR)) (inv_le_one_of_one_le₀ hR))).trans (h _ hj _)

def windowCost := window_estimate.choose

theorem windowCost_nonneg : 0 ≤ windowCost := window_estimate.choose_spec.1

theorem window_product (hd : 1 ≤ D) (hf : ContDiff ℝ (40:ℕ) f)
    (hA : 0 ≤ A) (ha : JetBound (5*D) 40 f A) :
    Cb 40 (window D*f) (2^40*(windowCost*A)) := by
  have hh : ContDiff ℝ (40:ℕ) (window D) := (window_smooth D).of_le (by simp)
  have hC := windowCost_nonneg
  refine ⟨hh.mul hf,by positivity,?_⟩
  intro w hw x
  rcases le_or_gt ‖x‖ (5*D) with hl|hl
  · exact ((window_estimate.choose_spec.2 D hd).prod ha hh hf hC hA) w hw x hl
  have hz : window D*f =ᶠ[𝓝 x] 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hl)] with y hy
    simp [window_zero (zero_lt_one.trans_le hd) hy.le]
  rw [GlobalEnergy.jet_local hz]
  rw [GlobalEnergy.jet_zero,Pi.zero_apply,abs_zero]
  positivity

theorem local_interpolation (hd : 1 ≤ D) (hM : 8 ≤ M)
    (hf : ContDiff ℝ (40:ℕ) f) (hA : 0 ≤ A) (ha : JetBound (5*D) 40 f A)
    (hA' : 2^40*(windowCost*A) ≤ exp M)
    (hψ : Test ψ) (he : area (ψ*f) ≤ exp (-80000*M))
    (hone : ∀ y, ‖y‖ ≤ 5*D → ψ y = 1) :
    JetBound (4*D) 12 f (exp (-15000*M)) := by
  have h₀ := zero_lt_one.trans_le hd
  have hw := window_product hd hf hA ha
  have ht : HasCompactSupport (window D*f) := (window_compact h₀).mul_right
  have hb : Cb 40 (window D*f) (exp M) :=
    ⟨hw.reg,(exp_pos _).le,fun w hk x => (hw.bound w hk x).trans hA'⟩
  have harea : area (window D*f) ≤ area (ψ*f) := by
    have htest : Test (window D*f) := ⟨hw.reg.continuous,ht⟩
    refine integral_mono htest.int_sq (hψ.mul hf.continuous).int_sq ?_
    intro x
    apply sq_le_sq.mpr
    rw [Pi.mul_apply,Pi.mul_apply,abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rcases le_or_gt ‖x‖ (5*D) with h|h
    · rw [hone _ h,abs_one]
      exact window_bound _ _
    rw [window_zero h₀ h.le,abs_zero]
    exact abs_nonneg _
  have he' := area_interpolation hM hb ht (harea.trans he)
  intro w hk x hx
  have hg : f =ᶠ[𝓝 x] window D*f := by
    filter_upwards [window_near h₀ hx] with y hy
    change window D y = 1 at hy
    rw [Pi.mul_apply,hy,one_mul]
  rw [GlobalEnergy.jet_local hg]
  exact he' w hk x

end GsqgSingular.BareGlue
