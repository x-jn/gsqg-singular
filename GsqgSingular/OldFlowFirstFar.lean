/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowFirstUniform
public import GsqgSingular.OldFlowExterior
public import GsqgSingular.TrialWidthsScale

@[expose] public section

/-!
# Uniform exterior error on the first cylinder
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale
open scoped ContDiff
open TrialUpdate (Trials)
open TrialWidths (TailBound younger_bound width_succ_le)
open OldField (rowVelocity scaled)
open Causal.Observed (cutoff cutoff_pos speed speed_solenoidal)
open PV.Convolution (exteriorVelocity)
set_option maxRecDepth 4096

variable {α δ l r K N : ℝ} {x : Point} {U V : Point → Point} {g Y : Field}

theorem add_error {E : Type*} [NormedAddCommGroup E] {x y z : E} {ε h : ℝ}
    (hK : 0 ≤ K) (h₀ : 0 ≤ h) (h₁ : ‖x-y‖ ≤ K*ε)
    (h₂ : ‖y-z‖ ≤ N*(h+ε)) : ‖x-z‖ ≤ (N+K)*(h+ε) := by
  calc
    ‖x-z‖ = ‖x-y+(y-z)‖ := congrArg norm (sub_add_sub_cancel _ _ _).symm
    _ ≤ ‖x-y‖+‖y-z‖ := norm_add_le _ _
    _ ≤ (N+K)*(h+ε) := by linarith only [h₁,h₂,mul_nonneg hK h₀]

theorem WaveDefect.perturb (h : WaveDefect α l 1 r N g Y U x)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (h₁ : ‖V x-U x‖ ≤ K*(l⁻¹)^400)
    (h₂ : ‖fderiv ℝ V x-fderiv ℝ U x‖ ≤ K*(l⁻¹)^400) :
    WaveDefect α l 1 r (N+K) g Y V x := by
  unfold WaveDefect Defect at h ⊢
  simp only [one_mul] at h ⊢
  exact ⟨add_error hK hr h₁ h.1,
    add_error hK (mul_nonneg (show 0 ≤ (l⁻¹)^30 by positivity) hr) h₂ h.2⟩

theorem scaled_unit (δ : ℝ) (U : Point → Point) (x : Point) :
    scaled δ (1,0) 0 U x = δ⁻¹ • U (δ • x) := by
  simp [scaled,rotation_apply,transpose_apply,dot,J_apply]

theorem scaled_unit_deriv (hδ : 0 < δ) (hU : ContDiff ℝ ∞ U) (x : Point) :
    fderiv ℝ (scaled δ (1,0) 0 U) x = fderiv ℝ U (δ • x) := by
  rw [OldField.scaled_fderiv hδ hU]
  apply ContinuousLinearMap.ext
  intro z
  simp [rotation_apply,transpose_apply,dot,J_apply]

theorem WaveDefect.perturb_first (h : WaveDefect α l 1 r N g Y (scaled δ (1,0) 0 U) x)
    (hδ : 0 < δ) (hK : 1 ≤ K) (hr : 0 ≤ r)
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (h₁ : ∀ z, PV.radius (V z-U z) ≤ δ*(l⁻¹)^400)
    (h₂ : ∀ z, ‖fderiv ℝ V z-fderiv ℝ U z‖ ≤ K*(l⁻¹)^400) :
    WaveDefect α l 1 r (N+K) g Y (scaled δ (1,0) 0 V) x := by
  refine h.perturb (zero_le_one.trans hK) hr ?_ ?_
  · rw [scaled_unit,scaled_unit,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ]
    exact ((PV.norm_le_radius _).trans (h₁ _)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hK) hδ.le)
  · rw [scaled_unit_deriv hδ hV,scaled_unit_deriv hδ hU]
    exact h₂ _

theorem row_jacobian (ha : 1 < α) (hu : α < 2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ b : ℝ in atTop, ∀ {first B c C c' C' : ℝ} {n : ℕ}
      {W : ℕ → Schauder.Window} {z : Trials W α b first c C} {y : ℕ → Stage b},
      0 < first → LayerScale.Growth b c' C' n (lengths y) → TailBound n z →
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
      ∀ i ≤ n, ∀ t ∈ Icc 0 (T b), ∀ x,
        ‖fderiv ℝ (rowVelocity ha hu B n z y i t) x -
          fderiv ℝ (speed ha hu.le B (T_pos b) n z i t) x‖ ≤ K*((L b i)⁻¹)^400 := by
  obtain ⟨A,_,hjet⟩ := OldField.far_gevrey ha hu
  refine ⟨max 1 (A^2),le_max_left _ _,?_⟩
  filter_upwards [first_exterior_small ha hu,eventually_all_L (eventually_ge_atTop (1:ℝ))]
    with b h hL
  intro first B c C c' C' n W z y hf hg hm he i hi t ht x
  have hδ := TrialWidths.positive hg hf (Nat.succ_le_succ hi) ht
  have hν := younger_bound (B := B) ha hu.le hf hg hm he hi ⟨t,ht⟩
  have hcm := younger_measurable ha hu B n z i ht
  have hd := cutoff_pos α b i
  have ho := OldField.solenoidal_exterior ha (mul_pos hδ hd) ((y i).F.unit t ht)
    hcm hν (TrialYoung.younger_even ha hu.le B n z i ⟨t,ht⟩)
  have hj := hjet hδ hd ((y i).F.unit t ht) hcm hν 1 x
  rw [norm_iteratedFDeriv_one,Nat.cast_one,sub_self,Real.rpow_zero,one_mul,
    show (1:ℝ)-α-1 = -α by ring,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] at hj
  have hV := speed_solenoidal ha hu B (T_pos b) n z i ht
  rw [rowVelocity,fderiv_add (hV.smooth.differentiable (by simp) x)
    (ho.smooth.differentiable (by simp) x),add_sub_cancel_left]
  have hx := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (H_pos b (i+1)).le)
    (Real.rpow_pos_of_pos hd (-α)).le
  have hsize := (le_mul_of_one_le_right hx (one_le_pow₀ (hL i) (n := 6))).trans (h i)
  refine hj.trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_max_right _ _) hsize hx (le_trans zero_le_one (le_max_left _ _))

end GsqgSingular.OldFlow
end
