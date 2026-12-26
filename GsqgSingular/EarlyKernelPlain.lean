/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernel
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# Ordinary convolution in the characteristic equation

The top-order derivative of a transported scalar can be moved back onto
the input without paying an extra derivative. In the opposite direction,
differentiating the smooth kernel gives exact incompressibility even on
merely continuous inputs.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology Convolution

namespace GsqgSingular.EarlyKernel
open PV PV.Convolution EarlyProfile
open GlobalEnergy (Word jet step axis)

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α d ε : ℝ} {k f : Field} {n : ℕ}

/-- Scalar ordinary convolution. Its defining integral is the same as
EarlyEnergy.act. -/
def plain (k f : Field) (x : Point) : ℝ := ∫ z, k z * f (x-z)

theorem plain_integrable (hc : Continuous k) (hs : HasCompactSupport k)
    (hf : Continuous f) (x : Point) : Integrable (fun z => k z * f (x-z)) :=
  (hc.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (hs.mul_right (f' := fun z => f (x-z)))

theorem plain_eq_action (hc : Continuous k) (hs : HasCompactSupport k)
    (ho : ∀ z, k (-z) = -k z) (hf : Continuous f) : plain k f = action k f := by
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hs
  have hz : (∫ z, k z) = 0 := by
    have h := integral_neg_eq_self k volume
    simp_rw [ho] at h
    rw [integral_neg] at h
    linarith
  funext x
  simp_rw [action, mul_sub, integral_sub (plain_integrable hc hs hf x) (hi.mul_const _),
    integral_mul_const, hz, zero_mul, sub_zero]
  rfl

theorem plain_step (hc : Continuous k) (hs : HasCompactSupport k)
    (hf : ContDiff ℝ 1 f) (i : Bool) : step 1 i (plain k f) = plain k (step 1 i f) := by
  funext x
  have hD := hf.continuous_fderiv one_ne_zero
  let D (y z : Point) := k z • fderiv ℝ f (y-z)
  have hm (y : Point) : Continuous (D y) :=
    hc.smul (hD.comp (continuous_const.sub continuous_id))
  have hi : Integrable (D x) := (hm x).integrable_of_hasCompactSupport
    (hs.smul_right (f' := fun z => fderiv ℝ f (x-z)))
  have hb := ((isCompact_closedBall x 1).prod hs.isCompact).image
    (continuous_fst.sub continuous_snd)
  obtain ⟨A,hA⟩ := hb.exists_bound_of_continuousOn hD.continuousOn
  have hb (z y : Point) (hy : y ∈ Metric.ball x 1) : ‖D y z‖ ≤ ‖k z‖ * A := by
    by_cases hz : k z = 0
    · simp [D, hz]
    rw [show D y z = k z • fderiv ℝ f (y-z) from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_left
      (hA (y-z) ⟨(y,z), ⟨Metric.ball_subset_closedBall hy, subset_tsupport k hz⟩, rfl⟩)
      (norm_nonneg _)
  have hd : HasFDerivAt (plain k f) (∫ z, D x z) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y z => k z * f (y-z)) (F' := D) (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y => (plain_integrable hc hs hf.continuous y).aestronglyMeasurable)
      (plain_integrable hc hs hf.continuous x) hi.aestronglyMeasurable
      (Eventually.of_forall hb) ((hc.integrable_of_hasCompactSupport hs).norm.mul_const A) ?_
    filter_upwards with z y _
    have h : HasFDerivAt (fun w => f (w-z)) (fderiv ℝ f (y-z)) y := by
      simpa using! (hf.differentiable one_ne_zero (y-z)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub (hasFDerivAt_const z y))
    exact h.const_smul (k z)
  rw [step, hd.fderiv, ContinuousLinearMap.integral_apply hi]
  rfl

theorem plain_jet (hc : Continuous k) (hs : HasCompactSupport k)
    (hf : ContDiff ℝ n f) {w : Word} (hw : w.length ≤ n) :
    jet 1 w (plain k f) = plain k (jet 1 w f) := by
  induction w using List.reverseRecOn generalizing n f with
  | nil => rfl
  | append_singleton w i ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have hd : ContDiff ℝ n (step 1 i f) :=
        (hf.fderiv_right (m := n) (by simp)).clm_apply contDiff_const
      rw [GlobalEnergy.jet_snoc, GlobalEnergy.jet_snoc,
        plain_step hc hs (hf.of_le (by simp)), ih hd (by simpa using hw)]

theorem conv_integrable (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (hf : Continuous f)
    (x : Point) : Integrable (fun z => f (x-z) • kc α d ε z) :=
  ((hf.comp (continuous_const.sub continuous_id)).smul (kc_smooth α d hε).continuous
    ).integrable_of_hasCompactSupport ((kc_compact α ε hd).smul_left (f := fun z => f (x-z)))

theorem conv_component (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (hf : Continuous f)
    (i : Bool) :
    (fun x => component i (conv (kc α d ε) f x)) = plain (kcComp α d ε i) f := by
  funext x
  have hi := conv_integrable α hd hε hf x
  cases i
  · change (∫ z, f (x-z) • kc α d ε z).1 = _
    rw [fst_integral hi]
    simp only [plain, kcComp, component, Bool.false_eq_true, ↓reduceIte, Prod.smul_fst,
      smul_eq_mul, mul_comm]
  · change (∫ z, f (x-z) • kc α d ε z).2 = _
    rw [snd_integral hi]
    simp only [plain, kcComp, component, ↓reduceIte, Prod.smul_snd, smul_eq_mul, mul_comm]

theorem conv_eq_action (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (hf : Continuous f)
    (i : Bool) :
    (fun x => component i (conv (kc α d ε) f x)) = action (kcComp α d ε i) f := by
  rw [conv_component α hd hε hf]
  exact plain_eq_action (kcComp_smooth α d hε i).continuous (kcComp_compact α ε hd i)
    (fun z => by cases i <;> simp [kcComp, kc_odd α d hε, component]) hf

theorem conv_jet (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (hf : ContDiff ℝ n f)
    (i : Bool) {w : Word} (hw : w.length ≤ n) :
    jet 1 w (fun x => component i (conv (kc α d ε) f x)) =
      plain (kcComp α d ε i) (jet 1 w f) := by
  rw [conv_component α hd hε hf.continuous]
  exact plain_jet (kcComp_smooth α d hε i).continuous (kcComp_compact α ε hd i) hf hw

private theorem plain_conv (k f : Field) :
    plain k f = f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k := by
  funext x
  rw [convolution_lsmul_swap]
  simp only [plain, smul_eq_mul, mul_comm]

theorem plain_smooth (hk : ContDiff ℝ ∞ k) (hs : HasCompactSupport k)
    (hf : Continuous f) : ContDiff ℝ ∞ (plain k f) := by
  rw [plain_conv]
  exact hs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf.locallyIntegrable hk

theorem plain_fderiv (hk : ContDiff ℝ ∞ k) (hs : HasCompactSupport k)
    (hf : Continuous f) (x v : Point) :
    fderiv ℝ (plain k f) x v = ∫ z, f (x-z) * fderiv ℝ k z v := by
  have hi : Integrable (fun z => f (x-z) • fderiv ℝ k z) :=
    ((hf.comp (continuous_const.sub continuous_id)).smul
      (hk.continuous_fderiv (by simp))).integrable_of_hasCompactSupport ((hs.fderiv ℝ).smul_left (f := fun z => f (x-z)))
  have hd : HasFDerivAt (plain k f) (∫ z, f (x-z) • fderiv ℝ k z) x := by
    rw [plain_conv, ← convolution_lsmul_swap]
    exact hs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hf.locallyIntegrable (hk.of_le (by simp)) x
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hi]
  rfl

theorem conv_divergence (α : ℝ) (hd : 0 < d) (hε : 0 < ε) (hf : Continuous f) :
    FourierDeriv.divergence (conv (kc α d ε) f) = 0 := by
  have ht (z : Point) : fderiv ℝ (kcComp α d ε false) z (1,0) =
      -fderiv ℝ (kcComp α d ε true) z (0,1) :=
    eq_neg_of_add_eq_zero_left (congrFun (kc_divergence α d hε) z)
  funext x
  change fderiv ℝ (fun w => component false (conv (kc α d ε) f w)) x (1,0) +
    fderiv ℝ (fun w => component true (conv (kc α d ε) f w)) x (0,1) = 0
  rw [conv_component α hd hε hf, conv_component α hd hε hf,
    plain_fderiv (kcComp_smooth α d hε false) (kcComp_compact α ε hd false) hf,
    plain_fderiv (kcComp_smooth α d hε true) (kcComp_compact α ε hd true) hf]
  simp_rw [ht, mul_neg, integral_neg, neg_add_cancel]

end GsqgSingular.EarlyKernel
