/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyTwoTime
public import GsqgSingular.OldFlowBox
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-!
# Backward control of the triangular drift

The two forcing budgets have distinct costs. The horizontal integrating
factor uses ratios of earlier to later stretch, so no absolute upper
bound on the total stretching enters this estimate.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open MovingFrame

variable {a d c S R r t u : ℝ} {f g h v : ℝ → ℝ} {M : ℝ → Mat}
  {F : Frame S M} {U : Velocity} {X : ℝ → Point}

theorem backward_increment (had : a ≤ d) (hf : ContinuousOn f (Icc a d))
    (hd : ∀ s ∈ Ioo a d, DifferentiableAt ℝ f s)
    (hh : IntervalIntegrable h volume a d)
    (hb : ∀ᵐ s, s ∈ Ioo a d → |deriv f s| ≤ h s) :
    |f a| ≤ |f d| + ∫ s in a..d, h s := by
  have h' : (fun s => ‖deriv f s‖) ≤ᵐ[volume.restrict (Ioo a d)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hb] with s hs hs'
    exact (Real.norm_eq_abs (deriv f s)).trans_le (hs' hs)
  have hi : IntervalIntegrable (deriv f) volume a d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le had,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact Integrable.mono' (hh.1.mono_set Ioo_subset_Ioc_self)
      (measurable_deriv f).aestronglyMeasurable h'
  have he : |f d - f a| ≤ ∫ s in a..d, h s := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le had hf
      (fun s hs => (hd s hs).hasDerivAt) hi,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm had).trans
      (intervalIntegral.integral_mono_ae_restrict had hi.norm hh ?_)
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rw [abs_sub_comm] at he
  linarith only [he,abs_sub_abs_le_abs_sub (f a) (f d)]

def weighted (g : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (g a)^2 * f s / (g s)^2

theorem weighted_derivative {q : ℝ}
    (hp : 0 < g t) (hg : HasDerivAt g (c*g t) t)
    (hf : HasDerivAt f (2*c*f t + q) t) (a : ℝ) :
    HasDerivAt (weighted g a f) ((g a / g t)^2 * q) t := by
  apply ((hf.const_mul ((g a)^2)).fun_div (hg.fun_pow 2) (pow_ne_zero _ hp.ne')).congr_deriv
  norm_num
  field_simp
  ring

theorem weighted_increment (had : a ≤ d) (hf : ContinuousOn f (Icc a d))
    (hg : ContinuousOn g (Icc a d)) (hp : ∀ s ∈ Icc a d, 0 < g s)
    (hr : ∀ s ∈ Icc a d, g a ≤ 2*g s)
    (hd : ∀ s ∈ Ioo a d, DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ g s)
    (hh : IntervalIntegrable h volume a d)
    (hb : ∀ᵐ s, s ∈ Ioo a d → ∃ c q,
      HasDerivAt g (c*g s) s ∧ HasDerivAt f (2*c*f s + q) s ∧ |q| ≤ h s) :
    |f a| ≤ 4*|f d| + 4*∫ s in a..d, h s := by
  have ha := hp a (left_mem_Icc.mpr had)
  have hu (s : ℝ) (hs : s ∈ Icc a d) : (g a / g s)^2 ≤ 4 := by
    have h₀ := div_pos ha (hp s hs)
    have h₂ := (div_le_iff₀ (hp s hs)).mpr (hr s hs)
    nlinarith only [h₀,h₂]
  have hc : ContinuousOn (weighted g a f) (Icc a d) :=
    (continuousOn_const.mul hf).div (hg.pow 2) (fun s hs => pow_ne_zero 2 (hp s hs).ne')
  have hi : ∀ s ∈ Ioo a d, DifferentiableAt ℝ (weighted g a f) s :=
    fun s hs => ((differentiableAt_const (c := (g a)^2)).mul (hd s hs).1).div
      ((hd s hs).2.pow 2) (pow_ne_zero 2 (hp s (Ioo_subset_Icc_self hs)).ne')
  have ht := backward_increment had hc hi (hh.const_mul 4) (by
    filter_upwards [hb] with s he hs
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨c,q,hg',hf',hq⟩ := he hs
    rw [(weighted_derivative (hp s hs') hg' hf' a).deriv,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (hu s hs') hq (abs_nonneg _) (by norm_num))
  have he : weighted g a f a = f a := by unfold weighted; field_simp
  have he' : weighted g a f d = (g a/g d)^2*f d := by
    rw [weighted,div_pow,div_mul_eq_mul_div]
  rw [he,he',abs_mul,abs_of_nonneg (sq_nonneg (g a/g d)),intervalIntegral.integral_const_mul] at ht
  exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_right (hu d (right_mem_Icc.mpr had))
    (abs_nonneg _)) _)


/-- Local control only, for almost every physical time. -/
def Zone (F : Frame S M) (w : ℝ) (U : Velocity) (R : ℝ) (h v : ℝ → ℝ) : Prop :=
  OldFlow.Budget h 0 S ∧ OldFlow.Budget v 0 S ∧
  ∀ᵐ s, s ∈ Ioo 0 S → ∀ x : Point, |x.1| < R → |x.2| < 13/20 →
    |shear (M s) (F.e s) * x.2 + (F.residual w U s x).1| ≤ h s ∧
    |(F.residual w U s x).2| ≤ v s

variable {w : ℝ}

/-- The coordinate estimates use the true instantaneous factor of the frame. -/
theorem Zone.on_segment (hz : Zone F w U R h v)
    (hr : ∀ a ∈ Icc 0 S, ∀ s ∈ Icc a S, F.g a ≤ 2*F.g s)
    (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt X
      (F.drift s (X s) + F.residual w U s (X s)) (Icc 0 S) s)
    (ha : a ∈ Icc 0 S)
    (hp : ∀ s ∈ Ioo a S, |(X s).1| < R ∧ |(X s).2| < 13/20) :
    |(X a).1| ≤ 4*|(X S).1| + 4*(∫ s in (0:ℝ)..S, h s) ∧
    |(X a).2| ≤ |(X S).2| + ∫ s in (0:ℝ)..S, v s := by
  have hsub : Icc a S ⊆ Icc 0 S := Icc_subset_Icc_left ha.1
  have hsub' : Ioo a S ⊆ Ioo 0 S := Ioo_subset_Ioo_left ha.1
  have hc : ContinuousOn X (Icc a S) :=
    fun s hs => (hd s (hsub hs)).continuousWithinAt.mono hsub
  have hg : ContinuousOn F.g (Icc a S) :=
    fun s hs => (F.dg s (hsub hs)).continuousWithinAt.mono hsub
  have hx (s : ℝ) (hs : s ∈ Ioo a S) :
      HasDerivAt X (F.drift s (X s) + F.residual w U s (X s)) s :=
    (hd s (Ioo_subset_Icc_self (hsub' hs))).hasDerivAt
      (Icc_mem_nhds (hsub' hs).1 (hsub' hs).2)
  have hg' (s : ℝ) (hs : s ∈ Ioo a S) :
      HasDerivAt F.g (chi (M s) (F.e s) * F.g s) s :=
    (F.dg s (Ioo_subset_Icc_self (hsub' hs))).hasDerivAt
      (Icc_mem_nhds (hsub' hs).1 (hsub' hs).2)
  constructor
  · refine le_trans ?_ (add_le_add_right
      (mul_le_mul_of_nonneg_left (hz.1.part ha.1 ha.2 le_rfl) (by norm_num : (0:ℝ) ≤ 4))
      (4*|(X S).1|))
    refine weighted_increment ha.2 hc.fst hg (fun s hs => F.positive s (hsub hs))
      (hr a ha) (fun s hs => ⟨(hx s hs).differentiableAt.fst,(hg' s hs).differentiableAt⟩)
      (hz.1.sub ha.1 ha.2 le_rfl) ?_
    filter_upwards [hz.2.2] with s he hs
    refine ⟨_,_,hg' s hs,?_,(he (hsub' hs) _ (hp s hs).1 (hp s hs).2).1⟩
    simpa [Frame.drift,add_assoc] using (hx s hs).hasFDerivAt.fst.hasDerivAt
  · refine le_trans ?_ (add_le_add_right (hz.2.1.part ha.1 ha.2 le_rfl) |(X S).2|)
    refine backward_increment ha.2 hc.snd (fun s hs => (hx s hs).differentiableAt.snd)
      (hz.2.1.sub ha.1 ha.2 le_rfl) ?_
    filter_upwards [hz.2.2] with s he hs
    have hy : HasDerivAt (fun r => (X r).2) (F.residual w U s (X s)).2 s := by
      simpa [Frame.drift] using (hx s hs).hasFDerivAt.snd.hasDerivAt
    rw [hy.deriv]
    exact (he (hsub' hs) _ (hp s hs).1 (hp s hs).2).2

theorem Zone.backward (hz : Zone F w U R h v)
    (hr : ∀ a ∈ Icc 0 S, ∀ s ∈ Icc a S, F.g a ≤ 2*F.g s)
    (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt X
      (F.drift s (X s) + F.residual w U s (X s)) (Icc 0 S) s)
    (h₁ : 4*|(X S).1| + 4*(∫ s in (0:ℝ)..S, h s) < R)
    (h₂ : |(X S).2| < 11/20) (hv : (∫ s in (0:ℝ)..S, v s) ≤ 1/100) :
    ∀ s ∈ Icc 0 S, |(X s).1| < R ∧ |(X s).2| < 14/25 := by
  let j := fun s => max (|(X s).1|-R) (|(X s).2|-14/25)
  have hc : ContinuousOn X (Icc 0 S) := fun s hs => (hd s hs).continuousWithinAt
  have hj : ContinuousOn j (Icc 0 S) :=
    (hc.fst.abs.sub (continuousOn_const (c := R))).sup
      (hc.snd.abs.sub (continuousOn_const (c := 14/25)))
  have hiff (s : ℝ) : j s < 0 ↔ |(X s).1| < R ∧ |(X s).2| < 14/25 := by
    unfold j
    rw [max_lt_iff,sub_neg,sub_neg]
  intro s hs
  by_contra hbad
  have hcl : IsClosed (Icc 0 S ∩ j ⁻¹' Ici 0) :=
    hj.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hk := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨a,⟨ha,ha'⟩,hm⟩ := hk.exists_isGreatest ⟨s,hs,not_lt.mp (mt (hiff s).mp hbad)⟩
  have hp (r : ℝ) (hr : r ∈ Ioo a S) : |(X r).1| < R ∧ |(X r).2| < 13/20 := by
    have he : j r < 0 := by
      by_contra! hn
      exact hr.1.not_ge (hm ⟨⟨ha.1.trans hr.1.le,hr.2.le⟩,hn⟩)
    obtain ⟨h,h'⟩ := (hiff r).mp he
    exact ⟨h,by linarith⟩
  obtain ⟨hX,hY⟩ := hz.on_segment hr hd ha hp
  exact (not_lt.mpr ha') ((hiff a).mpr ⟨hX.trans_lt h₁,by linarith only [hY,h₂,hv]⟩)

end Geometry
end GsqgSingular.RecoveryEnergy
