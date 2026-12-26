module

public import GsqgSingular.PropagatorJetGrowth
public import GsqgSingular.PropagatorLipschitz
public import GsqgSingular.HyperplaneCompare

@[expose] public section

/-! # The frozen line and its residual in the moving equation

The source used for the principal-wave difference is the direct
operator difference. In particular no estimate here divides by the
frequency or invokes a lower bound for the varying coefficient.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Horizontal.VerticalJet
open Hyperplane (Schedule radius radius_pos radius_mono radius_continuous)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E} {X : ℝ → E} {x y : E}
    {a b s h r₀ : ℝ}

theorem frozen_line [CompleteSpace E] (hab : a ≤ b) (he : B y = h • y) (r₀ : ℝ) :
    Solves (fun _ => B) 0 a b a (radius h r₀ a • y) (fun r => radius h r₀ r • y) := by
  let Y (r : ℝ) := radius h r₀ r • y
  have hY (r : ℝ) (_ : r ∈ Icc a b) : HasDerivWithinAt Y (B (Y r)) (Icc a b) r := by
    have hd := ((((hasDerivAt_id' r).const_mul h).exp).const_mul r₀).smul_const y
    refine hd.hasDerivWithinAt.congr_deriv ?_
    unfold Y
    rw [map_smul,he,smul_smul,mul_one,radius,mul_assoc]
  have hc : ContinuousOn (fun _ => B) (Icc a b) := continuousOn_const
  have ha := left_mem_Icc.mpr hab
  exact (flow_solves hc ha (Y a)).congr ha (fun _ hr => flow_eq hc ha hY hr)

theorem subtract_line [CompleteSpace E] (hX : Solves A 0 a b s x X)
    (hab : a ≤ b) (he : B y = h • y) (r₀ : ℝ) :
    Solves A (fun r => (A r-B) (radius h r₀ r • y)) a b a
      (X a - radius h r₀ a • y) (fun r => X r - radius h r₀ r • y) := by
  have hY := frozen_line hab he r₀
  refine ⟨hX.1.sub hY.1,rfl,?_⟩
  filter_upwards [hX.2.2,hY.2.2] with r hu hv hr
  refine ((hu hr).sub (hv hr)).congr_deriv ?_
  rw [Pi.zero_apply,add_zero,add_zero,map_sub,sub_apply]
  abel

theorem residual_continuous (hA : ContinuousOn A (Icc a b)) (B : E →L[ℝ] E)
    (hX : ContinuousOn X (Icc a b)) :
    ContinuousOn (fun r => (A r - B) (X r)) (Icc a b) :=
  (hA.sub continuousOn_const).clm_apply hX

end General

namespace StripProfile

variable {α ε a b p d k h r₀ η C K H t : ℝ} {φ : ℝ → ℝ}
    {M : ℕ} (w : StripProfile α ε φ) (S : Schedule a b d)

def waveSource (k h r₀ : ℝ) (g : Jet (domain ε) M) (r : ℝ) :=
  (w.jetField S M 1 r - w.graphMatrix M (k,0)) (radius h r₀ r • g)

theorem waveSource_continuous (k h r₀ : ℝ) (g : Jet (domain ε) M) :
    ContinuousOn (w.waveSource S k h r₀ g) (Icc a b) :=
  residual_continuous (w.jetField_continuousOn S M 1) (w.graphMatrix M (k,0))
    ((radius_continuous h r₀).continuousOn.smul continuousOn_const)

def WaveSlope (M : ℕ) (K H C : ℝ) : Prop :=
  ∀ u B k : ℝ, u ∈ Icc 0 K → k ∈ Icc 0 K → B ∈ Icc 0 H →
    ∀ x, ‖(w.graphMatrix M (u,B) - w.graphMatrix M (k,0)) x‖ ≤ C*(|u-k|+B)*‖x‖

theorem wave_slope (M : ℕ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ C > 0, w.WaveSlope M K H C := by
  obtain ⟨C,hC,h⟩ := w.graphMatrix_lipschitz M hK hH
  refine ⟨C,hC,?_⟩
  intro u B k hu hk hB x
  simpa only [sub_zero,abs_of_nonneg hB.1] using h u B k 0
    (by rw [abs_of_nonneg hu.1]; exact hu.2)
    (by rw [abs_of_nonneg hk.1]; exact hk.2)
    (by rw [abs_of_nonneg hB.1]; exact hB.2) (by rwa [abs_zero]) x

theorem waveSource_integral (h : w.WaveSlope M K H C) (hC : 0 ≤ C)
    (hk : k ∈ Icc 0 K) (hp : a ≤ p)
    (hw : ∀ r ∈ Icc p b, S.lam r ≤ K ∧ S.shear r ≤ H)
    (hη : 0 ≤ η) (hclose : ∀ r ∈ Icc p b, |S.lam r-k| + S.shear r ≤ η)
    {v : ℝ} (hv : 0 ≤ v) (hr : 0 < r₀) (g : Jet (domain ε) M) (ht : t ∈ Icc p b) :
    (∫ r in p..t, ‖w.waveSource S k v r₀ g r‖) ≤ C*η*‖g‖*(b-p)*radius v r₀ t := by
  have hρ := radius_pos hr v t
  have hf (r : ℝ) (hr' : r ∈ Icc p t) :
      ‖w.waveSource S k v r₀ g r‖ ≤ C*η*‖g‖*radius v r₀ t := by
    have hs := Icc_subset_Icc_right ht.2 hr'
    have ht' := Icc_subset_Icc_left hp hs
    rw [waveSource,jetField,mul_one]
    refine (h _ _ _ ⟨S.lam_nonneg _ ht',(hw _ hs).1⟩ hk
      ⟨S.shear_nonneg _ ht',(hw _ hs).2⟩ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (radius_pos hr _ _).le,mul_assoc (C*η),mul_comm ‖g‖]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hclose r hs) hC)
      (mul_le_mul_of_nonneg_right (radius_mono hv hr hr'.2) (norm_nonneg _))
      (mul_nonneg (radius_pos hr _ _).le (norm_nonneg _)) (by positivity)
  have hc := (w.waveSource_continuous S k v r₀ g).norm.mono (Icc_subset_Icc hp ht.2)
  refine (intervalIntegral.integral_mono_on ht.1 (hc.intervalIntegrable_of_Icc ht.1)
    intervalIntegrable_const hf).trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm (t-p),mul_right_comm _ (radius v r₀ t)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl)
    (by positivity)) hρ.le

end StripProfile
end GsqgSingular.Propagator
