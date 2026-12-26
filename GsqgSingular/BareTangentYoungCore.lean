/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialMoving
public import GsqgSingular.RecoveryEnergyScale
public import GsqgSingular.EarlyKernelLocality

@[expose] public section

/-!
# Local removal of the younger restriction at the moving scale

Only a factor 3/2 is used between the Euclidean and maximum norms.
This leaves strictly enough space for both the observation box of
radius 3D and the kernel radius d under the hypothesis 2δD < 1.
-/

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent

open Scales FrameChain MovingFrame
open PV.Convolution (action component)
open EarlyKernel (Kd Kd_agree Kd_component)
open TrialYoung (Trapped movingData translated younger)
open GlobalEnergy (jet step jet_snoc Word)

variable {α b first c C D d t B : ℝ} {W : ℕ → Schauder.Window}
    {ha : 1 < α} {hu : α < 2} {n i : ℕ} {p : Stage b}
    {z : TrialUpdate.Trials W α b first c C} {f : Field} {x : Point}

theorem radius_three_halves (x : Point) : PV.radius x ≤ 3/2 * ‖x‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  rw [PV.sqLen]
  linarith only [h₁,h₂,sq_nonneg ‖x‖]

theorem young_cell (ht : t ∈ Icc 0 (T b))
    (hR : 2*p.F.δ (w b i) t*D < 1) (hx : ‖x‖ ≤ 4*D) :
    p.F.A (w b i) t x ∈ cell := by
  let δ := p.F.δ (w b i) t
  have hδ : 0 < δ := p.F.δ_pos (w_pos b i) ht
  have hr := PV.norm_le_radius (p.F.A (w b i) t x)
  change _ ≤ PV.radius (δ • rotation (p.F.e t) x) at hr
  rw [PV.Convolution.radius_smul,abs_of_pos hδ,RecoveryEnergy.frame_radius (p.F.unit t ht)] at hr
  have hh : PV.radius x ≤ 6*D := by
    linarith only [radius_three_halves x,hx]
  have hn : ‖p.F.A (w b i) t x‖ ≤ π := by
    change 2*δ*D < 1 at hR
    linarith only [hr,mul_le_mul_of_nonneg_left hh hδ.le,hR,pi_gt_three]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le] at hn
  exact ⟨⟨hn.1.1,hn.2.1⟩,⟨hn.1.2,hn.2.2⟩⟩

theorem kd_scale (α d a : ℝ) (f : Field) (x : Point) :
    Kd α d (fun y => a * f y) x = a • Kd α d f x := by
  have h (j : Bool) : component j (Kd α d (fun y => a * f y) x) =
      a * component j (Kd α d f x) := by
    rw [Kd_component,Kd_component,action,action,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    ring
  exact Prod.ext (h false) (h true)

theorem kd_restricted (ha : 1 < α) (hu : α < 2)
    (ht : t ∈ Icc 0 (T b)) (hR : 2*p.F.δ (w b i) t*D < 1)
    (h : Trapped ha hu.le B n z p i t) (hd : 0 < d) (hdr : d ≤ D) (hx : ‖x‖ ≤ 3*D) :
    Kd α d (movingData ha hu.le B n i z p t) x =
      (p.F.δ (w b i) t)^(-α) • Kd α d (younger ha hu.le B n z (i+1) t ∘ p.F.A (w b i) t) x := by
  rw [← kd_scale]
  apply Kd_agree ha hu hd (c := 0)
  intro y hy
  have hn : ‖y‖ ≤ 4*D := by
    have hh := norm_sub_le x (x-y)
    rw [sub_sub_cancel] at hh
    linarith only [hh,hy,hdr,hx]
  exact sub_eq_zero.mpr (h.eqOn ht (young_cell ht hR hn))

theorem plane_jet_norm (hf : ContDiff ℝ ∞ f) (u : Word) (x : Point) :
    |jet 1 u f x| ≤ ‖iteratedFDeriv ℝ u.length f x‖ := by
  induction u using List.reverseRecOn generalizing f with
  | nil => simp only [jet,List.length_nil,norm_iteratedFDeriv_zero,Real.norm_eq_abs,le_refl]
  | append_singleton u j ih =>
    rw [jet_snoc, List.length_append, List.length_singleton]
    have hd := hf.fderiv_right (m := ∞) (by simp)
    have hs : ContDiff ℝ ∞ (step 1 j f) := hd.clm_apply contDiff_const
    refine (ih hs).trans ?_
    have h : ‖(1:ℝ) • GlobalEnergy.axis j‖ = 1 := by
      cases j <;> simp [GlobalEnergy.axis,Prod.norm_def]
    have hb := norm_iteratedFDeriv_clm_apply_const (n := u.length) (x := x)
      (c := (1:ℝ) • GlobalEnergy.axis j) hd.contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv,h,one_mul] at hb
    exact hb

end GsqgSingular.BareTangent
