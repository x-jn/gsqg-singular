/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldWaveSign
public import GsqgSingular.FirstProfileBaseSign

@[expose] public section

/-!
# The plane shear agrees with the frozen coefficient

The comparison uses the same fixed bump and its actual signed
density. It identifies the coefficient without taking a formal
derivative through the singularity of the uncut convolution.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real ContDiff
namespace GsqgSingular.OldField
open GraphLevel FirstProfile

variable {α e R P δ : ℝ} {φ : ℝ → ℝ}

theorem strip_flat (h : Band.Bump e φ) (he : e ≤ 1/10) : Flat (strip φ) 0 := by
  intro y hy
  rw [sub_zero] at hy
  have hh := (norm_snd_le y).trans ((PV.norm_le_radius y).trans hy)
  rw [Real.norm_eq_abs] at hh
  exact (h.plateau he (show |y.2| ≤ 1-e by linarith)).trans
    (h.plateau he (y := 0) (by rw [abs_zero]; linarith)).symm

theorem strip_match (hP : 0 < P) (hδ : 0 < δ) (h : Band.Bump e φ) (he : e ≤ 1/10)
    (z : Point) (hz : ‖z‖ ≤ P/4) :
    flat hP δ (signedDensity φ) (δ • z) = strip φ z := by
  have hc : GraphLevel.center hP z.2 = z.2 := by
    by_contra hn
    have hh := (GraphLevel.center_gap hP hn).trans (abs_sub _ _)
    have hy := (norm_snd_le z).trans hz
    rw [Real.norm_eq_abs] at hy
    linarith only [hP,hh,hy,GraphLevel.abs_center hP z.2]
  simp only [flat,strip,Prod.smul_snd,smul_eq_mul,inv_mul_cancel_left₀ hδ.ne',hc,zero_column h he]

theorem strip_bound (hP : 0 < P) (δ : ℝ) (h : Band.Bump e φ) (he : e ≤ 1/10) (z : Point) :
    |flat hP δ (signedDensity φ) z| ≤ 1 := by
  rw [flat,zero_column h he]
  exact (strip_shear h he).bound (0,GraphLevel.center hP (δ⁻¹*z.2))

theorem shear_frozen (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) : β₀ α (strip φ) = Band.beta (Band.density φ) (α-1) := by
  have A : Admissible e (Icc (-(1:ℝ)) 0) (signedDensity φ) 0 :=
    admissible_of_bump h s.pos s.thin contDiffOn_const (by intro w _; norm_num [Pi.zero_def])
  have hg := strip_shear h s.thin
  obtain ⟨C,_,hC⟩ := central_error ha hu zero_le_one
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' := half_pos hε
  obtain ⟨N,P,δ,hP,hδ,hd,hs,_,h₁,h₂⟩ :=
    large_cell ha zero_lt_one hε' hε' C |6*Riesz.modeConstant α|
  have hp₀ : 0 < P := by linarith
  have hp₁ : 5/2 < P := by linarith
  have hh := flat_regular hp₀ hp₁ hδ hs zero_lt_one A (normalized h s.thin) (signedDensity_smooth h)
  have he := hC hP hδ hh (strip_bound hp₀ δ h s.thin) hg.toUniform (strip_flat h s.thin)
    (strip_match hp₀ hδ h s.thin)
  have hu' : |baseShear α δ (flat hp₀ δ (signedDensity φ)) - β₀ α (strip φ)| ≤ ε/2 :=
    (EarlyStretch.box_of_norm (he.trans h₁)).b
  have hcost : 2 * baseError α δ ≤ ε/2 := by
    refine le_trans ?_ h₂
    rw [baseError,show 2 * (δ^α * (Riesz.modeConstant α * 3)) = δ^α * (6*Riesz.modeConstant α)
      by ring]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hδ.le _)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hd (by linarith))
        (abs_nonneg _))
  have hw := (baseShear_error ha hu hp₀ hp₁ hδ hd hs s h A hh).trans hcost
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hu').1,(abs_le.mp hu').2,(abs_le.mp hw).1,
    (abs_le.mp hw).2]

end GsqgSingular.OldField
end
