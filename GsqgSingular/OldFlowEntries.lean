/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowOrigin
public import GsqgSingular.OldFlowPropagation
public import GsqgSingular.EarlyStretch

@[expose] public section

/-!
# Inserting the actual derivatives of the velocity in the two comparisons

Only differentiability at the point in the plateau is used for the
chain rule. The two extra terms in the second column are kept explicit.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame Stretch
set_option maxRecDepth 4096

variable {T r w K t β β₁ ξ f ε B E : ℝ} {M : ℝ → Mat} {P : Mat}
  {U : Velocity} {s ν : ℝ → ℝ} {x : Point} (F : Frame T M)

def rotated (r : ℝ) (P : Mat) : Mat := EarlyStretch.rotated (P-M r) (F.e r)

theorem residual_derivative (hw : 0 < w) (hr : r ∈ Icc 0 T)
    (hd : DifferentiableAt ℝ (U r) x) :
    fderiv ℝ (F.residual w U r) (F.B w r x) = rotated F r (fderiv ℝ (U r) x) := by
  let z := F.B w r x
  have hd' : DifferentiableAt ℝ (U r) (F.A w r z) := by
    rw [show F.A w r z = x from F.A_B hw hr _]
    exact hd
  have h := (F.B w r).hasFDerivAt.comp z
    ((hd'.hasFDerivAt.sub (M r).hasFDerivAt).comp z (F.A w r).hasFDerivAt)
  change fderiv ℝ ((F.B w r) ∘ ((U r - ⇑(M r)) ∘ F.A w r)) z = _
  rw [h.fderiv,show F.A w r z = x from F.A_B hw hr _]
  apply ContinuousLinearMap.ext
  intro y
  change F.B w r ((fderiv ℝ (U r) x-M r) (F.A w r y)) = _
  rw [Frame.A,Frame.O,mat_smul,map_smul,map_smul,Frame.B,mat_smul,
    smul_inv_smul₀ (F.δ_pos hw hr).ne']
  rfl

theorem rotated_entries (hr : r ∈ Icc 0 T) (P : Mat) :
    (localEntry F r P).a = (entries (rotated F r P)).a ∧
    (localEntry F r P).b = MovingFrame.shear (M r) (F.e r) + (entries (rotated F r P)).b ∧
    (localEntry F r P).c = (entries (rotated F r P)).c ∧
    (localEntry F r P).d = -2*chi (M r) (F.e r) + (entries (rotated F r P)).d := by
  simp only [localEntry,entries,matrix_action F hr,Prod.fst_add,Prod.snd_add,
    mul_zero,mul_one,zero_add,rotated,EarlyStretch.rotated,ContinuousLinearMap.comp_apply,
    and_self]

theorem shear_of_rotated (hr : r ∈ Icc 0 T)
    (h : ‖rotated F r P - EarlyStretch.base β‖ ≤ ε)
    (hb : |MovingFrame.shear (M r) (F.e r)| + |β| + ε ≤ B) (he : 2*ε ≤ E) :
    Shear (localEntry F r P) (chi (M r) (F.e r)) B E := by
  obtain ⟨ha,hb',hc,hd⟩ := rotated_entries F hr P
  have h₀ := (norm_nonneg _).trans h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := EarlyStretch.box_of_norm h
  simp only [entries,mat_sub,EarlyStretch.base_apply,Prod.fst_sub,Prod.snd_sub,
    mul_one,mul_zero,sub_zero] at h₁ h₂ h₃ h₄
  constructor
  · rw [ha]
    exact h₁.trans (by linarith only [he,h₀])
  · rw [hb']
    refine (abs_add_le _ _).trans ?_
    have hh : |(entries (rotated F r P)).b-β| ≤ ε := h₂
    linarith only [hb,hh,abs_sub_abs_le_abs_sub (entries (rotated F r P)).b β]
  · rw [hc,hd,show -2*chi (M r) (F.e r)+(entries (rotated F r P)).d +
        2*chi (M r) (F.e r) = (entries (rotated F r P)).d by ring]
    exact (add_le_add h₃ h₄).trans (by linarith only [he])

theorem shear_of_residual (hw : 0 < w) (hr : r ∈ Icc 0 T)
    (hd : DifferentiableAt ℝ (U r) x)
    (h : ‖fderiv ℝ (F.residual w U r) (F.B w r x) - EarlyStretch.base β‖ ≤ ε)
    (hb : |MovingFrame.shear (M r) (F.e r)| + |β| + ε ≤ B) (he : 2*ε ≤ E) :
    Shear (localEntry F r (fderiv ℝ (U r) x)) (chi (M r) (F.e r)) B E := by
  rw [residual_derivative F hw hr hd] at h
  exact shear_of_rotated F hr h hb he

theorem Expansion.rescale {A : Mat} {n z δ σ : ℝ} (hn : 0 < n)
    (h : Expansion (entries (n⁻¹ • A)) K β β₁ 1 z δ σ ξ) :
    Expansion (entries A) K β β₁ n z δ σ ξ := by
  have h₁ (x e C : ℝ) (he : |n⁻¹*x-e| ≤ C) : |x-n*e| ≤ n*C := by
    rw [show x-n*e = n*(n⁻¹*x-e) by rw [mul_sub,mul_inv_cancel_left₀ hn.ne'],abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left he hn.le
  have h₂ (x C : ℝ) (he : |n⁻¹*x| ≤ C) : |x| ≤ n*C := by
    simpa only [mul_zero,sub_zero] using h₁ x 0 C (by rwa [sub_zero])
  obtain ⟨ha,hd,hb,hc⟩ := h
  simp only [entries,mat_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,one_mul] at ha hd hb hc
  exact ⟨h₂ _ _ ha,h₂ _ _ hd,h₁ _ _ _ hb,h₁ _ _ _ hc⟩

theorem wave_of_rotated (hr : r ∈ Icc 0 T) (hn : 0 < ν r)
    (hχ : 2*|chi (M r) (F.e r)| ≤ ν r * (K/2*(wave t f (s r) + (t^100)^4)))
    (hb : |MovingFrame.shear (M r) (F.e r)| ≤ ν r * (K/2*t^30))
    (h : Expansion (entries ((ν r)⁻¹ • rotated F r P)) (K/2) β β₁ 1
      (wave t f (s r)) (t^30) (t^100) ξ) :
    WaveEntry F r t f K β β₁ ξ s ν P := by
  obtain ⟨ha,hb',hc,hd⟩ := rotated_entries F hr P
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.rescale hn
  constructor
  · rw [ha]
    linarith only [h₁,abs_nonneg (entries (rotated F r P)).a]
  · rw [hd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h₂,hχ]
  · rw [hb',add_sub_assoc]
    refine (abs_add_le _ _).trans ?_
    linarith only [h₃,hb]
  · rw [hc]
    linarith only [h₄,abs_nonneg ((entries (rotated F r P)).c-ν r*(β₁*wave t f (s r)*ξ))]

theorem wave_of_residual (hw : 0 < w) (hr : r ∈ Icc 0 T) (hn : 0 < ν r)
    (hd : DifferentiableAt ℝ (U r) x)
    (hχ : 2*|chi (M r) (F.e r)| ≤ ν r * (K/2*(wave t f (s r) + (t^100)^4)))
    (hb : |MovingFrame.shear (M r) (F.e r)| ≤ ν r * (K/2*t^30))
    (h : Expansion (entries ((ν r)⁻¹ • fderiv ℝ (F.residual w U r) (F.B w r x)))
      (K/2) β β₁ 1 (wave t f (s r)) (t^30) (t^100) ξ) :
    WaveEntry F r t f K β β₁ ξ s ν (fderiv ℝ (U r) x) := by
  rw [residual_derivative F hw hr hd] at h
  exact wave_of_rotated F hr hn hχ hb h

end GsqgSingular.OldFlow
end
