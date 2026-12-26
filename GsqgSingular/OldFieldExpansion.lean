/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldFrequency
public import GsqgSingular.OldFlowCoefficients

@[expose] public section

/-!
# Matrix expansion at a point moving through many wavelengths

The factor in the lower left entry is the exact center coefficient.
Only its variation with the vertical position loses a power of the
vertical distance. The phase uses the current frequency.
-/

noncomputable section
open scoped ContDiff
namespace GsqgSingular.OldField
open MovingFrame Stretch

variable {α A B C K N r μ κ δ σ β E : ℝ} {J T : Mat} {f g : Field} {x : Point}

theorem normalize {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v u : V}
    (hμ : 0 < μ) (h : ‖v - μ • u‖ ≤ μ*E) : ‖μ⁻¹ • v - u‖ ≤ E := by
  rw [show μ⁻¹ • v - u = μ⁻¹ • (v-μ • u) by rw [smul_sub,inv_smul_smul₀ hμ.ne'],
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hμ)]
  exact (inv_mul_le_iff₀ hμ).mpr h

theorem leading_shear (h : Shear A f) (ha : 1 < α) (hc : Control α C)
    (hJ : ‖J - μ • fderiv ℝ (safe α f) x‖ ≤ E) :
    ∃ β : ℝ, |β| ≤ |μ| * (C*A) ∧ ‖J - EarlyStretch.base β‖ ≤ E := by
  let b := (entries (fderiv ℝ (safe α f) x)).b
  refine ⟨μ*b,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.slope ha hc x).1 (abs_nonneg _)
  have hb : μ • EarlyStretch.base b = EarlyStretch.base (μ*b) := by
    apply ContinuousLinearMap.ext
    intro v
    ext <;> simp only [mat_smul_apply,EarlyStretch.base_apply,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> ring
  rw [← hb]
  rwa [h.jacobian ha x] at hJ

/-- The velocity estimate used for the drift in the moving frame. -/
theorem leading_drift {v : Point} (hf : Shear A f) (hg : Uniform B g)
    (ha : 1 < α) (hc : Control α C)
    (hv : ‖v - (safe α f x + r • safe α g x)‖ ≤ E) :
    ‖v - (shearField α f x.2,0)‖ ≤ E + |r| * (C*B) := by
  rw [← hf.form ha x]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hv ?_)
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hc.value hg x) (abs_nonneg _)

private theorem lower_error {c b w s : ℝ} (hs : |s| ≤ 1)
    (he : |c - r*w| ≤ E) (hw : |w - b*s| ≤ C) (hb : |b-β| ≤ N) :
    |c - β*r*s| ≤ E + |r| * (C+N) := by
  have h : |b*s-β*s| ≤ N := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans hb
  rw [show c - β*r*s = (c-r*w) + r*((w-b*s)+(b*s-β*s)) by ring]
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hw h)) (abs_nonneg _)

theorem matrix_errors (hf : Shear A f) (hg : Harmonic B κ g)
    (ha : 1 < α) (hc : Control α C)
    (hJ : ‖J - (fderiv ℝ (safe α f) x + r • fderiv ℝ (safe α g) x)‖ ≤ E)
    (hβ : |β₁ α g - β| ≤ N) :
    let H := E + |r| * (C*B)
    |(entries J).a| ≤ H ∧ |(entries J).d| ≤ H ∧
      |(entries J).b - β₀ α f| ≤ H + C*A*|x.2| ∧
      |(entries J).c - β*r*Real.cos (κ*x.1)| ≤ E + |r| * (C*B*|x.2| + N) := by
  intro H
  have hh : ‖J - fderiv ℝ (safe α f) x‖ ≤ H := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hJ ?_)
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hc.gradient hg.toUniform x) (abs_nonneg _)
  have hlow := (EarlyStretch.box_of_norm hJ).c
  rw [hf.jacobian ha x] at hh hlow
  obtain ⟨h₁,h₂,_,h₄⟩ := EarlyStretch.box_of_norm hh
  simp only [entries,mat_sub_apply,mat_add_apply,
    mat_smul_apply,EarlyStretch.base_apply,Prod.fst_sub,Prod.snd_sub,Prod.snd_add,
    Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,sub_zero,zero_add] at h₁ h₂ h₄ hlow
  refine ⟨h₁,h₄,?_,lower_error (Real.abs_cos_le_one _) hlow (hg.channel ha hc x) hβ⟩
  rw [show (entries J).b - β₀ α f =
    ((entries J).b - (entries (fderiv ℝ (safe α f) x)).b) +
    ((entries (fderiv ℝ (safe α f) x)).b - β₀ α f) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₂ (hf.slope ha hc x).2)

set_option maxHeartbeats 500000 in
theorem expansion (hf : Shear A f) (hg : Harmonic B κ g)
    (ha : 1 < α) (hc : Control α C) (hr : 0 ≤ r) (hr' : r ≤ δ)
    (hd : δ ≤ 1) (hs : σ^4 ≤ δ) (hy : |x.2| ≤ δ)
    (hN : 0 ≤ N) (hβ : |β₁ α g - β| ≤ N*δ)
    (hJ : ‖J - (fderiv ℝ (safe α f) x + r • fderiv ℝ (safe α g) x)‖ ≤ N*(δ*r+σ^4))
    (hK : 2*N + C*(A+B) ≤ K) :
    OldFlow.Expansion (entries J) K (β₀ α f) β 1 r δ σ (Real.cos (κ*x.1)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := matrix_errors hf hg ha hc hJ hβ
  rw [abs_of_nonneg hr] at h₁ h₂ h₃ h₄
  have hC := hc.pos
  have hA := hf.nonneg
  have hB := hg.nonneg
  have hδ := hr.trans hr'
  have hr₁ := hr'.trans hd
  have hs₀ : 0 ≤ σ^4 := by positivity
  have hp := mul_le_of_le_one_left hr hd
  have hq := mul_le_of_le_one_right hδ hr₁
  have hdiag : N*(δ*r+σ^4) + r*(C*B) ≤ K*(r+σ^4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hp hN,show 0 ≤ N*(r+σ^4) by positivity,
      show 0 ≤ C*A*(r+σ^4) by positivity,show 0 ≤ C*B*σ^4 by positivity]
  constructor
  · rw [one_mul]
    exact h₁.trans hdiag
  · rw [one_mul]
    exact h₂.trans hdiag
  · rw [one_mul,one_mul]
    refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hK hδ))
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hq hs) hN,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ C*A by positivity),
      mul_le_mul_of_nonneg_left hr' (show 0 ≤ C*B by positivity)]
  · rw [one_mul,one_mul]
    refine h₄.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hK (by positivity)))
    linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ r*(C*B) by positivity),
      show 0 ≤ N*σ^4 by positivity,show 0 ≤ C*A*(δ*r+σ^4) by positivity,
      show 0 ≤ C*B*σ^4 by positivity]

end GsqgSingular.OldField
end
