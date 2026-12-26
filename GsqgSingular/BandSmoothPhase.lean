/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothBalanced

@[expose] public section

/-!
# Pointwise and smooth estimates for both normalized components

These representatives work simultaneously at every vertical order.
The theorem covers positive frequencies up to and including the
neutral frequency. Its constants are independent of the frequency,
of the shear, and of the distance from threshold.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped InnerProductSpace ContDiff
namespace GsqgSingular.Band

variable {q R ε : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem smooth_phase_pair (s : Scales q R ε) (h : Bump ε φ) :
    ∃ D : ℕ → ℝ, (∀ n, 0 < D n) ∧
    ∀ k B : ℝ, 0 < k → 0 ≤ B → k ≤ kc (density φ) q B →
      ∃ ξ η : ℝ → ℝ, (ξ =ᵐ[density φ] phaseXi s h.profile (k,B)) ∧
        (η =ᵐ[density φ] phaseEta s h.profile (k,B)) ∧
        ContDiff ℝ ∞ ξ ∧ ContDiff ℝ ∞ η ∧
        (∀ u ∈ I ε, ξ u ∈ Icc (scaleFloor q R * √(omegaBand q k B) * (1/8))
          (scaleCeil q R * √(omegaBand q k B) * 2)) ∧
        (∀ u ∈ I ε, η u ∈ Icc
          (scaleFloor q R * (1/8) / omegaHigh q R / √(omegaBand q k B))
          (scaleCeil q R * 2 / omegaLow q R / √(omegaBand q k B))) ∧
        ∀ n : ℕ, ∀ z : ℝ,
          ‖iteratedDeriv n ξ z‖ ≤ D n * √(omegaBand q k B) ∧
          ‖iteratedDeriv n η z‖ ≤ D n / √(omegaBand q k B) := by
  obtain ⟨D,hD⟩ := balanced_regular s h
  refine ⟨fun n => |D n|+1,fun _ => by positivity,?_⟩
  intro k B hk hB hc
  obtain ⟨g,hg,hd,hb⟩ := hD k B hk hB hc
  obtain ⟨hx,hy⟩ := balanced_components s h hk hB hg
  have hw := sqrt_pos.mpr (omegaBand_pos s hk hB)
  have hd₁ : ContDiff ℝ ∞ (longitudinal q k B g) :=
    contDiff_const.smul (Complex.reCLM.contDiff.comp hd)
  have hd₂ : ContDiff ℝ ∞ (transverse q k B g) :=
    contDiff_const.smul (Complex.imCLM.contDiff.comp hd)
  refine ⟨_,_,hx,hy,hd₁,hd₂,h.phaseXi_bounds s hk hB hc hd₁.continuous.continuousOn hx,
    h.phaseEta_bounds s hk hB hc hd₂.continuous.continuousOn hy,?_⟩
  intro n z
  have hle : D n ≤ |D n|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨(component_estimate Complex.reCLM (fun z => RCLike.norm_re_le_norm z)
    hd hb hw.le n z).trans (mul_le_mul_of_nonneg_right hle hw.le),?_⟩
  rw [div_eq_mul_inv]
  exact (component_estimate Complex.imCLM (fun z => RCLike.norm_im_le_norm z)
    hd hb (inv_nonneg.mpr hw.le) n z).trans
      (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hw.le))

end GsqgSingular.Band
