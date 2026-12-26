/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothContinuity

@[expose] public section

/-!
# Jointly continuous vertical derivatives of the normalized pair

The parameters are the positive frequency and nonnegative shear.
The parameter set includes the neutral threshold. Continuity on
the product with the compact vertical strip also gives continuity
of each derivative in the uniform topology.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.Band

variable {ε q R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem smooth_phase_continuous (s : Scales q R ε) (h : Bump ε φ) :
    ∃ ξ η : activeBand (density φ) q → ℝ → ℝ,
      (∀ u, (ξ u =ᵐ[density φ] phaseXi s h.profile u) ∧
        (η u =ᵐ[density φ] phaseEta s h.profile u) ∧
        ContDiff ℝ ∞ (ξ u) ∧ ContDiff ℝ ∞ (η u)) ∧
      ∀ n : ℕ,
        Continuous (fun w : activeBand (density φ) q × I ε =>
          iteratedDeriv n (ξ w.1) w.2) ∧
        Continuous (fun w : activeBand (density φ) q × I ε =>
          iteratedDeriv n (η w.1) w.2) := by
  let A := activeBand (density φ) q
  obtain ⟨D,_,hd⟩ := smooth_phase_pair s h
  choose ξ η hξ hη hξ' hη' _ _ hb using fun u : A =>
    hd u.val.1 u.val.2 u.property.1 u.property.2.1 u.property.2.2
  let w := fun u : A => √(omegaBand q u.val.1 u.val.2)
  have hw : Continuous w := by unfold w omegaBand; fun_prop
  have h₀ (u : A) : w u ≠ 0 :=
    (sqrt_pos.mpr (omegaBand_pos s u.property.1 u.property.2.1)).ne'
  have hc₁ : Continuous (fun u : A => phaseXi s h.profile u) :=
    continuousOn_iff_continuous_domRestrict.mp
      (fun u hu => (phaseXi_analyticOn s h.profile u hu).continuousWithinAt)
  have hc₂ : Continuous (fun u : A => phaseEta s h.profile u) :=
    continuousOn_iff_continuous_domRestrict.mp
      (fun u hu => (phaseEta_analyticOn s h.profile u hu).continuousWithinAt)
  refine ⟨ξ,η,fun u => ⟨hξ u,hη u,hξ' u,hη' u⟩,fun n => ⟨?_,?_⟩⟩
  · exact Smooth.derivatives_joint h s.pos hc₁ hξ hξ' (fun i u => D i * w u)
      (fun _ => continuous_const.mul hw) (fun i u z => (hb u i z).1) n
  exact Smooth.derivatives_joint h s.pos hc₂ hη hη' (fun i u => D i / w u)
    (fun _ => continuous_const.div hw h₀) (fun i u z => (hb u i z).2) n

end GsqgSingular.Band
