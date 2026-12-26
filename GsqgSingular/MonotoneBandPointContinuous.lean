/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandSupport
public import GsqgSingular.MonotoneBandPoint
public import GsqgSingular.MonotoneBandGroundPoint

@[expose] public section

/-!
# Bounds on every continuous representative on the strip

The positivity of the bump in the interior suffices to extend the
bounds, including at the two endpoints where the density vanishes.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Band

variable {q R ε k B : ℝ} {φ f : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem Bump.phaseXi_bounds (h : Bump ε φ) (s : Scales q R ε)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc (density φ) q B)
    (hf : ContinuousOn f (I ε)) (he : f =ᵐ[density φ] phaseXi s h.profile (k,B)) :
    ∀ u ∈ I ε, f u ∈ Icc (scaleFloor q R * √(omegaBand q k B) * (1/8))
      (scaleCeil q R * √(omegaBand q k B) * 2) := by
  apply h.Icc_of_ae s.pos hf
  filter_upwards [he,Band.phaseXi_bounds s h.profile hk hB hc] with u hu ha
  rwa [hu]

theorem Bump.phaseEta_bounds (h : Bump ε φ) (s : Scales q R ε)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc (density φ) q B)
    (hf : ContinuousOn f (I ε)) (he : f =ᵐ[density φ] phaseEta s h.profile (k,B)) :
    ∀ u ∈ I ε, f u ∈ Icc (scaleFloor q R * (1/8) / omegaHigh q R / √(omegaBand q k B))
      (scaleCeil q R * 2 / omegaLow q R / √(omegaBand q k B)) := by
  apply h.Icc_of_ae s.pos hf
  filter_upwards [he,Band.phaseEta_bounds s h.profile hk hB hc] with u hu ha
  rwa [hu]

theorem Bump.groundVector_bounds (h : Bump ε φ) (s : Scales q R ε) {z : ℝ × ℝ}
    (hz : z ∈ rectangle q R) (hf : ContinuousOn f (I ε))
    (he : f =ᵐ[density φ] groundVector s h.profile z) :
    ∀ u ∈ I ε, f u ∈ Icc (1/2:ℝ) 2 := by
  apply h.Icc_of_ae s.pos hf
  filter_upwards [he,Band.groundVector_bounds s h.profile hz] with u hu ha
  rwa [hu]

theorem Bump.criticalVector_bounds (h : Bump ε φ) (s : Scales q R ε)
    (hB : B ∈ Icc 0 (Bstar (density φ) q)) (hf : ContinuousOn f (I ε))
    (he : f =ᵐ[density φ] criticalVector s h.profile B) :
    ∀ u ∈ I ε, f u ∈ Icc (1/2:ℝ) 2 := by
  apply h.Icc_of_ae s.pos hf
  filter_upwards [he,Band.criticalVector_bounds s h.profile hB] with u hu ha
  rwa [hu]

end GsqgSingular.Band
