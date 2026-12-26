/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothResolvent
public import GsqgSingular.BandSmoothConvolution
public import GsqgSingular.BandSmoothMultiplier

@[expose] public section

/-! # Two estimates for a common family of local multipliers -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace GsqgSingular.Band.Smooth
open Horizontal Horizontal.VerticalJet

variable {ε q R k r B : ℝ} {φ : ℝ → ℝ} {m : ℕ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {a : P → ℝ → ℂ}

theorem Family.jet (ha : Family K a) (hc : IsCompact K) (s : Scales q R ε) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, JetBound ε (a p) m C := by
  have he : IsCompact (domain ε) := isCompact_Icc.union isCompact_Icc
  choose D hD using fun n : ℕ => (hc.prod he).exists_bound_of_continuousOn
    (ha.vertical n).continuous.continuousOn
  refine ⟨jetSum D m,Finset.sum_nonneg fun _ _ => abs_nonneg _,fun p hp => ?_⟩
  refine jet_bound_of_derivatives s ((ha.slice p).of_le (by simp)) D ?_
  exact fun n _ z hz => hD n (p,z) ⟨hp,hz⟩

theorem jet_zero (ε : ℝ) (m : ℕ) (hB : 0 ≤ B) : JetBound ε 0 m B := by
  refine ⟨0,by simpa using hB,fun z hz => ?_⟩
  rw [jet_value _ hz,map_zero]
  rfl

theorem jet_integrable (s : Scales q R ε) (h : Bump ε φ)
    {u : ℝ → ℂ} (hu : JetBound ε u m B) : Integrable (scalarWave φ u) := by
  obtain ⟨_,_,hf⟩ := scalarWave_extension s h m
  obtain ⟨hd,hs,_⟩ := hf u B hu
  exact hd.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.union isCompact_Icc) hs)

end GsqgSingular.Band.Smooth
