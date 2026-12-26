/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothPointwise

@[expose] public section

/-!
# Uniform boundedness of the graph integral on a fixed jet space

The argument includes horizontal frequency zero and negative
frequencies. Every graph row is absolutely integrable, even away
from the two closed intervals. The bound on the output is on the
intervals themselves.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace GsqgSingular.Band
open Smooth Horizontal.VerticalJet

variable {ε q R k : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {m : ℕ}

theorem potential_derivatives (s : Scales q R ε) (k : ℝ) (hd : ContDiff ℝ m f)
    (hs : Function.support f ⊆ domain ε) :
    ContDiff ℝ m (potential q k f) ∧
    ∀ n ≤ m, iteratedDeriv n (potential q k f) = potential q k (iteratedDeriv n f) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hi := block_local s.exponent k
  have hc : IsCompact (domain ε) := isCompact_Icc.union isCompact_Icc
  have hh := HasCompactSupport.of_support_subset_isCompact hc hs
  refine ⟨hh.contDiff_convolution_left L hd hi,?_⟩
  intro n hn
  induction n with
  | zero => rw [iteratedDeriv_zero,iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih (Nat.le_of_succ_le hn),iteratedDeriv_succ]
    have hc' := HasCompactSupport.of_support_subset_isCompact hc
      (compact_derivative_support hc.isClosed hs n)
    have hd' := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp
      (hd.of_le (Nat.cast_le.mpr hn))).2
    exact funext fun t => (hc'.hasDerivAt_convolution_left L hd' hi t).deriv

theorem graph_jet_uniform (s : Scales q R ε) (h : Bump ε φ) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : ℝ) (f : ℝ → ℂ) (M : ℝ), JetBound ε f m M →
      (∀ z : ℝ, Integrable (graphRow q k f z) (both (density φ))) ∧
      let g := fun z => ∫ u, graphRow q k f z u ∂both (density φ)
      ContDiff ℝ m g ∧ JetBound ε g m (D*M) := by
  obtain ⟨B,hB,hb⟩ := scalarWave_extension s h m
  have hc : IsCompact (domain ε) := isCompact_Icc.union isCompact_Icc
  have hI : 0 ≤ ∫ z, cutoff q z := integral_nonneg (cutoff_nonneg s.exponent)
  refine ⟨1+(m+1:ℝ)*B*(∫ z, cutoff q z),by positivity,?_⟩
  intro k f M hf
  have hM := hf.nonneg
  obtain ⟨hd,hs,hb'⟩ := hb f M hf
  obtain ⟨h₁,h₂⟩ := potential_derivatives s k hd hs
  have hr : ContinuousOn f (domain ε) := by
    obtain ⟨v,_,he⟩ := hf
    have hv : ContinuousOn (Horizontal.value 0 v) (domain ε) := continuousOn_rep _ _
    exact hv.congr he.symm
  have he : (fun z => ∫ u, graphRow q k f z u ∂both (density φ)) =
      potential q k (scalarWave φ f) := by
    funext z
    rw [h.graph_integral s.thin]
    exact integral_congr_ae (Eventually.of_forall (h.row_identity s.thin q k f z))
  refine ⟨(graph_row_continuous s h hr k).1,?_⟩
  rw [he]
  refine ⟨h₁,(jet_bound_of_derivatives s h₁ (fun _ => B*M*(∫ z, cutoff q z))
    (fun n hn z hz => ?_)).weaken ?_⟩
  · rw [h₂ n hn]
    exact potential_bound s k (compact_derivative_support hc.isClosed hs n) (hb' n hn) hz
  rw [jetSum_const (by positivity)]
  linarith only [hM]

end GsqgSingular.Band
