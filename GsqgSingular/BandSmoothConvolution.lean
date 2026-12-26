/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothExtension
public import GsqgSingular.BandSmoothShear
public import GsqgSingular.BandSmoothFamily

@[expose] public section

/-!
# The regular part of the forced equation

The potential of the scalar extension admits all vertical derivatives
already present in the input. Its uniform estimate uses the local
mass of the unmodulated kernel. It covers nonzero frequencies of
arbitrary size.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace GsqgSingular.Band.Smooth
open Horizontal Horizontal.VerticalJet

variable {ε q R k M : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {m : ℕ}

def cutoff (q : ℝ) : ℝ → ℝ := (Icc (-4:ℝ) 4).indicator fun y => base q |y|

theorem cutoff_nonneg (hq : q ∈ Ioo (0:ℝ) 1) (y : ℝ) : 0 ≤ cutoff q y :=
  indicator_nonneg (fun z _ => base_nonneg hq (abs_nonneg z)) _

theorem potential_bound (s : Scales q R ε) (k : ℝ)
    (hs : Function.support f ⊆ domain ε) (hb : ∀ z, ‖f z‖ ≤ M) {z : ℝ} (hz : z ∈ domain ε) :
    ‖potential q k f z‖ ≤ M * ∫ y, cutoff q y := by
  have hi : Integrable (cutoff q) :=
    ((base_local s.exponent).integrableOn_isCompact isCompact_Icc).integrable_indicator
      measurableSet_Icc
  have hM := (norm_nonneg _).trans (hb 0)
  refine le_trans (norm_integral_le_of_norm_le ((hi.comp_sub_left z).const_mul M)
    (Eventually.of_forall fun y => ?_)) ?_
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Riesz.block_nonneg s.exponent _ _)]
    by_cases hy : f y = 0
    · rw [hy,norm_zero,zero_mul]
      exact mul_nonneg hM (cutoff_nonneg s.exponent _)
    have hw : |z-y| ≤ 4 := (abs_sub _ _).trans (by
      linarith [s.domain_abs hz,s.domain_abs (hs hy)])
    rw [cutoff,Set.indicator_of_mem (abs_le.mp hw)]
    apply mul_le_mul (hb _) _ (Riesz.block_nonneg s.exponent k _) hM
    rcases (abs_nonneg (z-y)).eq_or_lt with h|h
    · simp [Riesz.block,G,base,← h]
    exact G_le_base s.exponent _ h
  rw [integral_const_mul,integral_sub_left_eq_self]

theorem potential_smooth (s : Scales q R ε) (hk : 0 < k) (hd : ContDiff ℝ m f)
    (hs : Function.support f ⊆ domain ε) :
    ContDiff ℝ m (potential q k f) ∧
    ∀ n ≤ m, iteratedDeriv n (potential q k f) = potential q k (iteratedDeriv n f) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  let K := fun z => (Riesz.block q k z:ℂ)
  have hi : LocallyIntegrable K := (Riesz.block_integrable s.exponent hk.ne').ofReal.locallyIntegrable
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

theorem jetSum_const {A : ℝ} (ha : 0 ≤ A) (m : ℕ) :
    jetSum (fun _ => A) m = (m+1:ℝ)*A := by
  simp [jetSum,abs_of_nonneg ha]

theorem potential_jet (s : Scales q R ε) (h : Bump ε φ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k > 0, ∀ (f : ℝ → ℂ) (M : ℝ), JetBound ε f m M →
      JetBound ε (potential q k (scalarWave φ f)) m (C*M) := by
  obtain ⟨B,hB,hb⟩ := scalarWave_extension s h m
  have hc : IsCompact (domain ε) := isCompact_Icc.union isCompact_Icc
  have hI : 0 ≤ ∫ z, cutoff q z := integral_nonneg (cutoff_nonneg s.exponent)
  refine ⟨(m+1:ℝ) * B * (∫ z, cutoff q z),by positivity,?_⟩
  intro k hk f M hf
  have hM := hf.nonneg
  obtain ⟨hd,hs,hb'⟩ := hb f M hf
  obtain ⟨h₁,h₂⟩ := potential_smooth s hk hd hs
  have hp := jet_bound_of_derivatives s h₁ (fun _ => B*M*(∫ z, cutoff q z))
    (fun n hn z hz => by
      rw [h₂ n hn]
      exact potential_bound s k (compact_derivative_support hc.isClosed hs n) (hb' n hn) hz)
  refine hp.weaken ?_
  rw [jetSum_const (by positivity)]
  exact le_of_eq (by ring)

end GsqgSingular.Band.Smooth
