/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentNorm
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Integrating frozen tests

Directional bounds only involve fixed vectors at the target point.
Global smoothness and majorants independent of the evaluation point
justify differentiation. The quantitative estimates then use local
tests, without integrating any varying seminorm.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace GsqgSingular.BareTangent

section General

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Field}

/-- All hypotheses on the majorants refer to ordinary operator norms.
Their size is immaterial in the subsequent frozen-direction estimate. -/
theorem integrate_jets
    (hf : ∀ y, ContDiff ℝ ∞ (F y))
    (hmeas : ∀ x k, AEStronglyMeasurable (fun y => iteratedFDeriv ℝ k (F y) x) μ)
    (hbound : ∀ k, ∃ B : Ω → ℝ, Integrable B μ ∧
      ∀ᵐ y ∂μ, ∀ x, ‖iteratedFDeriv ℝ k (F y) x‖ ≤ B y) :
    ContDiff ℝ ∞ (fun x => ∫ y, F y x ∂μ) ∧
    ∀ k x, Integrable (fun y => iteratedFDeriv ℝ k (F y) x) μ ∧
      ∀ v : Fin k → Point, iteratedFDeriv ℝ k (fun t => ∫ y, F y t ∂μ) x v =
        ∫ y, iteratedFDeriv ℝ k (F y) x v ∂μ := by
  choose B hi hb using hbound
  have ht : HasFTaylorSeriesUpTo ∞ (fun x => ∫ y, F y x ∂μ)
      (fun x i => ∫ y, iteratedFDeriv ℝ i (F y) x ∂μ) := by
    apply hasFTaylorSeriesUpToOn_univ_iff.mp
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μ) (bound := B)
      (F := fun x y => F y x) (p := fun x y => ftaylorSeries ℝ (F y) x)
      isOpen_univ (fun x _ k _ => hmeas x k) ?_ (fun k _ => hi k) ?_
    · filter_upwards [ae_all_iff.mpr hb] with y hy x _ k _
      exact hy k x
    · exact Eventually.of_forall (fun y => hasFTaylorSeriesUpToOn_univ_iff.mpr
        (hf y).ftaylorSeries)
  refine ⟨ht.contDiff, ?_⟩
  intro k x
  have hint : Integrable (fun y => iteratedFDeriv ℝ k (F y) x) μ :=
    (hi k).mono' (hmeas x k) ((hb k).mono (fun y hy => hy x))
  refine ⟨hint, fun v => ?_⟩
  rw [← ht.eq_iteratedFDeriv (m := k) (by simp) x, ContinuousMultilinearMap.integral_apply hint]

theorem integrate_bound {S : Set Point} {V : Point → Set Point} {A : ℝ} {m : ℕ}
    (hf : ∀ y, ContDiff ℝ ∞ (F y))
    (hmeas : ∀ x k, AEStronglyMeasurable (fun y => iteratedFDeriv ℝ k (F y) x) μ)
    (hbound : ∀ k, ∃ B : Ω → ℝ, Integrable B μ ∧
      ∀ᵐ y ∂μ, ∀ x, ‖iteratedFDeriv ℝ k (F y) x‖ ≤ B y)
    {M : Ω → ℝ} (hM : Integrable M μ) (hF : ∀ᵐ y ∂μ, Bound S V A m (F y) (M y)) :
    Bound S V A m (fun x => ∫ y, F y x ∂μ) (∫ y, M y ∂μ) := by
  intro k hk z hz v hv
  rw [((integrate_jets hf hmeas hbound).2 k z).2, ← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hM.mul_const _) ?_
  filter_upwards [hF] with y hy
  rw [Real.norm_eq_abs]
  exact hy _ hk _ hz _ hv

end General

def convolution (K f : Field) : Field := fun z => ∫ y : Point, K y * f (z-y)

variable {K f : Field}

theorem weighted_translate (hf : ContDiff ℝ ∞ f) (K : Field) (y : Point) :
    ContDiff ℝ ∞ (fun x => K y * f (x-y)) :=
  contDiff_const.mul (hf.comp (contDiff_id.sub contDiff_const))

theorem jet_translate (hf : ContDiff ℝ ∞ f) (K : Field) (k : ℕ) (x y : Point) :
    iteratedFDeriv ℝ k (fun z => K y * f (z-y)) x =
      K y • iteratedFDeriv ℝ k f (x-y) := by
  have h : ContDiff ℝ ∞ (fun z => f (z-y)) := hf.comp (contDiff_id.sub contDiff_const)
  rw [← iteratedFDeriv_comp_sub, ← iteratedFDeriv_const_smul_apply
    (a := K y) ((h.of_le (by simp)).contDiffAt)]
  rfl

theorem convolution_jets (hK : Integrable K) (hf : SmoothPeriodic f) :
    SmoothPeriodic (convolution K f) ∧
    ∀ k x, ∀ v : Fin k → Point, iteratedFDeriv ℝ k (convolution K f) x v =
      ∫ y : Point, K y * iteratedFDeriv ℝ k f (x-y) v := by
  let F := fun y x : Point => K y * f (x-y)
  have hmeas (x : Point) (k : ℕ) :
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ k (F y) x) volume := by
    have hc : Continuous (fun y => iteratedFDeriv ℝ k f (x-y)) :=
      (hf.1.continuous_iteratedFDeriv (by simp)).comp (continuous_const.sub continuous_id)
    simp only [F, jet_translate hf.1]
    exact hK.aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hbound (k : ℕ) : ∃ B : Point → ℝ, Integrable B ∧
      ∀ᵐ y, ∀ x, ‖iteratedFDeriv ℝ k (F y) x‖ ≤ B y := by
    obtain ⟨M,_,hb⟩ := uniform_jet hf k
    refine ⟨_, hK.norm.mul_const M, Eventually.of_forall fun y x => ?_⟩
    unfold F
    rw [jet_translate hf.1, norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hint := integrate_jets (F := F) (weighted_translate hf.1 K) hmeas hbound
  refine ⟨⟨hint.1, ?_⟩, ?_⟩
  · intro x q
    unfold convolution
    exact integral_congr_ae (Eventually.of_forall (fun y => by
      dsimp only
      rw [show x + lattice q - y = (x-y) + lattice q by abel, hf.2]))
  intro k x v
  refine ((hint.2 k x).2 v).trans ?_
  exact integral_congr_ae (Eventually.of_forall (fun y => by
    dsimp only
    rw [show F y = fun z => K y * f (z-y) from rfl, jet_translate hf.1,
      smul_apply, smul_eq_mul]))

end GsqgSingular.BareTangent
