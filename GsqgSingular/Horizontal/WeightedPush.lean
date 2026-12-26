/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Path
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Pushing forward the full weighted path norm

The seminorm used to control the output depends on its frequency. First
freeze a nonnegative lower bound on the absolute output frequency and
use the resulting seminorm on just that region. Increasing rational
approximations recover the exact norm off a common null set. This keeps
the time supremum inside the frequency integral and incurs no loss in
the analytic radius or in vertical order.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace GsqgSingular.Horizontal
open VerticalJet

namespace Weights

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ} (W : Weights T)

def packCLM (q : ℝ) : C(T, Jet E m) →L[ℂ] C(T, ArraySpace E m) where
  toFun := W.pack q
  map_add' := W.pack_add q
  map_smul' := W.pack_smul q
  cont := W.pack_continuous.comp (continuous_const.prodMk continuous_id)

theorem envelope_mono {q k : ℝ} (h : |q| ≤ |k|) (u : C(T, Jet E m)) :
    W.envelope q u ≤ W.envelope k u := by
  refine W.envelope_le _ _ (W.envelope_nonneg _ _) fun t => ?_
  refine le_trans ?_ (W.le_envelope k u t)
  have hω := (W.ω_pos t).le
  have hp : P (W.ω t) q ≤ P (W.ω t) k :=
    add_le_add_right (mul_le_mul_of_nonneg_left h hω) _
  have hf : W.factor q t ≤ W.factor k t :=
    div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (W.ρ_nonneg t))) (W.w_pos t).le
  refine mul_le_mul hf ?_ (A_nonneg hω _ _) (W.factor_pos _ _).le
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (P_nonneg hω _) hp _) (norm_nonneg _)

/-- Countably many lower tests suffice for the exact frequency norm. -/
theorem envelope_of_lower_tests (k : ℝ) (u : C(T, Jet E m)) (b : ℝ≥0∞)
    (h : ∀ a d : ℕ, |(a : ℝ) / d| ≤ |k| →
      ENNReal.ofReal (W.envelope ((a : ℝ) / d) u) ≤ b) :
    ENNReal.ofReal (W.envelope k u) ≤ b := by
  have hl := (tendsto_nat_floor_mul_div_atTop (abs_nonneg k)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Continuous (fun q : ℝ => ENNReal.ofReal (W.envelope q u)) :=
    ENNReal.continuous_ofReal.comp (W.pack_continuous.comp
      (continuous_id.prodMk continuous_const)).norm
  refine (ENNReal.ofReal_le_ofReal (W.envelope_mono
    (show |k| ≤ |(|k|)| by rw [abs_abs]) u)).trans ?_
  refine le_of_tendsto ((hc.tendsto |k|).comp hl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  apply h ⌊|k| * (d : ℝ)⌋₊ d
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : 0 < (d : ℝ))]
  exact Nat.floor_le (by positivity)

end Weights

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    {S : Ω → ℝ} {B : Ω → ℝ}

/-- Scalar measure density of the pushforward of a positive majorant. -/
def density (μ : Measure Ω) (ν : Measure ℝ) (S : Ω → ℝ) (B : Ω → ℝ) : ℝ → ℝ≥0∞ :=
  ((μ.withDensity (fun z => ENNReal.ofReal (B z))).map S).rnDeriv ν

theorem setLIntegral_density [SigmaFinite μ] [SigmaFinite ν] (hS : Measurable S)
    (hac : μ.map S ≪ ν) (B : Ω → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ k in s, density μ ν S B k ∂ν) = ∫⁻ z in S ⁻¹' s, ENNReal.ofReal (B z) ∂μ := by
  have ha := ((withDensity_absolutelyContinuous μ (fun z => ENNReal.ofReal (B z))).map hS).trans hac
  rw [density, Measure.setLIntegral_rnDeriv ha, Measure.map_apply hS hs, withDensity_apply _ (hS hs)]

theorem lintegral_density [SigmaFinite μ] [SigmaFinite ν] (hS : Measurable S)
    (hac : μ.map S ≪ ν) (B : Ω → ℝ) :
    (∫⁻ k, density μ ν S B k ∂ν) = ∫⁻ z, ENNReal.ofReal (B z) ∂μ := by
  simpa only [Measure.restrict_univ, preimage_univ] using
    setLIntegral_density hS hac B MeasurableSet.univ

namespace Weights

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {W : Weights T}
    {M : Ω → C(T, Jet E m)} {G : ℝ → C(T, Jet E m)}

theorem integrable_of_envelope_le (hM : AEStronglyMeasurable M μ)
    (hB : Integrable B μ) (h : ∀ᵐ z ∂μ, W.envelope (S z) (M z) ≤ B z) :
    Integrable M μ := by
  refine (hB.const_mul W.bound).mono' hM ?_
  filter_upwards [h] with z hz
  exact (W.norm_le_envelope _ _).trans (mul_le_mul_of_nonneg_left hz W.bound_pos.le)

variable [SigmaFinite μ] [SigmaFinite ν]

private theorem push_region {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : Ω → X} {G : ℝ → X}
    (hS : Measurable S) (hac : μ.map S ≪ ν)
    (hM : Integrable M μ) (hG : Integrable G ν)
    (ht : ∀ p : Seminorm ℝ X, Continuous p → ∀ s : Set ℝ, MeasurableSet s →
      (∫ k in s, p (G k) ∂ν) ≤ ∫ z in S ⁻¹' s, p (M z) ∂μ)
    (p : Seminorm ℝ X) (hp : Continuous p) {D : Set ℝ} (hd : MeasurableSet D)
    (h : ∀ᵐ z ∂μ, S z ∈ D → p (M z) ≤ B z) :
    ∀ᵐ k ∂ν, k ∈ D → ENNReal.ofReal (p (G k)) ≤ density μ ν S B k := by
  have hi := Push.integrable_seminorm hG p hp
  have hj := Push.integrable_seminorm hM p hp
  refine (ae_restrict_iff' hd).mp ?_
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
    (hi.aemeasurable.ennreal_ofReal.restrict) ?_
  intro s hs _
  rw [Measure.restrict_restrict hs, setLIntegral_density hS hac _ (hs.inter hd)]
  have h₀ : (∫⁻ k in s ∩ D, ENNReal.ofReal (p (G k)) ∂ν) ≤
      ∫⁻ z in S ⁻¹' (s ∩ D), ENNReal.ofReal (p (M z)) ∂μ := by
    have hg₀ : 0 ≤ᵐ[ν.restrict (s ∩ D)] (fun k => p (G k)) :=
      ae_of_all _ fun _ => apply_nonneg p _
    have hm₀ : 0 ≤ᵐ[μ.restrict (S ⁻¹' (s ∩ D))] (fun z => p (M z)) :=
      ae_of_all _ fun _ => apply_nonneg p _
    rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn hg₀,
      ← ofReal_integral_eq_lintegral_ofReal hj.integrableOn hm₀]
    exact ENNReal.ofReal_le_ofReal (ht p hp _ (hs.inter hd))
  refine h₀.trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (hS (hs.inter hd))] with z hz hzd
  exact ENNReal.ofReal_le_ofReal (hz hzd.2)

/-- Passing the norm test through a complex linear map. This lemma keeps
the real restriction of scalars internal to the abstract Banach spaces. -/
private theorem push_region_linear {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Ω → X} {G : ℝ → X}
    (hS : Measurable S) (hac : μ.map S ≪ ν)
    (hM : Integrable M μ) (hG : Integrable G ν)
    (ht : ∀ p : Seminorm ℝ X, Continuous p → ∀ s : Set ℝ, MeasurableSet s →
      (∫ k in s, p (G k) ∂ν) ≤ ∫ z in S ⁻¹' s, p (M z) ∂μ)
    (L : X →L[ℂ] Y) {D : Set ℝ} (hd : MeasurableSet D)
    (h : ∀ᵐ z ∂μ, S z ∈ D → ‖L (M z)‖ ≤ B z) :
    ∀ᵐ k ∂ν, k ∈ D → ENNReal.ofReal ‖L (G k)‖ ≤ density μ ν S B k :=
  push_region hS hac hM hG ht
    ((normSeminorm ℝ Y).comp (L.restrictScalars ℝ).toLinearMap) L.continuous.norm hd h

/-- A single output obeying the setwise seminorm estimates of
`Push.push` automatically obeys the full weighted bound. -/
theorem envelope_push (hS : Measurable S) (hac : μ.map S ≪ ν)
    (hM : Integrable M μ) (hG : Integrable G ν)
    (ht : ∀ p : Seminorm ℝ C(T, Jet E m), Continuous p → ∀ s : Set ℝ, MeasurableSet s →
      (∫ k in s, p (G k) ∂ν) ≤ ∫ z in S ⁻¹' s, p (M z) ∂μ)
    (h : ∀ᵐ z ∂μ, W.envelope (S z) (M z) ≤ B z) :
    ∀ᵐ k ∂ν, ENNReal.ofReal (W.envelope k (G k)) ≤ density μ ν S B k := by
  have test (q : ℝ) : ∀ᵐ k ∂ν, |q| ≤ |k| →
      ENNReal.ofReal (W.envelope q (G k)) ≤ density μ ν S B k := by
    have hd : MeasurableSet {k : ℝ | |q| ≤ |k|} :=
      measurableSet_le measurable_const continuous_id.abs.measurable
    refine push_region_linear hS hac hM hG ht (W.packCLM q) hd ?_
    filter_upwards [h] with z hz
    exact fun hq => (W.envelope_mono hq (M z)).trans hz
  have hall := ae_all_iff.mpr fun a : ℕ => ae_all_iff.mpr fun d : ℕ => test ((a : ℝ) / d)
  filter_upwards [hall] with k hk using W.envelope_of_lower_tests k (G k) _ hk

/-- Weighted Banach-valued pushforward along an arbitrary frequency map.
The common exceptional set is independent of the time and the jet index. -/
theorem push [StandardBorelSpace Ω] [Nonempty Ω]
    (hS : Measurable S) (hac : μ.map S ≪ ν)
    (hM : AEStronglyMeasurable M μ) (hB : Integrable B μ)
    (h : ∀ᵐ z ∂μ, W.envelope (S z) (M z) ≤ B z) :
    ∃ G : ℝ → C(T, Jet E m), W.Finite ν G ∧
      (∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
        (∫ z, φ (S z) • M z ∂μ) = ∫ k, φ k • G k ∂ν) ∧
      (∀ᵐ k ∂ν, ENNReal.ofReal (W.envelope k (G k)) ≤ density μ ν S B k) ∧
      W.mass ν G ≤ ENNReal.ofReal (∫ z, B z ∂μ) := by
  have hi := integrable_of_envelope_le hM hB h
  obtain ⟨G, hG, ht, hp⟩ := Push.push hS hac hi
  have he := envelope_push hS hac hi hG hp h
  have hb : 0 ≤ᵐ[μ] B := h.mono fun z hz => (W.envelope_nonneg _ _).trans hz
  have hm : W.mass ν G ≤ ENNReal.ofReal (∫ z, B z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hB hb, ← lintegral_density hS hac]
    exact lintegral_mono_ae he
  exact ⟨G, ⟨hG.1, hm.trans_lt ENNReal.ofReal_lt_top⟩, ht, he, hm⟩

end Weights
end GsqgSingular.Horizontal
