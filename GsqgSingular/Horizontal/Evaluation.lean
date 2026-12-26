/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Synthesis
public import GsqgSingular.Horizontal.Stability

@[expose] public section

/-!
# Evaluation and synthesis as bounded linear maps

The coefficients live in a quotient space. Their chosen representatives
are strongly measurable and preserve addition and scalar multiplication
almost everywhere. Synthesis removes these exceptional sets and gives
a bounded linear map with values in the full vertical jet space.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace GsqgSingular.Horizontal
open VerticalJet StarProduct

section Algebra

variable {μ : Measure ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f g : ℝ → X}

theorem synth_congr (he : f =ᵐ[μ] g) (x : ℝ) : synth μ f x = synth μ g x :=
  integral_congr_ae (he.mono fun k hk => congrArg (Complex.exp (↑(k*x) * Complex.I) • ·) hk)

theorem synth_add (hf : Integrable f μ) (hg : Integrable g μ) (x : ℝ) :
    synth μ (f+g) x = synth μ f x + synth μ g x := by
  simp only [synth, Pi.add_apply, smul_add]
  exact integral_add (Push.integrable_phase (S := fun k => k) hf measurable_id x)
    (Push.integrable_phase (S := fun k => k) hg measurable_id x)

theorem synth_smul (c : ℂ) (f : ℝ → X) (x : ℝ) :
    synth μ (c • f) x = c • synth μ f x := by
  simp only [synth, Pi.smul_apply]
  simp_rw [smul_comm _ c]
  exact integral_smul c _

end Algebra

namespace Weights

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {μ : Measure ℝ} {W : Weights T}

def atTime (u : W.Space μ E m) (t : T) (k : ℝ) := coeff u k t

theorem atTime_strong (u : W.Space μ E m) (t : T) :
    StronglyMeasurable (atTime u t) :=
  (ContinuousMap.evalCLM ℂ t).continuous.comp_stronglyMeasurable
    (W.decode_continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u.val))

theorem atTime_le (u : W.Space μ E m) (t : T) (k : ℝ) :
    A (W.ω t) k (atTime u t k) ≤ W.w t * W.envelope k (coeff u k) := by
  have he := W.le_envelope k (coeff u k) t
  rw [factor, div_mul_eq_mul_div, div_le_iff₀ (W.w_pos t), mul_comm _ (W.w t)] at he
  exact (le_mul_of_one_le_left (A_nonneg (W.ω_pos t).le _ _)
    (Real.one_le_exp (mul_nonneg (W.ρ_nonneg _) (abs_nonneg _)))).trans he

private theorem pair_measurable {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    (P : ℝ → X → ℝ) (hp : Continuous (Function.uncurry P)) (hf : StronglyMeasurable f) :
    AEStronglyMeasurable (fun k => P k (f k)) μ :=
  hp.comp_aestronglyMeasurable₂ continuous_id.aestronglyMeasurable hf.aestronglyMeasurable

theorem atTime_integrable (u : W.Space μ E m) (t : T) :
    Integrable (fun k => A (W.ω t) k (atTime u t k)) μ := by
  refine ((finite_coeff u).envelope.const_mul (W.w t)).mono' ?_ ?_
  · have hc : Continuous (fun z : ℝ × Jet E m => A (W.ω t) z.1 z.2) := by
      unfold A P
      exact continuous_finsetSum _ fun i _ => ((continuous_const.add
        (continuous_const.mul continuous_fst.abs)).pow _).mul
          (((coord E m i).continuous.comp continuous_snd).norm)
    exact pair_measurable (A (W.ω t)) hc (atTime_strong u t)
  · exact ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (A_nonneg (W.ω_pos t).le _ _)]
      exact atTime_le u t k

theorem atTime_mass (u : W.Space μ E m) (t : T) :
    (∫ k, A (W.ω t) k (atTime u t k) ∂μ) ≤ W.w t * ‖u‖ := by
  have he := (finite_coeff u).mass_eq
  have hn : 0 ≤ ∫ k, W.envelope k (coeff u k) ∂μ :=
    integral_nonneg fun _ => W.envelope_nonneg _ _
  rw [mass_coeff, ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) hn] at he
  rw [he, ← integral_const_mul]
  exact integral_mono (atTime_integrable u t)
    ((finite_coeff u).envelope.const_mul _) (atTime_le u t)

theorem synth_atTime (u : W.Space μ E m) (t : T) (x : ℝ) :
    synth μ (atTime u t) x = synth μ (coeff u) x t :=
  synth_map (ContinuousMap.evalCLM ℂ t) (finite_coeff u).integrable x

theorem synth_norm (u : W.Space μ E m) (t : T) (x : ℝ) :
    ‖synth μ (coeff u) x t‖ ≤ W.w t * ‖u‖ := by
  have h := (finite_coeff u).synth_le t x
  rwa [mass_coeff, ENNReal.toReal_ofReal (norm_nonneg _)] at h

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
/-- Evaluation is linear on equivalence classes. -/
def synthCLM (W : Weights T) (μ : Measure ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ)
    (t : T) (x : ℝ) : W.Space μ E m →L[ℂ] Jet E m :=
  LinearMap.mkContinuous
    { toFun := fun u => synth μ (coeff u) x t
      map_add' := by
        intro u v
        rw [synth_congr (coeff_add u v), synth_add (finite_coeff u).integrable
          (finite_coeff v).integrable, add_apply]
      map_smul' := by
        intro c u
        rw [synth_congr (coeff_smul c u), synth_smul, smul_apply,
          RingHom.id_apply] }
    (W.w t) (fun u => synth_norm u t x)

end Weights
end GsqgSingular.Horizontal
