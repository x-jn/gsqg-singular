/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Evaluation
public import GsqgSingular.Horizontal.Stability

@[expose] public section

/-!
# Linear Fourier multipliers between the strip spaces

Multipliers act on continuous paths before the frequency integral. The
argument works with different input and output orders and weights.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Weights
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m n : ℕ} {μ : Measure ℝ}
    {W V : Weights T}

/-- Linear action at a given frequency, with its path estimate. -/
structure Multiplier (W V : Weights T) (E : Set ℝ) [CompactSpace E] (m n : ℕ) where
  act : ℝ → C(T, Jet E m) →ₗ[ℂ] C(T, Jet E n)
  continuous : Continuous (fun z : ℝ × C(T, Jet E m) => act z.1 z.2)
  bound : ∀ k u, V.envelope k (act k u) ≤ W.envelope k u

namespace Multiplier
variable (K : Multiplier W V E m n)

theorem finite (u : W.Space μ E m) : V.Finite μ (fun k => K.act k (coeff u k)) := by
  refine ⟨K.continuous.comp_aestronglyMeasurable₂ (g := fun k v => K.act k v)
    continuous_id.aestronglyMeasurable
    (finite_coeff u).measurable, lt_of_le_of_lt ?_ (finite_coeff u).finite⟩
  exact lintegral_mono fun k => ENNReal.ofReal_le_ofReal (K.bound _ _)

theorem norm_le (u : W.Space μ E m) : ‖(K.finite u).toSpace‖ ≤ ‖u‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
  rw [norm_toSpace, ← mass_coeff]
  exact lintegral_mono fun k => ENNReal.ofReal_le_ofReal (K.bound _ _)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 500000 in
def map (μ : Measure ℝ) : W.Space μ E m →L[ℂ] V.Space μ E n :=
  LinearMap.mkContinuous
    { toFun := fun u => (K.finite u).toSpace
      map_add' := by
        intro u v
        apply eq_of_coeff_ae
        refine (coeff_toSpace _).trans (Filter.EventuallyEq.trans ?_ (coeff_add _ _).symm)
        filter_upwards [coeff_add u v, coeff_toSpace (K.finite u), coeff_toSpace (K.finite v)]
          with k h hu hv
        simp only [h, Pi.add_apply, hu, hv, map_add]
      map_smul' := by
        intro c u
        apply eq_of_coeff_ae
        refine (coeff_toSpace _).trans (Filter.EventuallyEq.trans ?_ (coeff_smul _ _).symm)
        filter_upwards [coeff_smul c u, coeff_toSpace (K.finite u)] with k h hu
        simp only [h, Pi.smul_apply, hu, map_smul, RingHom.id_apply] }
    1 (fun u => (K.norm_le u).trans_eq (one_mul _).symm)

theorem map_norm (μ : Measure ℝ) : ‖K.map μ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (K.norm_le u).trans_eq (one_mul _).symm

theorem map_coeff (u : W.Space μ E m) :
    coeff (K.map μ u) =ᵐ[μ] fun k => K.act k (coeff u k) :=
  coeff_toSpace (K.finite u)

end Multiplier

/-- Contractive inclusion when the radius and the horizontal scale
decrease and the time allowance increases. -/
def inclusion (E : Set ℝ) [CompactSpace E] (m : ℕ)
    (hω : ∀ t, V.ω t ≤ W.ω t) (hρ : ∀ t, V.ρ t ≤ W.ρ t) (hw : ∀ t, W.w t ≤ V.w t) :
    Multiplier W V E m m where
  act _ := LinearMap.id
  continuous := continuous_snd
  bound k u := by
    refine V.envelope_le _ _ (W.envelope_nonneg _ _) fun t => ?_
    refine le_trans ?_ (W.le_envelope k u t)
    exact mul_le_mul (div_le_div₀ (Real.exp_pos _).le
      (Real.exp_monotone (mul_le_mul_of_nonneg_right (hρ t) (abs_nonneg _))) (W.w_pos t) (hw t))
      (A_mono (V.ω_pos t).le (hω t) _ _) (A_nonneg (V.ω_pos t).le _ _) (W.factor_pos _ _).le

end GsqgSingular.Horizontal.Weights
