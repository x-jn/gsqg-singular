/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Banach
public import GsqgSingular.Horizontal.AnalyticGraph

@[expose] public section

/-!
# Recovering spatial derivatives from the coefficient path

Fixing a time gives every permissible horizontal power and vertical
derivative. Fourier inversion differentiates in the scaled physical
horizontal coordinate, with the same bound as the vertical derivative.
The proof also applies when the analytic radius vanishes.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal
open VerticalJet StarProduct

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m j h : ℕ} {μ : Measure ℝ}
    {f : ℝ → C(T, Jet E m)}

theorem joint_eq {ω : ℝ} (hω : 0 ≤ ω) (h : ℕ) (ρ k : ℝ) :
    Wiener.joint h ρ ω k = ENNReal.ofReal (Real.exp (ρ * |k|) * P ω k ^ h) := by
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (P_nonneg hω _),
    P, ENNReal.ofReal_add zero_le_one (mul_nonneg hω (abs_nonneg _)), ENNReal.ofReal_one]
  rfl

/-- The vertical derivative coordinate at the given time. -/
def slice (f : ℝ → C(T, Jet E m)) (t : T) (j : ℕ) (k : ℝ) : C(E,ℂ) :=
  component E m j (f k t)

theorem synth_slice (hf : Integrable f μ) (t : T) (j : ℕ) (x : ℝ) :
    synth μ (slice f t j) x = component E m j (synth μ f x t) :=
  synth_map ((component E m j).comp (ContinuousMap.evalCLM ℂ t)) hf x

namespace Weights

variable {W : Weights T}

/-- The analytic graph norm of the jth derivative at horizontal order h
is paid for by the total-order path norm. -/
theorem Finite.slice_graph (hf : W.Finite μ f) (t : T) (hj : j+h ≤ m) :
    AnalyticGraph.IsGraph μ h (W.ρ t) (W.ω t) (slice f t j) ∧
      AnalyticGraph.mass μ h (W.ρ t) (W.ω t) (slice f t j) ≤
        ENNReal.ofReal (W.w t) * W.mass μ f := by
  have hb : AnalyticGraph.mass μ h (W.ρ t) (W.ω t) (slice f t j) ≤
      ENNReal.ofReal (W.w t) * W.mass μ f := by
    rw [AnalyticGraph.mass, mass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun k => ?_
    rw [joint_eq (W.ω_pos t).le, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (W.w_pos t).le]
    apply ENNReal.ofReal_le_ofReal
    have he := W.le_envelope k (f k) t
    rw [factor, div_mul_eq_mul_div, div_le_iff₀ (W.w_pos t), mul_comm _ (W.w t)] at he
    refine le_trans ?_ he
    rw [mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (component_le_A (W.ω_pos t).le k (f k t) hj)
      (Real.exp_pos _).le
  exact ⟨⟨((component E m j).comp (ContinuousMap.evalCLM ℂ t)).continuous.comp_aestronglyMeasurable
    hf.measurable, hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.finite)⟩, hb⟩

theorem Finite.synth_le (hf : W.Finite μ f) (t : T) (x : ℝ) :
    ‖synth μ f x t‖ ≤ W.w t * (W.mass μ f).toReal := by
  have he (k : ℝ) : ‖f k t‖ ≤ W.w t * W.envelope k (f k) := by
    have hs := W.le_envelope k (f k) t
    rw [factor, div_mul_eq_mul_div, div_le_iff₀ (W.w_pos t), mul_comm _ (W.w t)] at hs
    exact (norm_le_A (W.ω_pos t).le k (f k t)).trans
      ((le_mul_of_one_le_left (A_nonneg (W.ω_pos t).le _ _)
        (Real.one_le_exp (mul_nonneg (W.ρ_nonneg _) (abs_nonneg _)))).trans hs)
  have hi := Push.integrable_phase (S := fun k => k) hf.integrable measurable_id x
  rw [synth, ContinuousMap.integral_apply hi, hf.mass_eq, ENNReal.toReal_ofReal
    (integral_nonneg fun k => W.envelope_nonneg k (f k)), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.envelope.const_mul _) (ae_of_all _ fun k => ?_)
  change ‖Complex.exp (↑(k*x)*Complex.I) • f k t‖ ≤ _
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact he k

theorem Finite.value_le (hf : W.Finite μ f) (t : T) (x y : ℝ) (j : ℕ) :
    ‖value j (synth μ f x t) y‖ ≤ W.w t * (W.mass μ f).toReal :=
  (Horizontal.value_le _ _ _).trans ((norm_component_le _ _ _ _).trans (hf.synth_le t x))

/-- Uniform bound on a derivative taken before evaluation in y. -/
theorem Finite.slice_deriv (hf : W.Finite μ f) (t : T) (hj : j+1 ≤ m) (x r : ℝ) :
    HasDerivAt (fun s => component E m j (synth μ f (x + W.ω t*s) t))
      (synth μ (AnalyticGraph.dX (W.ω t) (slice f t j)) (x + W.ω t*r)) r ∧
    ‖synth μ (AnalyticGraph.dX (W.ω t) (slice f t j)) (x + W.ω t*r)‖ ≤
      W.w t * (W.mass μ f).toReal := by
  obtain ⟨hg,hb⟩ := hf.slice_graph t hj
  obtain ⟨hd,hdb⟩ := hg.dx (W.ω_pos t).le
  refine ⟨?_, (hd.synth_bound (W.ρ_nonneg t) _).trans ?_⟩
  · simp_rw [← synth_slice hf.integrable t j]
    exact hg.synth_deriv (W.ρ_nonneg t) (W.ω_pos t).le x r
  · have he := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.finite).ne
      (hdb.trans hb)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (W.w_pos t).le] at he
    exact he

end Weights
end GsqgSingular.Horizontal
