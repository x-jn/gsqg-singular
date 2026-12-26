/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.GraphOperator
public import GsqgSingular.GraphKernelVariation
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Relative change of horizontal scale

The ratio of the two scales may vary over the entire compact time
interval. The difference maps into the original weighted space. The
small parameter is the uniform relative error of the scales.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.Horizontal.KernelData
open VerticalJet GraphKernel Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m : ℕ} {ε L η : ℝ} (D : KernelData ε m)

def scaleCost (L η : ℝ) (n : ℕ) :=
  (m+1 : ℝ) * (n+1 : ℝ)^m *
    (2 * (32*D.c*(5+L)*32^(n-1)*η) * D.Q * ∫ z, majorant D.α z ∂strip)

theorem scaleCost_nonneg (hL : 0 ≤ L) (hη : 0 ≤ η) (n : ℕ) :
    0 ≤ D.scaleCost L η n := by
  have hq := (D.weight.profile (Nat.zero_le _)).nonneg
  have hc := D.hc
  have hi : 0 ≤ ∫ z, majorant D.α z ∂strip := integral_nonneg (majorant_nonneg _)
  unfold scaleCost
  positivity

theorem result_scale (hχ : LogCutoff D.χ L) {ω ω' r : ℝ} (hω : 0 ≤ ω) (hω' : 0 ≤ ω')
    (hr : r ∈ Icc (1/2:ℝ) 2) (he : r * ω = ω') (hd : |r-1| ≤ η)
    (k : ι → ℝ) (u : ι → Jet (domain ε) m) :
    A ω (∑ i, k i) (D.result hω k u - D.result hω' k u) ≤
      D.scaleCost L η (Fintype.card ι) * ∏ i, A ω (k i) (u i) := by
  subst ω'
  have hq := (D.weight.profile (Nat.zero_le _)).nonneg
  have hc := D.hc
  have hL := hχ.nonneg
  have hi : 0 ≤ ∫ z, majorant D.α z ∂strip := integral_nonneg (majorant_nonneg _)
  have hp := Finset.prod_nonneg (s := Finset.univ) (fun i _ => A_nonneg hω (k i) (u i))
  refine ((D.tuple hω k u).scale_total hχ hr).trans ?_
  simp only [tuple, variationCost, scaleCost]
  rw [mul_assoc ((m+1 : ℝ) * _ ^ m), mul_right_comm (2 * _ * D.Q) (∏ i, A ω (k i) (u i))]
  gcongr

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
  (W V : Weights T) {U : ι → Weights T}
  {μ : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)] {ν : Measure ℝ} [SigmaFinite ν]

omit [CompactSpace T] in
theorem scale_kernel (hχ : LogCutoff D.χ L) (t : T)
    (hr : V.ω t / W.ω t ∈ Icc (1/2:ℝ) 2) (hd : |V.ω t - W.ω t| ≤ η * W.ω t)
    (k : ι → ℝ) (u : ι → C(T, Jet (domain ε) m)) :
    A (W.ω t) (∑ i, k i) (D.kernel W k u t - D.kernel V k u t) ≤
      D.scaleCost L η (Fintype.card ι) * ∏ i, A (W.ω t) (k i) (u i t) := by
  refine D.result_scale hχ (W.ω_pos t).le (V.ω_pos t).le hr
    (div_mul_cancel₀ _ (W.ω_pos t).ne') ?_ k (fun i => u i t)
  rwa [div_sub_one (W.ω_pos t).ne', abs_div, abs_of_pos (W.ω_pos t), div_le_iff₀ (W.ω_pos t)]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- Frequency pushforward of the difference itself, with no assumption
that either output was previously constructed. -/
theorem scale_operator (hχ : LogCutoff D.χ L) (hη : 0 ≤ η)
    (hr : ∀ t, V.ω t / W.ω t ∈ Icc (1/2:ℝ) 2)
    (hd : ∀ t, |V.ω t - W.ω t| ≤ η * W.ω t)
    (hac : (Measure.pi μ).map (fun k => ∑ i, k i) ≪ ν)
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t) :
    ∃ M : ContinuousMultilinearMap ℂ (fun i => (U i).Space (μ i) (domain ε) m)
        (W.Space ν (domain ε) m),
      ‖M‖ ≤ D.scaleCost L η (Fintype.card ι) ∧ ∀ u,
        Integrable (fun k => D.kernel W k (inputs u k) - D.kernel V k (inputs u k))
          (Measure.pi μ) ∧
        Tests (Measure.pi μ) (fun k => ∑ i, k i)
          (fun k => D.kernel W k (inputs u k) - D.kernel V k (inputs u k)) ν (coeff (M u)) := by
  have hc := D.scaleCost_nonneg hχ.nonneg hη (Fintype.card ι)
  refine lift_kernel hac (fun k => D.kernel W k - D.kernel V k)
    ((D.kernel_continuous W).sub (D.kernel_continuous V)) hρ hw hc ?_
  intro k u t
  refine (D.scale_kernel W V hχ t (hr t) (hd t) k u).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun i _ => A_nonneg (W.ω_pos t).le _ _)
    (fun i _ => A_mono (W.ω_pos t).le (hω t i) _ _)) hc

end GsqgSingular.Horizontal.KernelData
