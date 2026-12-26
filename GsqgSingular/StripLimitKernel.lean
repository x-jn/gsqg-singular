/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitInterpolation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# The fractional kernel of order strictly between zero and one

The order used below is 2−α. The integral is absolutely convergent for
bounded functions with a spatial Hölder exponent larger than this order.
All radii in the kernel are Euclidean on the lift.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real
namespace GsqgSingular.StripLimit.Inverse
open PV

variable {β γ A M : ℝ} {p : Field}

/-- The near and far majorants are integrated separately. -/
def envelope (β γ A M : ℝ) (z : Point) : ℝ :=
  (core 1).indicator (fun y => A * radius y ^ (-(2 + β - γ))) z +
  (exterior 1).indicator (fun y => M * radius y ^ (-1 - (1 + β))) z

theorem envelope_integrable (hb : 0 < β) (hg : β < γ) (A M : ℝ) :
    Integrable (envelope β γ A M) := by
  have hn := near_integrable (by linarith : 2 + β - γ < 2) zero_lt_one
  have hf := far_integrable (by linarith : 1 < 1 + β) zero_lt_one
  exact ((integrable_indicator_iff (core_measurable 1)).mpr (hn.const_mul A)).add
    ((integrable_indicator_iff (exterior_measurable 1)).mpr (hf.const_mul M))

theorem envelope_bound (hb : 0 < β) (hg : β < γ) (hu : γ ≤ 1) (z : Point)
    {v : ℝ} (h₁ : |v| ≤ A * radius z ^ γ) (h₂ : |v| ≤ M) :
    ‖radius z ^ (-2 - β) * v‖ ≤ envelope β γ A M z := by
  have hr := radius_nonneg z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr _), envelope]
  by_cases hz : z ∈ core 1
  · rw [indicator_of_mem hz, indicator_of_notMem (show z ∉ exterior 1 by
      rw [← compl_core]
      exact notMem_compl_iff.mpr hz), add_zero]
    refine (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hr _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add' hr (by linarith : -2 - β + γ ≠ 0),
      show -2 - β + γ = -(2 + β - γ) by ring]
  · rw [indicator_of_notMem hz, indicator_of_mem (show z ∈ exterior 1 by
      rw [← compl_core]
      exact hz), zero_add]
    exact (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hr _)).trans_eq (by
      rw [mul_comm, show -2 - β = -1 - (1 + β) by ring])

theorem phase_integrable (hb : 0 < β) (hu : β < 1) (w : Point) :
    Integrable (phaseDefect β w) := by
  have he := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr (envelope_integrable hb hu (size w) 2)
  have hm : Measurable (phaseDefect β w) :=
    (radial_measurable _).mul (measurable_const.sub
      (Real.continuous_cos.comp (pair_continuous w)).measurable)
  refine he.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  change ‖radial β z * (1 - Real.cos (pair w z))‖ ≤ envelope β 1 (size w) 2 (coord z)
  rw [radial, ← radius_coord]
  refine envelope_bound hb hu le_rfl _ ?_ ?_
  · rw [radius_coord, Real.rpow_one]
    refine le_trans ?_ (pair_bound w z)
    simpa only [Real.cos_zero, zero_sub, abs_neg] using Real.abs_cos_sub_cos_le 0 (pair w z)
  · exact (abs_sub _ _).trans ((add_le_add (le_of_eq (abs_one : |(1:ℝ)| = 1))
      (Real.abs_cos_le_one _)).trans_eq (by norm_num))

theorem normal_positive (hb : 0 < β) (hu : β < 1) : 0 < normal β := by
  refine (integral_pos_iff_support_of_nonneg (phaseDefect_nonneg _ _)
    (phase_integrable hb hu (1,0))).mpr ?_
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hcont : ContinuousAt (phaseDefect β (1,0)) (π : ℂ) :=
    (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hπ))).mul
      (continuousAt_const.sub (Real.continuous_cos.comp (pair_continuous (1,0))).continuousAt)
  have hval : 0 < phaseDefect β (1,0) (π : ℂ) := by
    simp only [phaseDefect, pair, Complex.ofReal_re, one_mul, zero_mul, add_zero,
      Real.cos_pi]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hπ) _) (by norm_num)
  apply volume.measure_pos_of_mem_nhds (x := (π : ℂ))
  exact hcont.eventually_ne hval.ne'

theorem density_measurable (β : ℝ) (hp : Continuous p) (x : Point) :
    Measurable (Terminal.density β p x) := by
  have hc : Continuous (fun z => p x - (p (x + z) + p (x - z)) / 2) :=
    continuous_const.sub (((hp.comp (continuous_const.add continuous_id)).add
      (hp.comp (continuous_const.sub continuous_id))).div_const 2)
  exact (radius_continuous.measurable.pow_const _).mul hc.measurable

theorem abs_symmetric {a b c M : ℝ} (ha : |a - b| ≤ M) (hb : |a - c| ≤ M) :
    |a - (b + c) / 2| ≤ M := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith

theorem symmetric_bound (p : Field) (x z : Point) {B : ℝ}
    (h : ∀ y, dist x y ≤ radius z → |p x - p y| ≤ B) :
    |p x - (p (x + z) + p (x - z)) / 2| ≤ B := by
  refine abs_symmetric (h _ ?_) (h _ ?_)
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact norm_le_radius _
  · rw [dist_eq_norm, sub_sub_cancel]
    exact norm_le_radius _

theorem density_bound (hb : 0 < β) (hg : β < γ) (hu : γ ≤ 1)
    (hm : ∀ x, ‖p x‖ ≤ M)
    (hh : ∀ x y, dist (p x) (p y) ≤ A * dist x y ^ γ) (x z : Point) :
    ‖Terminal.density β p x z‖ ≤ envelope β γ |A| (2 * M) z := by
  refine envelope_bound hb hg hu _ (symmetric_bound p x z ?_) (symmetric_bound p x z ?_)
  · intro y hy
    rw [← Real.dist_eq]
    exact (hh x y).trans (mul_le_mul (le_abs_self _)
      (Real.rpow_le_rpow dist_nonneg hy (hb.trans hg).le)
      (Real.rpow_nonneg dist_nonneg _) (abs_nonneg _))
  · intro y _
    rw [← Real.norm_eq_abs, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hm x) (hm y))

theorem density_integrable (hb : 0 < β) (hg : β < γ) (hu : γ ≤ 1)
    (hp : Continuous p) (hm : ∀ x, ‖p x‖ ≤ M)
    (hh : ∀ x y, dist (p x) (p y) ≤ A * dist x y ^ γ) (x : Point) :
    Integrable (Terminal.density β p x) :=
  (envelope_integrable hb hg |A| (2 * M)).mono'
    (density_measurable β hp x).aestronglyMeasurable
    (Eventually.of_forall (density_bound hb hg hu hm hh x))

theorem integral_limit {X : Type*} {L : Filter X} [L.IsCountablyGenerated] {v : X → Field}
    (hb : 0 < β) (hg : β < γ) (hu : γ ≤ 1)
    (hc : ∀ᶠ i in L, Continuous (v i)) (hm : ∀ᶠ i in L, ∀ x, ‖v i x‖ ≤ M)
    (hh : ∀ᶠ i in L, ∀ x y, dist (v i x) (v i y) ≤ A * dist x y ^ γ)
    (hlim : ∀ x, Tendsto (fun i => v i x) L (𝓝 (p x))) (x : Point) :
    Tendsto (fun i => ∫ z, Terminal.density β (v i) x z) L
      (𝓝 (∫ z, Terminal.density β p x z)) := by
  refine tendsto_integral_filter_of_dominated_convergence (envelope β γ |A| (2*M))
    (hc.mono fun _ h => (density_measurable β h x).aestronglyMeasurable) ?_
    (envelope_integrable hb hg _ _) ?_
  · exact (hm.and hh).mono fun _ h => Eventually.of_forall
      (density_bound hb hg hu h.1 h.2 x)
  · refine Eventually.of_forall fun z => ?_
    exact ((hlim x).sub (((hlim (x+z)).add (hlim (x-z))).div_const 2)).const_mul _

end GsqgSingular.StripLimit.Inverse
