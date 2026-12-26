/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothGainLocal

@[expose] public section

/-!
# Arbitrary bounded families of vertical multipliers

No smooth dependence on a parameter is needed. A single function on the
two closed intervals is represented at each order by a bounded jet.
Flatness of the strip density supplies a smooth, compactly supported
extension of the product, even when the multiplier itself is only
specified on those intervals.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff FourierTransform
namespace GsqgSingular.Band
open Horizontal.VerticalJet

def UniformJets (ε : ℝ) (A : ℕ → ℝ) (a : ℝ → ℂ) : Prop :=
  ∀ j : ℕ, JetBound ε a j (A j)

namespace Smooth
variable {ε q R r : ℝ} {φ : ℝ → ℝ} {A : ℕ → ℝ} {a : ℝ → ℂ}

theorem scalar_data (s : Scales q R ε) (h : Bump ε φ) (A : ℕ → ℝ) :
    ∃ D : ℕ → ℝ, ∀ a, UniformJets ε A a →
      ContDiff ℝ ∞ (scalarWave φ a) ∧
      Function.support (scalarWave φ a) ⊆ domain ε ∧
      ∀ n z, ‖iteratedDeriv n (scalarWave φ a) z‖ ≤ D n := by
  choose B _ hb using scalarWave_extension s h
  refine ⟨fun n => B n * A n,fun a ha => ⟨?_,(hb 0 a _ (ha 0)).2.1,?_⟩⟩
  · exact contDiff_infty.mpr fun n => (hb n a _ (ha n)).1
  exact fun n z => (hb n a _ (ha n)).2.2 n le_rfl z

theorem scalar_masses (s : Scales q R ε) (h : Bump ε φ) (A : ℕ → ℝ) :
    ∃ D : ℕ → ℝ, ∀ a, UniformJets ε A a →
      ContDiff ℝ ∞ (scalarWave φ a) ∧ HasCompactSupport (scalarWave φ a) ∧
      ∀ n, (∫ z, ‖iteratedDeriv n (scalarWave φ a) z‖) ≤ D n := by
  obtain ⟨D,hd⟩ := scalar_data s h A
  have hc : IsCompact (domain ε) := isCompact_Icc.union isCompact_Icc
  let g := fun n => (domain ε).indicator (fun _ : ℝ => D n)
  refine ⟨fun n => ∫ z, g n z,fun a ha => ?_⟩
  obtain ⟨hd',hs,hb⟩ := hd a ha
  have hc' := HasCompactSupport.of_support_subset_isCompact hc hs
  refine ⟨hd',hc',fun n => ?_⟩
  have hi : Integrable (g n) :=
    (integrableOn_const hc.measure_lt_top.ne).integrable_indicator hc.measurableSet
  refine integral_mono (smooth_iterated_integrable hd' hc' n).norm hi ?_
  intro z
  by_cases hz : z ∈ domain ε
  · rw [show g n z = D n from indicator_of_mem hz _]
    exact hb n z
  have h₀ : iteratedDeriv n (scalarWave φ a) z = 0 := by
    by_contra hh
    exact hz (compact_derivative_support hc.isClosed hs n hh)
  simp [g,hz,h₀]

theorem scalar_decays (s : Scales q R ε) (h : Bump ε φ) (A : ℕ → ℝ) (r : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a, UniformJets ε A a → Decays (scalarWave φ a) r D := by
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨B,hB⟩ := scalar_masses s h A
  let C := B 0 + ((2*π)^n)⁻¹ * B n
  refine ⟨2^n * |C|,by positivity,fun a ha => ⟨by positivity,fun x => ?_⟩⟩
  obtain ⟨hd,hc,hb⟩ := hB a ha
  have hi := smooth_iterated_integrable hd hc
  have h₁ := Real.one_add_pow_mul_norm_fourier_le (n := n) (hd.of_le (by simp))
    (fun i _ => hi i) x
  have h₂ : (∫ z, ‖scalarWave φ a z‖) ≤ B 0 := by simpa only [iteratedDeriv_zero] using hb 0
  have h₃ : (1+|x|^n) * ‖𝓕 (scalarWave φ a) x‖ ≤ |C| :=
    h₁.trans ((add_le_add h₂ (mul_le_mul_of_nonneg_left (hb n) (by positivity))).trans
      (le_abs_self C))
  refine (mul_le_mul_of_nonneg_right ((W_mono hn.le x).trans (W_nat_le n x))
    (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

theorem bounded_moment_gain (s : Scales q R ε) (h : Bump ε φ) (A : ℕ → ℝ) (r : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a, UniformJets ε A a → ∀ k ≥ 0,
      ∀ (f : ℝ → ℂ) (C : ℝ), Moment f r C →
      Moment (fun z => scalarWave φ a z * potential q k f z) (r+(1-q)) (D*C) := by
  obtain ⟨B,hB⟩ := scalar_data s h A
  obtain ⟨M,_,hm⟩ := scalar_decays s h A (|r+(1-q)|+2)
  obtain ⟨N,hN,hn⟩ := scalar_decays s h A (0+(1-q)+2)
  have hl := loss_nonneg q
  refine ⟨max (N*loss q) (M*tailMass*symbolCost q r),
    (mul_nonneg hN hl).trans (le_max_left _ _),?_⟩
  intro a ha k hk f C hf
  obtain ⟨hs,hc,hb⟩ := hB a ha
  have hc' := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.union isCompact_Icc) hc
  have him : Integrable (scalarWave φ a) := hs.continuous.integrable_of_hasCompactSupport hc'
  have hi (k : ℝ) (hk : 0 < k) :
      Integrable (fun z => scalarWave φ a z * potential q k f z) := by
    refine (potential_integrable s.exponent hk hf.integrable).1.bdd_mul
      hs.continuous.aestronglyMeasurable (c := B 0) (Eventually.of_forall fun z => ?_)
    simpa only [iteratedDeriv_zero] using hb 0 z
  obtain ⟨hf',hb'⟩ := hf.product_integral s.exponent hk hs hc' (hm a ha) hi
  refine ⟨localized_integrable s.exponent hf.integrable him hi hk,
    ⟨mul_nonneg ((mul_nonneg hN hl).trans (le_max_left _ _)) hf.nonneg,?_⟩,hf',
    hb'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hf.nonneg)⟩
  intro ξ
  refine localized_transfer s.exponent hf.integrable him hi _ ξ ?_ hk
  intro k hk
  have hg := gain s.exponent hk le_rfl hf.integrable hf.zero hs hc' (hn a ha)
  rw [mul_right_comm N C] at hg
  exact (hg.weaken (by linarith [s.exponent.2])
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.nonneg)).bound ξ

end Smooth
end GsqgSingular.Band
