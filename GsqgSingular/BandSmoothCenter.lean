/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmooth

@[expose] public section

/-!
# Uniform sign of the potential on the central plateau

The imaginary part cancels after reflection. The real part keeps
its sign on the whole positive strip. All constants are independent
of the distance from the critical frequency.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ComplexConjugate
namespace GsqgSingular.Band
open Horizontal.VerticalJet

variable {ε q R k μ c v : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}

theorem positive_G (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hv : 0 < v) :
    0 < G q k v := by
  rw [G_integral hq k hv]
  have hp (u : ℝ) (hu : 0 < u) : 0 < heat q v u * damp k u :=
    mul_pos (heat_pos hu) (damp_pos k u)
  refine mul_pos (pref_pos hq) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hp u hu).le)
    (G_density_integrable hq k hv),
    inter_eq_right.mpr (show Ioi (0:ℝ) ⊆ Function.support (fun u => heat q v u * damp k u)
      from fun u hu => (hp u hu).ne'),Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem center_kernel (s : Scales q R ε) (hk : 0 ≤ k) (hR : k ≤ R)
    {z : ℝ} (hz : z ∈ I ε) : G q k z ∈ Icc (G q R 2) (base q (3/4)) := by
  obtain ⟨h₁,h₂⟩ := s.point hz
  have hp : 0 < z := by linarith
  refine ⟨(G_anti s.exponent R hp (by linarith : z ≤ 2)).trans ?_,
    (G_le_base s.exponent k hp).trans (base_anti s.exponent (by norm_num) h₁)⟩
  rw [G,G,ite_eq_right hp.ne',ite_eq_right hp.ne']
  exact sub_le_sub_left (L_mono s.exponent hk hR z) _

def centerMass (φ : ℝ → ℝ) (q k : ℝ) (f : ℝ → ℂ) :=
  2 * ∫ z, G q k z * (f z).re ∂density φ

theorem SmoothWave.center (hw : SmoothWave ε φ q k μ f) (s : Scales q R ε) (h : Bump ε φ)
    (hk : 0 < k) (hR : k ≤ R) (hc : 0 < c) (hf : ∀ z ∈ I ε, c ≤ (f z).re) :
    potential q k (scalarWave φ f) 0 = (centerMass φ q k f : ℂ) ∧
      centerMass φ q k f ∈ Icc (2 * (G q R 2 * c)) (2 * base q (3/4)) := by
  have hp := h.probability
  let ν := density φ
  let F := fun z => (G q k z:ℂ) * f z
  have hs := h.profile.strip
  have h₀ := positive_G s.exponent R (by norm_num : (0:ℝ) < 2)
  have hi : Integrable F ν := by
    have hg := G_measurable s.exponent k
    have hm : Measurable F :=
      (Complex.continuous_ofReal.measurable.comp hg).mul hw.smooth.continuous.measurable
    refine Integrable.of_bound hm.aestronglyMeasurable (base q (3/4)) ?_
    filter_upwards [hs] with z hz
    obtain ⟨hl,hu⟩ := center_kernel s hk.le hR hz
    rw [show F z = (G q k z:ℂ)*f z from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (h₀.le.trans hl)]
    exact (mul_le_of_le_one_right (h₀.le.trans hl) (hw.upper z (Or.inr hz))).trans hu
  have ha : graphRow q k f 0 =ᵐ[ν] F := by
    filter_upwards [hs] with z hz
    have hz' : 0 < z := by linarith [(s.point hz).1]
    simp [graphRow,F,abs_of_pos hz',Real.sign_of_pos hz']
  have hb : (fun z => graphRow q k f 0 (-z)) =ᵐ[ν] fun z => conj (F z) := by
    filter_upwards [hs] with z hz
    have hz' : 0 < z := by linarith [(s.point hz).1]
    simp [graphRow,F,abs_of_pos hz',Real.sign_neg,Real.sign_of_pos hz',
      hw.symmetry z (Or.inr hz)]
  have hr : Integrable (fun z => G q k z * (f z).re) ν := by
    simpa [F] using hi.re
  constructor
  · have h₁ := hi.congr ha.symm
    have h₂ : Integrable (fun z => graphRow q k f 0 (-z)) ν :=
      (memLp_one_iff_integrable.mp (memLp_one_iff_integrable.mpr hi).star).congr hb.symm
    have h₃ : Integrable (graphRow q k f 0) (ν.map (MeasurableEquiv.neg ℝ)) :=
      (integrable_map_equiv _ _).mpr h₂
    rw [← h.graph_potential s.thin q hk,both,integral_add_measure h₁ h₃,integral_map_equiv]
    change (∫ z, graphRow q k f 0 z ∂ν) + (∫ z, graphRow q k f 0 (-z) ∂ν) =
      (centerMass φ q k f:ℂ)
    rw [← integral_add h₁ h₂,centerMass,← integral_const_mul,← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ha,hb] with z h₁' h₂'
    rw [h₁',h₂']
    apply Complex.ext <;> simp [F]
    ring
  have hle : ∀ᵐ z ∂ν, G q k z * (f z).re ∈ Icc (G q R 2*c) (base q (3/4)) := by
    filter_upwards [hs] with z hz
    obtain ⟨hl,hu⟩ := center_kernel s hk.le hR hz
    exact ⟨mul_le_mul hl (hf z hz) hc.le (h₀.le.trans hl),
      (mul_le_of_le_one_right (h₀.le.trans hl)
        ((Complex.re_le_norm _).trans (hw.upper z (Or.inr hz)))).trans hu⟩
  have h₁ := integral_mono_ae (integrable_const _) hr (hle.mono fun _ hz => hz.1)
  have h₂ := integral_mono_ae hr (integrable_const _) (hle.mono fun _ hz => hz.2)
  rw [integral_const,probReal_univ,one_smul] at h₁ h₂
  exact ⟨mul_le_mul_of_nonneg_left h₁ zero_le_two,mul_le_mul_of_nonneg_left h₂ zero_le_two⟩

theorem smooth_center_wave [IsProbabilityMeasure (density φ)] (s : Scales q R ε) (h : Bump ε φ) :
    ∃ c > 0, ∃ C : ℕ → ℝ, ∀ k μ : ℝ, 3/4 * kc (density φ) q 0 ≤ k → 0 < μ →
      tauSq (density φ) q k 0 = μ^2 →
      ∃ f, SmoothWave ε φ q k μ f ∧ (∀ z ∈ I ε, c ≤ (f z).re) ∧
        (∀ m, JetBound ε f m (C m)) ∧
        potential q k (scalarWave φ f) 0 = (centerMass φ q k f:ℂ) ∧
        centerMass φ q k f ∈ Icc (2 * (G q R 2 * c)) (2 * base q (3/4)) := by
  obtain ⟨c,hc,C,hC⟩ := smooth_high_wave s h
  refine ⟨c,hc,C,?_⟩
  intro k μ hk hμ ht
  obtain ⟨f,hw,hf,hj⟩ := hC k μ hk hμ ht
  have hk₀ : 0 < k := lt_of_lt_of_le
    (mul_pos (by norm_num) (kc_pos s h.profile le_rfl (Bstar_pos s h.profile))) hk
  obtain ⟨u,v,hu,hm⟩ := (tauSq_mode_iff s h.profile hk₀ le_rfl hμ).mp ht
  have hb := mode_in_band s h.profile hk₀ le_rfl hμ hu hm
  exact ⟨f,hw,hf,hj,hw.center s h hk₀ (hb.trans (kc_lt s h.profile le_rfl)).le hc hf⟩

end GsqgSingular.Band
