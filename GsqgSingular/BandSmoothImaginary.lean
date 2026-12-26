/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothBalanced
public import GsqgSingular.BandSmoothCenter

@[expose] public section

/-!
# The vanishing imaginary component of the high mode

Dividing the imaginary component by the growth parameter is harmless
in every finite vertical jet norm on this branch. The argument uses
the balanced real pair and the lower bound for the phase scale.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet

variable {ε q R k μ t : ℝ} {φ : ℝ → ℝ} {f g : ℝ → ℂ}

def imaginary (f : ℝ → ℂ) (z : ℝ) : ℂ := ((f z).im:ℂ)

theorem imaginary_jet (s : Scales q R ε) (hd : ContDiff ℝ ∞ g) {D : ℕ → ℝ}
    (hb : ∀ n : ℕ, ∀ z, ‖iteratedDeriv n g z‖ ≤ D n) (m : ℕ) :
    JetBound ε (imaginary g) m (jetSum D m) := by
  let L := Complex.ofRealCLM.comp Complex.imCLM
  change JetBound ε (L ∘ g) m _
  refine jet_bound_of_derivatives s ((L.contDiff.comp hd).of_le (by simp)) _ ?_
  intro n _ z _
  rw [component_iterated L hd]
  change ‖((iteratedDeriv n g z).im:ℂ)‖ ≤ D n
  rw [Complex.norm_real]
  exact (RCLike.norm_im_le_norm (iteratedDeriv n g z)).trans (hb n z)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def highOmegaFloor (ν : Measure ℝ) [IsProbabilityMeasure ν] (q : ℝ) :=
  omegaBand q (3/4 * kc ν q 0) 0

theorem highOmegaFloor_pos (s : Scales q R ε) (p : Profile ε ν) : 0 < highOmegaFloor ν q :=
  omegaBand_pos s (mul_pos (by norm_num) (kc_pos s p le_rfl (Bstar_pos s p))) le_rfl

theorem phase_denominator (s : Scales q R ε) (p : Profile ε ν)
    (hk : 3/4 * kc ν q 0 ≤ k) (hc : k ≤ kc ν q 0) :
    scaleFloor q R * highOmegaFloor ν q ≤ √(omegaBand q k 0) * phaseScale s p (k,0) := by
  have ha := mul_pos (by norm_num : 0 < (3:ℝ)/4) (kc_pos s p le_rfl (Bstar_pos s p))
  have hw := omegaBand_pos s (ha.trans_le hk) le_rfl
  have hb : highOmegaFloor ν q ≤ omegaBand q k 0 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (min_le_min (pow_le_pow_left₀ ha.le hk 2) le_rfl) (d_pos s.exponent).le)
  have hs := (phaseScale_bounds s p (ha.trans_le hk) le_rfl hc).1
  refine (mul_le_mul_of_nonneg_left hb (scaleFloor_pos s).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sqrt_nonneg _))
  rw [mul_left_comm,← sq,sq_sqrt hw.le]

variable [IsProbabilityMeasure (density φ)] {x y : Space (density φ)}

theorem SmoothWave.scale_le (hw : SmoothWave ε φ q k μ f)
    (s : Scales q R ε) (h : Bump ε φ)
    (hk : 0 < k) (hc : k ≤ kc (density φ) q 0) (hμ : 0 < μ)
    (hx : ⟪e (density φ),x⟫_ℝ = 1) (hm : Mode (density φ) q k 0 μ x y)
    (ht : 0 < t) (he : f =ᵐ[both (density φ)] t • parity x y) : t ≤ 8 := by
  have h₁ := (hm.level s h.profile hμ hx).even_bounds s h.profile hk
    (hc.trans (kc_lt s h.profile le_rfl).le)
    (shear_active s h.profile hk le_rfl hc)
  obtain ⟨z,hz,he',hz'⟩ :=
    (h.profile.strip.and ((ae_add_measure_iff.mp he).1.and h₁)).exists
  have h₂ := (Complex.re_le_norm _).trans (hw.upper z (Or.inr hz))
  rw [he',Pi.smul_apply,parity_pos _ _ (by linarith [(s.point hz).1])] at h₂
  simp [Complex.real_smul] at h₂
  linarith [mul_le_mul_of_nonneg_left hz'.1 ht.le]

theorem imaginary_relation (s : Scales q R ε) (h : Bump ε φ)
    (hk : 0 < k) (hc : k ≤ kc (density φ) q 0) (hμ : 0 < μ)
    (hx : ⟪e (density φ),x⟫_ℝ = 1) (hm : Mode (density φ) q k 0 μ x y)
    (hw : SmoothWave ε φ q k μ f) (he : f =ᵐ[both (density φ)] t • parity x y)
    (hg : g =ᵐ[both (density φ)] balanced s h.profile k 0) (hd : Continuous g) :
    EqOn (imaginary f) (fun z => (((μ*t)/(√(omegaBand q k 0) *
      phaseScale s h.profile (k,0)):ℝ):ℂ) * imaginary g z) (domain ε) := by
  let u := √(omegaBand q k 0)
  let v := phaseScale s h.profile (k,0)
  have hu : 0 < u := sqrt_pos.mpr (omegaBand_pos s hk le_rfl)
  have hv : 0 < v := phaseScale_pos s h.profile (z := (k,0)) ⟨hk,le_rfl,hc⟩
  have hy := ((hm.level s h.profile hμ hx).pair_unique s h.profile hk le_rfl
    (levelVector_spec s h.profile (z := (k,0)) ⟨hk,le_rfl,hc⟩)).2.2
  have h₁ : phaseEta s h.profile (k,0) = v • (μ⁻¹ • y) := by rw [phaseEta,hy]
  have h₂ := (balanced_components s h hk le_rfl hg).2
  rw [h₁] at h₂
  let b := μ*t/(u*v)
  have hf : Continuous f := hw.smooth.continuous
  have hh : ∀ z ∈ I ε, (f z).im = b*(g z).im := by
    refine h.eqOn_of_ae s.pos (f := fun z => (f z).im)
      (g := fun z => b * (g z).im) (by fun_prop) (by fun_prop) ?_
    filter_upwards [h.profile.strip,(ae_add_measure_iff.mp he).1,h₂,
      Lp.coeFn_smul v (μ⁻¹ • y),Lp.coeFn_smul μ⁻¹ y] with z hz he' hy' hv' hu'
    change u⁻¹ * (g z).im = (v • (μ⁻¹ • y) : Space (density φ)) z at hy'
    rw [hv',Pi.smul_apply,hu',Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hy'
    rw [he',Pi.smul_apply,parity_pos _ _ (by linarith [(s.point hz).1])]
    simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,Complex.I_re,Complex.I_im,Complex.add_im,zero_mul,mul_zero,
      one_mul,zero_add,add_zero]
    dsimp only [b]
    have hh := congrArg (fun c => u*c) hy'
    rw [mul_inv_cancel_left₀ hu.ne'] at hh
    rw [hh]
    field_simp
  have hg' := h.symmetry_of_parity s.pos hd hg
  intro z hz
  suffices (f z).im = b*(g z).im by
    change ((f z).im:ℂ) = (b:ℂ) * ((g z).im:ℂ)
    rw [this,Complex.ofReal_mul]
  rcases hz with hz|hz
  · have hz' : -z ∈ I ε := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    have h₃ := hh _ hz'
    rw [hw.symmetry z (Or.inl hz),hg' z (Or.inl hz)] at h₃
    simpa using h₃
  exact hh _ hz

end GsqgSingular.Band
