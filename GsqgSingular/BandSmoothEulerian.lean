/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothPointwise
public import GsqgSingular.BandScalarTime

@[expose] public section

/-!
# A smooth scalar eigenfunction on the entire vertical line

Multiplying a continuous displacement by the signed density gives
the exact Eulerian eigenvalue equation at every point, including the
complement of the strip. For a smooth displacement the resulting
scalar evolution is jointly smooth and solves the frozen equation
at every time and vertical coordinate.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace GsqgSingular.Band
open Horizontal.VerticalJet

variable {ε q R k B a : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {ν : Measure ℝ}

theorem shearRow_domain [IsProbabilityMeasure ν] (s : Scales q R ε)
    (p : Profile ε ν) {t : ℝ} (ht : t ∈ domain ε) :
    Integrable (shearRow q t) (both ν) ∧ (∫ z, shearRow q t z ∂both ν) = U ν q t := by
  rcases ht with ht | ht
  · have hu : -t ∈ I ε := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    obtain ⟨hi,he⟩ := shearRow_positive s p hu
    have hs : shearRow q t ∘ MeasurableEquiv.neg ℝ = fun z => -shearRow q (-t) z := by
      funext z
      change shearRow q t (-z) = _
      rw [shearRow,shearRow,show t - -z = -(-t-z) by ring,abs_neg,Real.sign_neg,mul_neg]
    constructor
    · rw [← both_reflect ν,integrable_map_equiv,hs]
      exact hi.neg
    rw [← both_reflect ν,integral_map_equiv]
    change (∫ z, (shearRow q t ∘ MeasurableEquiv.neg ℝ) z ∂both ν) = U ν q t
    rw [hs,integral_neg,he,U_odd,neg_neg]
  exact shearRow_positive s p ht

theorem Bump.deriv_outside (h : Bump ε φ) {z : ℝ} (hz : z ∉ domain ε) :
    deriv (b φ) z = 0 := by
  have h₁ : φ z = 0 := by
    by_contra hn
    exact hz (Or.inr (h.support hn))
  have h₂ : φ (-z) = 0 := by
    by_contra hn
    exact hz (Or.inl ⟨by linarith [(h.support hn).2],by linarith [(h.support hn).1]⟩)
  rw [(h.b_deriv z).deriv,h₁,h₂,sub_self]

theorem GraphMode.scalar_pointwise (hm : GraphMode (density φ) q k B a f)
    (s : Scales q R ε) (h : Bump ε φ) (hf : ContinuousOn f (domain ε)) (z : ℝ) :
    Integrable (scalarRow q k (b φ) (scalarWave φ f) z) ∧
      scalarAction q k B (b φ) (scalarWave φ f) z = ((k*a:ℝ):ℂ) * scalarWave φ f z := by
  have hp := h.probability
  by_cases hz : z ∈ domain ε
  · obtain ⟨hg,he⟩ := hm.pointwise s h hf z hz
    obtain ⟨hi,hu⟩ := shearRow_domain s h.profile hz
    obtain ⟨hr,ha⟩ := h.scalarAction_eq s.thin B hg hi hu
    refine ⟨hr,?_⟩
    rw [ha,he]
    simp only [scalarWave,Complex.real_smul]
    ring
  have hd := h.deriv_outside hz
  have hz' : scalarWave φ f z = 0 := by simp [scalarWave,hd]
  have hr : scalarRow q k (b φ) (scalarWave φ f) z = 0 := by
    funext w
    simp [scalarRow,hd,hz']
  simp [scalarAction,hr,hz']

theorem Bump.scalarWave_smooth (h : Bump ε φ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scalarWave φ f) ∧ HasCompactSupport (scalarWave φ f) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.b_smooth).2.neg.smul hf,?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (domain ε) from isCompact_Icc.union isCompact_Icc) ?_
  intro z hz
  by_contra hn
  exact hz (by simp [scalarWave,h.deriv_outside hn])

theorem GraphMode.classical (hm : GraphMode (density φ) q k B a f)
    (s : Scales q R ε) (h : Bump ε φ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (scalarFlow k a (scalarWave φ f))) ∧
      ∀ t z : ℝ, Integrable (scalarRow q k (b φ) (scalarFlow k a (scalarWave φ f) t) z) ∧
        HasDerivAt (fun r => scalarFlow k a (scalarWave φ f) r z)
          (scalarAction q k B (b φ) (scalarFlow k a (scalarWave φ f) t) z) t := by
  have hg := (h.scalarWave_smooth hf).1
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ => exp (k*a*p.1)) :=
    (contDiff_const.mul contDiff_fst).exp
  refine ⟨ht.smul (hg.comp contDiff_snd),?_⟩
  intro t z
  obtain ⟨hi,he⟩ := hm.scalar_pointwise s h hf.continuous.continuousOn z
  rw [scalarFlow_row,scalarFlow_action,he]
  refine ⟨hi.smul (exp (k*a*t)),?_⟩
  have hd : HasDerivAt (fun r => scalarFlow k a (scalarWave φ f) r z)
      ((exp (k*a*t) * (k*a)) • scalarWave φ f z) t := by
    simpa only [scalarFlow,mul_one] using!
      (((hasDerivAt_id' t).const_mul (k*a)).exp.smul_const (scalarWave φ f z))
  rw [mul_smul] at hd
  simpa only [Complex.real_smul] using hd

end GsqgSingular.Band
