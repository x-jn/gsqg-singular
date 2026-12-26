/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothImaginary
public import GsqgSingular.BandSmoothPointwise

@[expose] public section

/-! # Simultaneous vertical bounds and pointwise high-frequency equation -/

noncomputable section
open Set MeasureTheory Filter Real
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet

variable {ε q R k μ : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem smooth_high_imaginary (s : Scales q R ε) (h : Bump ε φ) :
    ∃ C : ℕ → ℝ, ∀ k μ : ℝ, ∀ x y : Space (density φ),
      3/4 * kc (density φ) q 0 ≤ k → 0 < μ → ⟪e (density φ),x⟫_ℝ = 1 →
      Mode (density φ) q k 0 μ x y → ∀ (f : ℝ → ℂ) (t : ℝ), 0 < t →
        (f =ᵐ[both (density φ)] t • parity x y) → SmoothWave ε φ q k μ f →
        ∀ m, JetBound ε (imaginary f) m (μ*C m) := by
  obtain ⟨D,hD⟩ := balanced_regular s h
  let δ := scaleFloor q R * highOmegaFloor (density φ) q
  have hδ : 0 < δ := mul_pos (scaleFloor_pos s) (highOmegaFloor_pos s h.profile)
  refine ⟨fun m => 8/δ * jetSum D m,?_⟩
  intro k μ x y hk hμ hx hm f t ht he hw m
  have hk₀ : 0 < k := lt_of_lt_of_le
    (mul_pos (by norm_num) (kc_pos s h.profile le_rfl (Bstar_pos s h.profile))) hk
  have hx₀ : x ≠ 0 := fun he => by simp [he] at hx
  have hc := (mode_in_band s h.profile hk₀ le_rfl hμ hx₀ hm).le
  obtain ⟨g,hg,hd,hb⟩ := hD k 0 hk₀ le_rfl hc
  have hj := imaginary_jet s hd hb m
  have hr := imaginary_relation s h hk₀ hc hμ hx hm hw he hg hd.continuous
  let A := √(omegaBand q k 0) * phaseScale s h.profile (k,0)
  have hA : δ ≤ A := phase_denominator s h.profile hk hc
  have ht' := hw.scale_le s h hk₀ hc hμ hx hm ht he
  refine ((hj.smul ((μ*t/A:ℝ):ℂ)).congr hr.symm).weaken ?_
  rw [Complex.norm_real,Real.norm_of_nonneg
    (div_nonneg (mul_pos hμ ht).le (hδ.le.trans hA)),← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht' hμ.le) hδ hA) hj.nonneg

theorem smooth_high_pointwise (s : Scales q R ε) (h : Bump ε φ) :
    ∃ c > 0, ∃ C : ℕ → ℝ, ∀ k μ : ℝ, 3/4 * kc (density φ) q 0 ≤ k → 0 < μ →
      tauSq (density φ) q k 0 = μ^2 →
      ∃ f, SmoothWave ε φ q k μ f ∧ (∀ z ∈ I ε, c ≤ (f z).re) ∧
        (∀ m, JetBound ε f m (C m) ∧ JetBound ε (imaginary f) m (μ*C m)) ∧
        (∀ z ∈ domain ε, Integrable (graphRow q k f z) (both (density φ)) ∧
          graphAction (density φ) q k 0 f z = ((k*μ:ℝ):ℂ) * f z) ∧
        potential q k (scalarWave φ f) 0 = (centerMass φ q k f:ℂ) ∧
        centerMass φ q k f ∈ Icc (2 * (G q R 2 * c)) (2 * base q (3/4)) := by
  obtain ⟨c,hc,A,ha⟩ := smooth_high_line s h
  obtain ⟨D,hd⟩ := smooth_high_imaginary s h
  refine ⟨c,hc,fun m => max (A m) (D m),?_⟩
  intro k μ hk hμ he
  have hk₀ : 0 < k := lt_of_lt_of_le
    (mul_pos (by norm_num) (kc_pos s h.profile le_rfl (Bstar_pos s h.profile))) hk
  obtain ⟨u,v,hu,hm⟩ := (tauSq_mode_iff s h.profile hk₀ le_rfl hμ).mp he
  have hb := mode_in_band s h.profile hk₀ le_rfl hμ hu hm
  obtain ⟨a,x,y,_,hx,hm',_,_,he'⟩ := growing_mode s h.profile hk₀ le_rfl hb
  have he'' := (he' μ u v hμ hu hm).1
  subst a
  obtain ⟨f,t,ht,hf,hw,hl,hj⟩ := ha k μ x y hk hμ hx hm'
  refine ⟨f,hw,hl,?_,hw.mode.pointwise s h hw.smooth.continuous.continuousOn,
    hw.center s h hk₀ (hb.trans (kc_lt s h.profile le_rfl)).le hc hl⟩
  intro m
  exact ⟨(hj m).weaken (le_max_left _ _),
    (hd k μ x y hk hμ hx hm' f t ht hf hw m).weaken
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hμ.le)⟩

end GsqgSingular.Band
