/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmooth

@[expose] public section

/-!
# The minus sign in the first graph displacement

The positive phase fixes the growing spectral line. Its negative
is used as the first graph harmonic. The bound on the real pair
is stated directly for the two L² representatives.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace GsqgSingular.Band
open Horizontal.VerticalJet

variable {ε q R k μ t : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
  {x y : Space (density φ)} [IsProbabilityMeasure (density φ)]

omit [IsProbabilityMeasure (density φ)] in
theorem SmoothWave.negative_trace (hw : SmoothWave ε φ q k μ f)
    (s : Scales q R ε) (h : Bump ε φ) (he : f =ᵐ[both (density φ)] t • parity x y) :
    ∀ᵐ z ∂density φ, ((-t) • x : Space (density φ)) z ^ 2 +
      ((-t) • y : Space (density φ)) z ^ 2 ≤ 1 := by
  filter_upwards [h.profile.strip,(ae_add_measure_iff.mp he).1,
    Lp.coeFn_smul (-t) x,Lp.coeFn_smul (-t) y] with z hz he' hx hy
  have hu := pow_le_pow_left₀ (norm_nonneg _) (hw.upper z (Or.inr hz)) 2
  rw [he',Pi.smul_apply,parity_pos _ _ (by linarith [(s.point hz).1]),
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply] at hu
  simp [sq] at hu
  rw [hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  nlinarith only [hu]

theorem smooth_negative_line (s : Scales q R ε) (h : Bump ε φ) :
    ∃ c > 0, ∃ C : ℕ → ℝ, ∀ k μ : ℝ, ∀ x y : Space (density φ),
      3/4 * kc (density φ) q 0 ≤ k → 0 < μ → ⟪e (density φ),x⟫_ℝ = 1 →
      Mode (density φ) q k 0 μ x y →
      ∃ (f : ℝ → ℂ) (z : ℝ), z < 0 ∧ (-f =ᵐ[both (density φ)] z • parity x y) ∧
        SmoothWave ε φ q k μ f ∧ (∀ u ∈ I ε, c ≤ (f u).re) ∧
        (∀ m, JetBound ε f m (C m) ∧ JetBound ε (-f) m (C m)) ∧
        ∀ᵐ u ∂density φ, (z • x : Space (density φ)) u ^ 2 +
          (z • y : Space (density φ)) u ^ 2 ≤ 1 := by
  obtain ⟨c,hc,C,hC⟩ := smooth_high_line s h
  refine ⟨c,hc,C,?_⟩
  intro k μ x y hk hμ hx hm
  obtain ⟨f,t,ht,he,hw,hf,hj⟩ := hC k μ x y hk hμ hx hm
  refine ⟨f,-t,neg_lt_zero.mpr ht,?_,hw,hf,fun m => ⟨hj m,?_⟩,hw.negative_trace s h he⟩
  · rw [neg_smul]
    exact he.neg
  simpa only [norm_neg,norm_one,one_mul,neg_one_mul,Pi.neg_def] using (hj m).smul (-1)

end GsqgSingular.Band
