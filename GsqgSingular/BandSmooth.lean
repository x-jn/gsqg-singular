/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothNormalize
public import GsqgSingular.BandSmoothMass
public import GsqgSingular.BandTwin

@[expose] public section

/-!
# The smooth high branch

The constants are independent of the distance of the growing
frequency from the neutral threshold. The full-line representative
has a canonical phase on the paired strips.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace GsqgSingular.Band
open Horizontal.VerticalJet

variable {ε q R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem smooth_high_line (s : Scales q R ε) (h : Bump ε φ) :
    ∃ c > 0, ∃ C : ℕ → ℝ, ∀ k μ : ℝ, ∀ x y : Space (density φ),
      3/4 * kc (density φ) q 0 ≤ k → 0 < μ → ⟪e (density φ),x⟫_ℝ = 1 →
      Mode (density φ) q k 0 μ x y →
      ∃ (f : ℝ → ℂ) (t : ℝ), 0 < t ∧ (f =ᵐ[both (density φ)] t • parity x y) ∧
        SmoothWave ε φ q k μ f ∧ (∀ z ∈ I ε, c ≤ (f z).re) ∧
        ∀ m, JetBound ε f m (C m) := by
  let A := |ceiling q R 0| + 1
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨D,hD⟩ := graph_regular s h A (highMass q R)
  refine ⟨waveFloor D,waveFloor_pos D,waveCeiling D,?_⟩
  intro k μ x y hk hμ hx hm
  have hc := kc_pos s h.profile le_rfl (Bstar_pos s h.profile)
  have hk₀ : 0 < k := lt_of_lt_of_le (mul_pos (by norm_num) hc) hk
  have hx₀ : x ≠ 0 := fun he => by simp [he] at hx
  have hb := mode_in_band s h.profile hk₀ le_rfl hμ hx₀ hm
  have ha : μ ∈ Icc (-A) A := by
    have hu := tauSq_ceiling s h.profile hk₀ le_rfl hb.le
    rw [(tauSq_mode_iff s h.profile hk₀ le_rfl hμ).mpr ⟨x,y,hx₀,hm⟩] at hu
    refine ⟨by linarith,?_⟩
    unfold A
    nlinarith [le_abs_self (ceiling q R 0),sq_nonneg (μ-1/2)]
  obtain ⟨g,he,hg,hd,hd'⟩ := hD k hk₀ 0 ⟨le_rfl,hA.le⟩ μ ha _
    (hm.graph s h.profile hx₀) (hm.high_mass s h hk hμ hx)
  have hx' := (hm.level s h.profile hμ hx).even_bounds s h.profile hk₀
    (hb.trans (kc_lt s h.profile le_rfl)).le
    (shear_range s h.profile ⟨le_rfl,(Bstar_pos s h.profile).le⟩)
  exact normalize_wave s h he hg hd hd' hx'

theorem smooth_high_wave (s : Scales q R ε) (h : Bump ε φ) :
    ∃ c > 0, ∃ C : ℕ → ℝ, ∀ k μ : ℝ, 3/4 * kc (density φ) q 0 ≤ k → 0 < μ →
      tauSq (density φ) q k 0 = μ^2 →
      ∃ f, SmoothWave ε φ q k μ f ∧ (∀ z ∈ I ε, c ≤ (f z).re) ∧
        ∀ m, JetBound ε f m (C m) := by
  obtain ⟨c,hc,C,hC⟩ := smooth_high_line s h
  refine ⟨c,hc,C,?_⟩
  intro k μ hk hμ he
  have hk₀ : 0 < k := lt_of_lt_of_le
    (mul_pos (by norm_num) (kc_pos s h.profile le_rfl (Bstar_pos s h.profile))) hk
  obtain ⟨u,v,hu,hm⟩ := (tauSq_mode_iff s h.profile hk₀ le_rfl hμ).mp he
  have hb := mode_in_band s h.profile hk₀ le_rfl hμ hu hm
  obtain ⟨a,x,y,_,hx,hm',_,_,he'⟩ := growing_mode s h.profile hk₀ le_rfl hb
  have he'' := (he' μ u v hμ hu hm).1
  subst a
  obtain ⟨f,_,_,_,hf⟩ := hC k μ x y hk hμ hx hm'
  exact ⟨f,hf⟩

end GsqgSingular.Band
