/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalBounds
public import GsqgSingular.CarrierPrincipalTime
public import GsqgSingular.LateIterationSpace

@[expose] public section

/-!
# Parity and continuity of the two moving modes

Clamping the time interval commutes with placing the two coefficients.
In particular, continuity in the common coefficient norm does not require
a derivative of the variable initial time.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
namespace GsqgSingular.Carrier.Principal
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph LateIteration
open scoped ComplexConjugate ENNReal

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {m : ℕ} {α ε : ℝ} {φ : ℝ → ℝ}
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (G : Grid)

section symmetry
variable (K : ℝ≥0∞) (W : Weights T) {U : C(T,Jet (domain ε) m)}

theorem signed_ell {σ : ℂ} (hs : conj σ = σ)
    (h : ∀ t, ∀ y ∈ domain ε, value 0 (U t) (-y) = σ * conj (value 0 (U t) y)) :
    Parity σ (ell G K W h₀ hε U) := by
  refine ⟨hermitian h₀ hε G K W U,?_⟩
  intro j t y
  by_cases hp : j = (G.N:ℤ)
  · subst j
    rw [coeff_negative, coeff_positive, dual_apply, mirror_value]
    change conj (value 0 (U t) (-y.val)) = _
    rw [h t y y.property, map_mul, hs, starRingEnd_self_apply]

  by_cases hn : j = -(G.N:ℤ)
  · subst j
    rw [neg_neg, coeff_positive, coeff_negative, dual_apply, mirror_value, h t y y.property]
  rw [coeff_else h₀ hε G K W U (j := -j) (by omega) (by omega), coeff_else h₀ hε G K W U hp hn]
  simp [value_zero]

theorem parity_ell
    (h : ∀ t, ∀ y ∈ domain ε, value 0 (U t) (-y) = -conj (value 0 (U t) y)) :
    Parity (-1) (ell G K W h₀ hε U) := by
  refine signed_ell h₀ hε G K W (by simp) ?_
  intro t y hy
  rw [h t y hy, neg_one_mul]

theorem parity_primitive
    (h : ∀ t, ∀ y ∈ domain ε, value 0 (U t) (-y) = -conj (value 0 (U t) y)) :
    Parity 1 (primitive G K W h₀ hε U) := by
  unfold primitive
  refine signed_ell h₀ hε G K W (by simp) ?_
  intro t y hy
  simp only [smul_apply, value_smul, Pi.smul_apply, smul_eq_mul, h t y hy,
    map_mul, map_neg, Complex.conj_I, neg_neg, one_mul, neg_mul_neg]

end symmetry

section tracking

variable (I : Set ℝ) [CompactSpace I]
    {A : Type*} [TopologicalSpace A] {Q : A → Moving}
    (K : ℝ) {P : Moving}

theorem pad_ell (U : C(P.Time,Jet (domain ε) m)) :
    pad I (ell G (ENNReal.ofReal K) P.W h₀ hε U) =
      ell G 0 (LateIteration.uniform I) h₀ hε (U.comp (clamp I P)) := by
  apply Capped.ext
  intro j
  rw [pad_coeff]

  by_cases hp : j = (G.N:ℤ)
  · subst j
    rw [coeff_positive, coeff_positive]
  by_cases hn : j = -(G.N:ℤ)
  · subst j
    rw [coeff_negative, coeff_negative]
    rfl
  rw [coeff_else h₀ hε G _ _ _ hp hn, coeff_else h₀ hε G _ _ _ hp hn]
  rfl

theorem uniform_continuous :
    Continuous (ell (m := m) G 0 (LateIteration.uniform I) h₀ hε) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * Real.exp 0 * 2^m,by positivity⟩)
    ?_).continuous
  intro U V
  rw [dist_eq_norm, dist_eq_norm, ← ell_sub]
  refine ell_bound h₀ hε G _ _ _ (fun _ => rfl) (R := 0) (fun _ => le_rfl)
    (norm_nonneg _) ?_
  intro t
  change ‖(U-V) t‖ ≤ ‖U-V‖ * 1
  rw [mul_one]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem tracked_ell {U : ∀ a, C((Q a).Time, Jet (domain ε) m)}
    (hu : Continuous (fun a => (U a).comp (clamp I (Q a)))) :
    Tracked I (Q := Q) (fun a => ell G (ENNReal.ofReal K) (Q a).W h₀ hε (U a)) := by
  unfold Tracked
  simp only [pad_ell]
  exact (uniform_continuous h₀ hε G I).comp hu

theorem tracked_primitive {U : ∀ a, C((Q a).Time, Jet (domain ε) m)}
    (hu : Continuous (fun a => (U a).comp (clamp I (Q a)))) :
    Tracked I (Q := Q) (fun a => primitive G (ENNReal.ofReal K) (Q a).W h₀ hε (U a)) := by
  unfold primitive
  refine tracked_ell h₀ hε G I K ?_
  apply ((continuous_const (y := -Complex.I)).smul hu).congr
  intro a
  exact ContinuousMap.ext (fun _ => rfl)


theorem tracked_velocity (w : Propagator.StripProfile α ε φ)
    {l B : ∀ a, C((Q a).Time, ℝ)} {U : ∀ a, C((Q a).Time, Jet (domain ε) m)}
    (hl : Continuous (fun a => (l a).comp (clamp I (Q a))))
    (hB : Continuous (fun a => (B a).comp (clamp I (Q a))))
    (hu : Continuous (fun a => (U a).comp (clamp I (Q a)))) :
    Tracked I (Q := Q) (fun a => primitive G (ENNReal.ofReal K) (Q a).W h₀ hε
      (rate w (l a) (B a) (U a))) :=
  by
    apply tracked_primitive h₀ hε G I K (Q := Q)
    simp only [rate_comp]
    exact rate_continuous w hl hB hu

end tracking

end GsqgSingular.Carrier.Principal
