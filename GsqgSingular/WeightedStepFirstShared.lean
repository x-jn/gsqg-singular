/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepFirstLinear
public import GsqgSingular.WeightedStepFirstContinuity

@[expose] public section

/-!
# One frozen selection for all radius divisors

The frequency projections precede the radius choice. The same
complex-linear inverse works at all radii in the specified range,
both mode by mode and on the untruncated lattice.
-/

noncomputable section

set_option maxHeartbeats 1400000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)

variable {α ε R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem first_shared (M : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ},
      ∀ hf : Tuned (density φ) (α-1) R (1/L^40) f,
      let T := Schedule.frozen (-(L^40)) 0 f 0 (hf.pos σ w.bump.profile).le le_rfl
      ∃ (U : ∀ k : ℝ, 0 < k → Graph (density φ) →L[ℝ] Graph (density φ))
        (Y : ∀ k : ℝ, 0 < k → Graph (density φ)) (F : Family ε M (-(L^40))),
        (∀ k hk, Choice (density φ) (α-1) (f*k) (f*(1/L^40)) (U k hk) (Y k hk)) ∧
        (∀ k N, IsResponse w T k N (F k N)) ∧
        (∀ k hk N, FirstEnds w σ (U k hk) k (F k N)) ∧
        (∀ k N N', F k (N-N') = F k N - F k N') ∧
        (∀ k (z : ℂ) N, F k (z • N) = z • F k N) ∧
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) ∧
        (∀ k N, EvenPotential N → OddCoefficient (F k N)) ∧
        (∀ N, F 0 N = 0) ∧
        (∀ k N, 7/2 < |k| → extend (F k N) (-(L^40)) = 0) ∧
        (∀ n k N, SmoothTrace w (firstTraceCost w σ n) n (extend (F k N) (-(L^40)))) ∧
        ∀ P ∈ Icc (1:ℝ) (L^20),
          (∀ k N, FirstEstimates w σ L P f C k N (F k N)) ∧
          ∀ (ξ : ℤ → ℝ) (N : ℤ → Course ε M (-(L^40))),
          Summable (fun j => firstPrice w σ L P f (ξ j) (N j)) →
          Summable (fun j => firstMass w σ L P f (ξ j) (F (ξ j) (N j))) ∧
          (∑' j, firstMass w σ L P f (ξ j) (F (ξ j) (N j))) ≤
            cost M C 1 * ∑' j, firstPrice w σ L P f (ξ j) (N j) := by
  classical
  obtain ⟨C,hC,h⟩ := first_positive w σ M
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 2,eventually_ge_atTop ((M:ℝ)+1)] with L hp hL hm
  intro f hf T
  have h₁ := one_le_two.trans hL
  have hf₀ := hf.pos σ w.bump.profile
  have ht := first_time L
  choose U Y hU using fun k (hk : 0 < k) =>
    choice_exists σ w.bump.profile (mul_pos hf₀ hk) (f*(1/L^40))
  have hb : (1:ℝ) ∈ Icc (1:ℝ) (L^20) := ⟨le_rfl,one_le_pow₀ h₁⟩
  choose F _ he hi using fun k (hk : 0 < k) => hp hb hf hk (hU k hk)
  have hs (k : ℝ) (hk : 0 < k) (N : Course ε M (-(L^40))) :
      FirstEnds w σ (U k hk) k (F k hk N) :=
    (ends_iff_seed w σ ht hf₀ hk (hU k hk) (he k hk N)).mpr (hi k hk N)
  refine ⟨U,Y,signed F,hU,signed_response F he,?_,signed_sub F ?_,signed_smul F ?_,
    signed_conj F,signed_odd F ?_,signed_zero F,signed_high F ?_,?_,?_⟩
  · intro k hk N
    rw [signed_pos F hk]
    exact hs k hk N
  · intro k hk N N'
    exact FirstEnds.unique ht hf₀ hk (hU k hk) (he k hk _) ((he k hk N).sub (he k hk N'))
      (hs k hk _) ((hs k hk N).sub (hs k hk N'))
  · intro k hk z N
    exact FirstEnds.unique ht hf₀ hk (hU k hk) (he k hk _) ((he k hk N).smul z)
      (hs k hk _) ((hs k hk N).smul z)
  · intro k hk N hN
    apply response_odd w σ ht hk.le (he k hk N) hN
    rw [hi]
    exact firstSeed_odd σ w.bump.profile ht _ _ _ _ (even_forcing w hN)
  · exact fun k hk N => (hs k hk N).2
  · intro n
    apply signed_trace F
    intro k hk N
    obtain ⟨x,hx,hb'⟩ := (first_lift w σ n).choose_spec.2 ht (mul_pos hf₀ hk)
      (hU k hk) (embed_integrable w ht N)
    refine ⟨x,hx.trans (hi k hk N).symm,?_⟩
    rw [hi,← hx]
    exact hb'
  intro P hP
  have he' (k : ℝ) (hk : 0 < k) (N : Course ε M (-(L^40))) :
      FirstEstimates w σ L P f C k N (F k hk N) := by
    obtain ⟨X,hb',hX,hx⟩ := hp hP hf hk (hU k hk) N
    have hh : X = F k hk N := hX.unique ht (he k hk N)
      (w.embed_injective M (hx.trans (hi k hk N).symm))
    rwa [← hh]
  have hall := signed_estimate w σ F h₁ hP.1 hC.le he'
  refine ⟨hall,?_⟩
  intro ξ N hN
  exact first_sum w σ hL hm hP hC.le (fun j => hall (ξ j) (N j)) hN

end GsqgSingular.WeightedStep
