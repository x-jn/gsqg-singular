/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepFirstShared
public import GsqgSingular.PropagatorFirstPhysical

@[expose] public section

/-!
# The untruncated frozen inverse as a bounded linear operator

The ordinary norm bound allows the same solution to be viewed in
the lattice Banach space. The separate inequality for the physical
seminorms retains the frequency-dependent gain.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open Horizontal.Capped (Grid Space coeff coeff_add coeff_smul finite_coeff)
open LateGraph (observation)
open scoped ENNReal

variable {α ε R L P f C : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

def firstOperatorCost (α L C : ℝ) (M : ℕ) : ℝ :=
  (jetRatio α L^(M+1))⁻¹ * (cost M C 1 * (L^82 * (Real.sqrt 2 + ((M:ℝ)+1))))

theorem first_operator (hL : 2 ≤ L) (hm : (M:ℝ)+1 ≤ L) (hf : 0 < f)
    (hP : P ∈ Icc 1 (L^20)) (hC : 0 ≤ C) (F : Family ε M (-(L^40)))
    (hsub : ∀ k N N', F k (N-N') = F k N - F k N')
    (hsmul : ∀ k (z : ℂ) N, F k (z • N) = z • F k N)
    (he : ∀ k N, FirstEstimates w σ L P f C k N (F k N)) (G : Grid) :
    let D := FirstWeights.physical α (one_le_two.trans hL) hf (zero_lt_one.trans_le hP.1)
    let V := Space G ∞ D.weights (domain ε) M
    let O := observation w σ M
    ∃ T : V →L[ℂ] V, (∀ N j, coeff (T N) j = F (G.freq j) (coeff N j)) ∧
      (∀ N, D.seminorm O G ∞ (T N) ≤ cost M C 1 * D.sourceSeminorm O G hP N) ∧
      ‖T‖ ≤ firstOperatorCost α L C M := by
  intro D V O
  have h₁ := one_le_two.trans hL
  have hp := zero_lt_one.trans_le hP.1
  have hZ := D.comparison O G ∞
  have hY := D.source_comparison O G hP
  have hc := cost_nonneg M C 1
  have ht (N : V) :
      ∃ X : V, (∀ j, coeff X j = F (G.freq j) (coeff N j)) ∧
        D.seminorm O G ∞ X ≤ cost M C 1 * D.sourceSeminorm O G hP N := by
    have hN := finite_coeff N
    have hs := (firstPrice_finite_iff w σ h₁ hf hp G (coeff N) hP).mp hN
    let X := fun j => F (G.freq j) (coeff N j)
    obtain ⟨hx,hb⟩ := first_sum w σ hL hm hP hC
      (ξ := G.freq) (X := X) (N := coeff N) (fun j => he (G.freq j) (coeff N j)) hs
    have hX := (firstMass_finite_iff w σ h₁ hf hp G X).mpr hx
    refine ⟨hX.toSpace,fun j => congrFun hX.coefficient j,?_⟩
    have hd : hN.toSpace = N := Horizontal.Capped.ext fun j => congrFun hN.coefficient j
    have hn := firstPrice_norm w σ h₁ hf hp G (coeff N) hP hN
    rw [hd] at hn
    exact (firstMass_norm w σ h₁ hf hp G X hX).le.trans
      (hb.trans_eq (congrArg (cost M C 1 * ·) hn.symm))
  choose T hT hB using ht
  have hadd (k : ℝ) (N N' : Course ε M (-(L^40))) :
      F k (N+N') = F k N + F k N' := by
    have h := hsub k (N+N') N'
    rw [add_sub_cancel_right] at h
    exact sub_eq_iff_eq_add.mp h.symm
  let A : V →ₗ[ℂ] V :=
    { toFun := T
      map_add' := fun N N' => Horizontal.Capped.ext fun j => by
        change coeff (T (N+N')) j = coeff (T N + T N') j
        rw [hT,coeff_add,hadd,coeff_add,hT,hT]
      map_smul' := fun z N => Horizontal.Capped.ext fun j => by
        change coeff (T (z • N)) j = coeff (z • T N) j
        rw [hT,coeff_smul,hsmul,coeff_smul,hT] }
  have hnorm (N : V) : ‖A N‖ ≤ firstOperatorCost α L C M * ‖N‖ := by
    have hz := (hB N).trans (mul_le_mul_of_nonneg_left (hY.upper N) hc)
    exact (hZ.lower (T N)).trans ((mul_le_mul_of_nonneg_left hz hZ.lower_pos.le).trans_eq
      (by simp only [firstOperatorCost,mul_assoc]))
  let B := A.mkContinuous _ hnorm
  exact ⟨B,hT,hB,B.opNorm_le_bound
    (mul_nonneg hZ.lower_pos.le (mul_nonneg hc hY.upper_nonneg)) hnorm⟩

variable [IsProbabilityMeasure (density φ)]

theorem first_banach (M : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∃ hL : 2 ≤ L, ∀ {f : ℝ},
      ∀ hf : Tuned (density φ) (α-1) R (1/L^40) f,
      let T := Schedule.frozen (-(L^40)) 0 f 0 (hf.pos σ w.bump.profile).le le_rfl
      ∃ (U : ∀ k : ℝ, 0 < k → Graph (density φ) →L[ℝ] Graph (density φ))
        (Y : ∀ k : ℝ, 0 < k → Graph (density φ)) (F : Family ε M (-(L^40))),
        (∀ k hk, Choice (density φ) (α-1) (f*k) (f*(1/L^40)) (U k hk) (Y k hk)) ∧
        (∀ k N, IsResponse w T k N (F k N)) ∧
        (∀ k hk N, FirstEnds w σ (U k hk) k (F k N)) ∧
        (∀ k hk N X, IsResponse w T k N X → FirstEnds w σ (U k hk) k X → X = F k N) ∧
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) ∧
        (∀ k N, EvenPotential N → OddCoefficient (F k N)) ∧
        (∀ N, F 0 N = 0) ∧
        (∀ k N, 7/2 < |k| → extend (F k N) (-(L^40)) = 0) ∧
        (∀ n k N, SmoothTrace w (firstTraceCost w σ n) n (extend (F k N) (-(L^40)))) ∧
        ∀ (P : ℝ) (hP : P ∈ Icc 1 (L^20)) (G : Grid),
        let D := FirstWeights.physical α (one_le_two.trans hL) (hf.pos σ w.bump.profile)
          (zero_lt_one.trans_le hP.1)
        let V := Space G ∞ D.weights (domain ε) M
        let O := observation w σ M
        ∃ A : V →L[ℂ] V, (∀ N j, coeff (A N) j = F (G.freq j) (coeff N j)) ∧
          (∀ N, D.seminorm O G ∞ (A N) ≤ cost M C 1 * D.sourceSeminorm O G hP N) ∧
          ‖A‖ ≤ firstOperatorCost α L C M := by
  obtain ⟨C,hC,hs⟩ := first_shared w σ M
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,eventually_ge_atTop 2,eventually_ge_atTop ((M:ℝ)+1)] with L h hL hm
  refine ⟨hL,?_⟩
  intro f hf T
  obtain ⟨U,Y,F,hU,he,hb,hsub,hsmul,hbar,ho,h₀,hhi,htr,hall⟩ := h hf
  refine ⟨U,Y,F,hU,he,hb,?_,hbar,ho,h₀,hhi,htr,?_⟩
  · intro k hk N X hX hx
    exact FirstEnds.unique (first_time L) (hf.pos σ w.bump.profile) hk (hU k hk)
      hX (he k N) hx (hb k hk N)
  intro P hP G
  exact first_operator w σ hL hm (hf.pos σ w.bump.profile) hP hC.le F hsub hsmul
    (hall P hP).1 G

end GsqgSingular.WeightedStep
