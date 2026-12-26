/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszJetHarmonic
public import GsqgSingular.RieszUnitTorus

@[expose] public section

/-!
# Periodic frozen growth with the full sequence of harmonic bounds

The frequency count is fixed first. The reduced rate may then be any
sufficiently small positive number. The integer in the resolvent's
time exponent is free and independent of the frequency count.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc tauSq)
open Horizontal.VerticalJet (domain)

variable {α R ε : ℝ} {φ : ℝ → ℝ}

theorem periodic_torus (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    let a := 3/4*b
    ∃ (μ₀ c C M : ℝ) (D B : ℕ → ℝ), μ₀ ∈ Ioc (0:ℝ) 1 ∧ 0 < c ∧ 0 < C ∧ 0 < M ∧
      (∀ j, 0 < D j) ∧ (∀ j, 0 < B j) ∧ 0 < centerFloor (α-1) R a ∧
      HasDerivWithinAt (fun k => tauSq (density φ) (α-1) k 0) (-c) (Iic b) b ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo a R,
        let L := movingLength n k
        let δ := k/n
        let f := steadyScalar φ α L δ
        let u := steadyVelocity φ α L δ
        |k-(b-μ^2/c)| ≤ C*(μ^4+(n:ℝ)^(-(α+1))) ∧
        0 < δ ∧ δ*L = 2*π ∧ δ*n = k ∧ mean f = 0 ∧ Function.Even f ∧
        (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
        0 < (fderiv ℝ u 0 (0,1)).1 ∧
        AtRate (density φ) (periodicWeak (density φ) α L k) μ ∧
        WaveBounds ε φ α L k μ M B ∧
        ∃ e, UnitMode φ α L δ a R ε μ n e ∧
          (∀ j, ∀ z ∈ domain ε, atJet e j μ (D j) z) ∧ ScalarMatrix φ α L δ a R μ n e D := by
  intro b a
  obtain ⟨μ₀,c,C,D,hμ₀,hc,hC,hD,hf,hder,h⟩ := unit_torus ha hu s p
  obtain ⟨M,B,hM,hB,hh⟩ := harmonic_jets ha hu s p
  refine ⟨min μ₀ 1,c,C,M,D,B,⟨lt_min hμ₀ zero_lt_one,min_le_right _ _⟩,hc,hC,hM,hD,hB,
    hf,hder,?_⟩
  filter_upwards [h,hh] with n hn h₁
  refine ⟨hn.1,fun μ hμ => ?_⟩
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hμ.2
  obtain ⟨k,hk,he,hδ,hper,hd,hm,hev,hsol,hβ,hat,he'⟩ := hn.2 μ ⟨hμ.1,h₂⟩
  exact ⟨k,hk,he,hδ,hper,hd,hm,hev,hsol,hβ,hat,
    h₁ k ⟨hk.1.le,hk.2.le⟩ μ ⟨hμ.1,h₃.le⟩ hat,he'⟩

end GsqgSingular.Riesz
