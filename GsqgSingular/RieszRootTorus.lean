/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPeriodicTorus
public import GsqgSingular.RieszRootTuning

@[expose] public section

/-!
# Periodic frozen growth with the sign and size of the frequency correction

The same coefficient that shifts the scalar count enters the tuned
frequency. Its argument uses b, the plane threshold, independently of
the frequency selected by the intermediate value theorem.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc tauSq)
open Horizontal.VerticalJet (domain)

variable {α R ε : ℝ} {φ : ℝ → ℝ}

theorem tuned_torus (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    let a := 3/4*b
    ∃ v : Band.Space (density φ), OriginVector (density φ) (α-1) b v ∧
    0 < tuneLeading (density φ) α b v ∧
    ∃ (μ₀ c C M : ℝ) (D B : ℕ → ℝ), μ₀ ∈ Ioc (0:ℝ) 1 ∧ 0 < c ∧ 0 < C ∧ 0 < M ∧
      (∀ j, 0 < D j) ∧ (∀ j, 0 < B j) ∧ 0 < centerFloor (α-1) R a ∧
      HasDerivWithinAt (fun k => tauSq (density φ) (α-1) k 0) (-c) (Iic b) b ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo a R,
        let L := movingLength n k
        let δ := k/n
        let f := steadyScalar φ α L δ
        let u := steadyVelocity φ α L δ
        |k-(b-μ^2/c+tuneLeading (density φ) α b v*(n:ℝ)^(-(α+1)))| ≤
          C*(μ^4+(n:ℝ)^(-(α+3))) ∧
        0 < δ ∧ δ*L = 2*π ∧ δ*n = k ∧ mean f = 0 ∧ Function.Even f ∧
        (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
        0 < (fderiv ℝ u 0 (0,1)).1 ∧
        AtRate (density φ) (periodicWeak (density φ) α L k) μ ∧
        WaveBounds ε φ α L k μ M B ∧
        ∃ e, UnitMode φ α L δ a R ε μ n e ∧
          (∀ j, ∀ z ∈ domain ε, atJet e j μ (D j) z) ∧ ScalarMatrix φ α L δ a R μ n e D := by
  intro b a
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  have ha' : 0 < a := by unfold a; positivity
  have hab : a ≤ b := by unfold a; linarith
  obtain ⟨v,hv⟩ := origin_exists s p.profile
  obtain ⟨z,hz⟩ := Band.response_exists s p.profile hb (Band.kc_lt s p.profile le_rfl).le
    (le_refl 0) v
  obtain ⟨μ₀,c,C,M,D,B,hμ,hc,hC,hM,hD,hB,hf,hd,h⟩ := periodic_torus ha hu s p
  obtain ⟨ht,hP,hh⟩ := precise_tuning ha hu s p ha' hab hv hz hC hd
  refine ⟨v,hv,ht,μ₀,c,_,M,D,B,hμ,hc,hP,hM,hD,hB,hf,hd,?_⟩
  filter_upwards [h,hh] with n hn h₁
  refine ⟨hn.1,fun μ hμ' => ?_⟩
  obtain ⟨k,hk,he,hδ,hper,hk',hm,hev,hsol,hβ,hat,hrest⟩ := hn.2 μ hμ'
  exact ⟨k,hk,h₁ k ⟨hk.1.le,hk.2.le⟩ μ hat he,hδ,hper,hk',hm,hev,hsol,hβ,hat,hrest⟩

end GsqgSingular.Riesz
