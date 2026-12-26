/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszProfileNormalize

@[expose] public section

/-!
# Derivatives on both closed strips at unit supremum
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Scales Bump density d)
open GraphLevel (signedDensity)
open Horizontal.VerticalJet (domain)

variable {α R ε L δ a μ ρ C B : ℝ} {φ g : ℝ → ℝ} {e f : ℝ → ℂ} {n j : ℕ}

theorem reflected_bound (s : Scales (α-1) R ε) (p : Bump ε φ) (hg : ContDiff ℝ ∞ g)
    (hρ : |ρ| = 1) (hr : ∀ z, signedDensity φ z ≠ 0 → g (-z) = ρ*g z)
    (hb : ∀ z ∈ Band.I ε, |iteratedDeriv j g z| ≤ B) :
    ∀ z ∈ domain ε, |iteratedDeriv j g z| ≤ B := by
  have hh : ∀ᵐ t ∂density φ, |iteratedDeriv j g (-t)| ≤ B := by
    filter_upwards [signed_nonzero s.thin p,p.profile.strip] with t ht hz
    have he : (fun z => g (-z)) =ᶠ[𝓝 t] (fun z => ρ*g z) := by
      filter_upwards [(GraphLevel.signedDensity_smooth p).continuous.continuousAt.eventually_ne ht]
        with z h using hr z h
    have hj := congrArg abs (he.iteratedDeriv_eq j)
    rw [iteratedDeriv_comp_neg,smul_eq_mul,iteratedDeriv_const_mul_field,
      abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul,hρ,one_mul] at hj
    exact hj.trans_le (hb t hz)
  have hv := p.le_on_of_ae s.pos ((smooth_jet hg j).continuous.comp continuous_neg).abs.continuousOn
    continuousOn_const hh
  rintro z (hz|hz)
  · have hn : -z ∈ Band.I ε := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    have hw : |iteratedDeriv j g (- -z)| ≤ B := hv _ hn
    rwa [neg_neg] at hw
  exact hb z hz

theorem full_jet (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hc : ContDiff ℝ ∞ e) (hr : ∀ y, signedDensity φ y ≠ 0 → e (-y) = -conj (e y))
    (hb : jetEstimate e ε μ B j) :
    ∀ z ∈ domain ε,
      |iteratedDeriv j (fun x => (e x).re) z| ≤ B ∧
      |iteratedDeriv j (fun x => (e x).im) z| ≤ μ*B := by
  intro z hz
  constructor
  · apply reflected_bound (j:=j) (g:=fun x => (e x).re) s p (Complex.reCLM.contDiff.comp hc)
      (by norm_num : |(-1:ℝ)| = 1) _ (fun t ht => (hb t ht).1) z hz
    intro x hx
    simp [hr x hx]
  apply reflected_bound (j:=j) (g:=fun x => (e x).im) s p (Complex.imCLM.contDiff.comp hc)
    (by norm_num : |(1:ℝ)| = 1) _ (fun t ht => (hb t ht).2) z hz
  intro x hx
  simp [hr x hx]

def atJet (e : ℝ → ℂ) (j : ℕ) (μ B z : ℝ) : Prop :=
  |iteratedDeriv j (fun x => (e x).re) z| ≤ B ∧
    |iteratedDeriv j (fun x => (e x).im) z| ≤ μ*B

theorem scaleJet {S z : ℝ} (h : atJet e j μ B z) (hB : 0 ≤ B) (hμ : 0 < μ)
    (hC : C ∈ Ioc 0 S) : atJet (scaleProfile C e) j μ (S*B) z := by
  simp only [atJet,scaleProfile,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    iteratedDeriv_const_mul_field,abs_mul,abs_of_pos hC.1]
  refine ⟨(mul_le_mul_of_nonneg_left h.1 hC.1.le).trans (mul_le_mul_of_nonneg_right hC.2 hB),?_⟩
  exact ((mul_le_mul_of_nonneg_left h.2 hC.1.le).trans
    (mul_le_mul_of_nonneg_right hC.2 (mul_nonneg hμ.le hB))).trans_eq (by ring)

theorem unit_estimates [IsProbabilityMeasure (density φ)] (s : Scales (α-1) R ε)
    (p : Bump ε φ) (h₀ : 0 < a) (j : ℕ) :
    ∃ B > 0, ∀ {L δ μ : ℝ} {n : ℕ} {f : ℝ → ℂ} {M : ℝ},
      10*π < L → 0 < δ → δ*L = 2*π → δ*n ∈ Icc a R →
      0 < μ → μ ≤ 1 → 2*μ ≤ d (α-1)/4 →
      RowGap (density φ) α L (δ*n) 2 (rankCost (α-1)) (d (α-1)/4) M →
      UnitMode φ α L δ a R ε μ n f →
        (∀ z ∈ domain ε, atJet f j μ B z) ∧
        (∀ z, atJet (graphProduct φ f) j μ B z) := by
  obtain ⟨B,hB,hb⟩ := profile_estimates s p h₀ j
  obtain ⟨D,hD,hd⟩ := product_estimate s p h₀ j
  have hS := inv_pos.mpr (upperFloor_pos s)
  have hM : 0 < max B D := lt_max_of_lt_left hB
  refine ⟨(upperFloor (α-1) R)⁻¹ * max B D, mul_pos hS hM,?_⟩
  intro L δ μ n f M hL hδ hper hk hμ hμ' hs hr H
  obtain ⟨C,hC,e,h,rfl⟩ := H.2.2.2.2.2
  have hj := (hb hL hδ hper hk hμ hμ' hs hr h j le_rfl).mono hμ.le (le_max_left B D)
  refine ⟨fun z hz => scaleJet (full_jet s p h.1 h.2.1 hj z hz) hM.le hμ hC,?_⟩
  rw [show graphProduct φ (scaleProfile C e) = scaleProfile C (graphProduct φ e) by
    funext z; unfold graphProduct scaleProfile; ring]
  intro z
  obtain ⟨hx,hy⟩ := hd hL hδ hper hk hμ hμ' hs hr h z
  exact scaleJet ⟨hx.trans (le_max_right _ _),hy.trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hμ.le)⟩ hM.le hμ hC

end GsqgSingular.Riesz
