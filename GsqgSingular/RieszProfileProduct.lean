/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszProfileInduction

@[expose] public section

/-!
# Uniform bounds for the signed density of the periodic mode
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Scales Bump density d)
open GraphLevel (signedDensity)

variable {α R ε a μ A B : ℝ} {φ f : ℝ → ℝ} {e : ℝ → ℂ} {j : ℕ}

theorem upper_jet_price (p : Bump ε φ) (hf : ContDiff ℝ ∞ f)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i ≤ j, ∀ z ∈ Band.I ε, |iteratedDeriv i (fun x => φ x ^ 2) z| ≤ A)
    (hb : ∀ i ≤ j, ∀ z ∈ Band.I ε, |iteratedDeriv i f z| ≤ B) (z : ℝ) :
    |iteratedDeriv j (upperSource φ f) z| ≤ (A + binomialCost j*A)*B := by
  have hc := binomialCost_nonneg j
  by_cases hz : z ∈ Band.I ε
  · have h := source_remainder p hf hA hB ha (fun i hi => hb i hi.le) z
    have h₀ := ha 0 (Nat.zero_le j) z hz
    rw [iteratedDeriv_zero] at h₀
    have h₁ := mul_le_mul h₀ (hb j le_rfl z hz) (abs_nonneg _) hA
    rw [← abs_mul] at h₁
    have h₂ := abs_sub_le (iteratedDeriv j (upperSource φ f) z) (φ z^2*iteratedDeriv j f z) 0
    rw [sub_zero,sub_zero] at h₂
    exact h₂.trans ((add_le_add h h₁).trans_eq (by ring))
  rw [upperSource_jet_zero p f j hz,abs_zero]
  positivity

theorem signed_jet_price (p : Bump ε φ) (he : ε ≤ 1/10)
    (hc : ContDiff ℝ ∞ e) (hr : ∀ y, signedDensity φ y ≠ 0 → e (-y) = -conj (e y))
    (hμ : 0 < μ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i ≤ j, ∀ z ∈ Band.I ε, |iteratedDeriv i (fun x => φ x ^ 2) z| ≤ A)
    (hb : ∀ i ≤ j, jetEstimate e ε μ B i) (z : ℝ) :
    let C := 2*((A+binomialCost j*A)*B)
    |iteratedDeriv j (fun x => (graphProduct φ e x).re) z| ≤ C ∧
    |iteratedDeriv j (fun x => (graphProduct φ e x).im) z| ≤ μ*C := by
  let L := 2*|z|+11
  have hL : 10 < L := by unfold L; linarith [abs_nonneg z]
  have hz : z ∈ Ioo (-(L/2)) (L/2) := abs_lt.mp (by unfold L; linarith)
  obtain ⟨hr',hi⟩ := graphDensity_reflects hL he p hr
  have hx : Reflects (fun x => (graphProduct φ e x).re)
      (upperSource φ (fun x => (e x).re)) 1 L := by
    intro t ht
    dsimp only
    rw [← graphDensity_cell hL he p e (abs_le.mpr ht)]
    exact hr' t ht
  have hy : Reflects (fun x => (graphProduct φ e x).im)
      (upperSource φ (fun x => (e x).im)) (-1) L := by
    intro t ht
    dsimp only
    rw [← graphDensity_cell hL he p e (abs_le.mpr ht)]
    exact hi t ht
  have hf : ContDiff ℝ ∞ (fun x => (e x).re) := Complex.reCLM.contDiff.comp hc
  have hg : ContDiff ℝ ∞ (fun x => (e x).im) := Complex.imCLM.contDiff.comp hc
  have hx' := upper_jet_price p hf hA hB ha (fun i h z hz => (hb i h z hz).1)
  have hy' := upper_jet_price p hg hA (mul_nonneg hμ.le hB) ha (fun i h z hz => (hb i h z hz).2)
  intro C
  rw [hx.jet (upperSource_smooth p hf) j hz,hy.jet (upperSource_smooth p hg) j hz]
  constructor
  · refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (add_le_add (hx' z) (hx' (-z))).trans_eq (by unfold C; ring)
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact (add_le_add (hy' z) (hy' (-z))).trans_eq (by unfold C; ring)

theorem product_estimate [IsProbabilityMeasure (density φ)] (s : Scales (α-1) R ε)
    (p : Bump ε φ) (h₀ : 0 < a) (j : ℕ) :
    ∃ C > 0, ∀ {L δ μ : ℝ} {n : ℕ} {e : ℝ → ℂ} {M : ℝ},
      10*π < L → 0 < δ → δ*L = 2*π → δ*n ∈ Icc a R →
      0 < μ → μ ≤ 1 → 2*μ ≤ d (α-1)/4 →
      RowGap (density φ) α L (δ*n) 2 (rankCost (α-1)) (d (α-1)/4) M →
      UpperMode φ α L δ a R ε μ n e → ∀ z,
        |iteratedDeriv j (fun x => (graphProduct φ e x).re) z| ≤ C ∧
        |iteratedDeriv j (fun x => (graphProduct φ e x).im) z| ≤ μ*C := by
  obtain ⟨B,hB,hb⟩ := profile_estimates s p h₀ j
  obtain ⟨A,hA,ha⟩ := compact_jet_price (p.smooth.pow 2) ε j
  have hj := binomialCost_nonneg j
  refine ⟨2*((A+binomialCost j*A)*B),by positivity,?_⟩
  intro L δ μ n e M hL hδ hper hk hμ hμ' hs hd h
  exact signed_jet_price p s.thin h.1 h.2.1 hμ hA.le hB.le ha
    (hb hL hδ hper hk hμ hμ' hs hd h)

end GsqgSingular.Riesz
