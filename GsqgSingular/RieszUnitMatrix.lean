/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszProfileFull

@[expose] public section

/-!
# The physical scalar and velocity matrix at unit supremum
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Scales Bump density d)
open Horizontal.VerticalJet (domain)

variable {α R ε L δ a μ : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {n : ℕ} {D : ℕ → ℝ}

def ScalarMatrix (φ : ℝ → ℝ) (α L δ a R μ : ℝ) (n : ℕ) (f : ℝ → ℂ) (D : ℕ → ℝ) : Prop :=
  let k := δ*n
  let F := graphDensity φ L f
  let P := modeRe α L k F 0
  let c := centerFloor (α-1) R a
  Linearized α (steadyScalar φ α L δ) (steadyVelocity φ α L δ)
    (perturbation α δ (k*μ) n F) (perturbationVelocity α δ (k*μ) n F) ∧
    (∃ A : ℝ, 0 < A ∧ ∀ t, perturbation α δ (k*μ) n F t (0,δ) = -A * exp (k*μ*t)) ∧
    modeIm α L k F 0 = 0 ∧ 0 < 2*Band.G (α-1) R 2*c ∧
    2*Band.G (α-1) R 2*c ≤ P ∧ P ≤ k^(α-2)*D 0 ∧
    ∀ r : ℝ, let M := linearMatrix φ α L δ (k*μ) n F r
      M.d = -M.a ∧ |M.a| ≤ 2*|r| * k*(k^(α-2)*(μ*D 1)) ∧
      |M.b - Band.beta (density φ) (α-1)| ≤
        20*Cboth α 2*δ^(α+1) + 2*|r| * (k^(α-2)*D 2) ∧
      M.c = 2*r*k^2*P ∧ (0 < r → 0 < M.c)

theorem UnitMode.scalarMatrix (H : UnitMode φ α L δ a R ε μ n f)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (h₀ : 0 < a)
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hk : δ*n ∈ Icc a R)
    (hj : ∀ j z, atJet (graphProduct φ f) j μ (D j) z) :
    ScalarMatrix φ α L δ a R μ n f D := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hL' : 10 < L := by linarith [two_le_pi]
  have hk' : 0 < δ*((n:ℤ):ℝ) := by rw [Int.cast_natCast]; exact h₀.trans_le hk.1
  have hn : (n:ℤ) ≠ 0 := fun h => by rw [h,Int.cast_zero,mul_zero] at hk'; exact lt_irrefl _ hk'
  have hR : δ*((n:ℤ):ℝ) ≤ R := by rw [Int.cast_natCast]; exact hk.2
  have hr := H.reflect s p
  have hc := graphProduct_smooth p H.1
  have hpos := centerFloor_pos s h₀
  have hmin := H.2.2.2.2.1
  have h₁ := hpos.trans_le (hmin 1 ⟨by linarith [s.pos],by linarith [s.pos]⟩)
  have ht (r : ℝ) := graph_matrix ha hu hL hδ hper hk' hR s p hc hr hpos hmin
    (B:=D 0) (A:=μ*D 1) (D:=D 2)
    (fun z => by simpa only [iteratedDeriv_zero] using (hj 0 z).1)
    (fun z => by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (hj 1 z).2)
    (fun z => by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (hj 2 z).1)
    (δ*n*μ) r
  simp only [Int.cast_natCast] at ht
  unfold ScalarMatrix
  refine ⟨?_,pointwise_growth hL' hδ s.pos s.thin p h₁ _ _ _,(ht 0).1,(ht 0).2.1,
    (ht 0).2.2.1,(ht 0).2.2.2.1,fun r => (ht r).2.2.2.2⟩
  apply graphIdentity.solution ha hu hL' hδ hper hn s.thin p hc hr
  simpa only [Int.cast_natCast] using H.2.2.1

theorem uniform_matrix [IsProbabilityMeasure (density φ)] (s : Scales (α-1) R ε)
    (p : Bump ε φ) (h₀ : 0 < a) :
    ∃ D : ℕ → ℝ, (∀ j, 0 < D j) ∧ ∀ {L δ μ : ℝ} {n : ℕ} {f : ℝ → ℂ} {M : ℝ},
      10*π < L → 0 < δ → δ*L = 2*π → δ*n ∈ Icc a R →
      0 < μ → μ ≤ 1 → 2*μ ≤ d (α-1)/4 →
      RowGap (density φ) α L (δ*n) 2 (rankCost (α-1)) (d (α-1)/4) M →
      UnitMode φ α L δ a R ε μ n f →
        (∀ j, ∀ z ∈ domain ε, atJet f j μ (D j) z) ∧ ScalarMatrix φ α L δ a R μ n f D := by
  choose D hD hd using unit_estimates s p h₀
  refine ⟨D,hD,?_⟩
  intro L δ μ n f M hL hδ hper hk hμ hμ' hs hr H
  have h (j : ℕ) := hd j hL hδ hper hk hμ hμ' hs hr H
  exact ⟨fun j => (h j).1,H.scalarMatrix s p h₀ hL hδ hper hk (fun j => (h j).2)⟩

end GsqgSingular.Riesz
