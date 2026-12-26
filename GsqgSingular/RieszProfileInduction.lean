/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszProfileMaximum

@[expose] public section

/-!
# Uniform all-order estimates for smooth normalized periodic modes
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Scales Bump density d)

variable {α R ε L δ a μ A H B M : ℝ} {φ : ℝ → ℝ} {e : ℝ → ℂ} {n j : ℕ}

def jetEstimate (e : ℝ → ℂ) (ε μ B : ℝ) (j : ℕ) : Prop :=
  ∀ z ∈ Band.I ε,
    |iteratedDeriv j (fun t => (e t).re) z| ≤ B ∧ |iteratedDeriv j (fun t => (e t).im) z| ≤ μ*B

theorem jetEstimate.mono (h : jetEstimate e ε μ B j) (hμ : 0 ≤ μ) (hB : B ≤ M) :
    jetEstimate e ε μ M j := fun z hz =>
  ⟨(h z hz).1.trans hB,(h z hz).2.trans (mul_le_mul_of_nonneg_left hB hμ)⟩

theorem UpperMode.jet_step [IsProbabilityMeasure (density φ)]
    (h : UpperMode φ α L δ a R ε μ n e)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (hL : 10 < L) (h₀ : 0 < a) (hk : δ*n ∈ Icc a R)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hs : 2*μ ≤ d (α-1)/4)
    (hU : ContDiff ℝ ∞ (shear φ α L)) (hj : 0 < j)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (ha : ∀ i ≤ j, ∀ z ∈ Band.I ε, |iteratedDeriv i (fun x => φ x ^ 2) z| ≤ A)
    (hu : ∀ i ≤ j, ∀ z ∈ Band.I ε, |iteratedDeriv i (shear φ α L) z| ≤ H)
    (hb : ∀ i < j, jetEstimate e ε μ B i)
    (hd : RowGap (density φ) α L (δ*n) 2 (rankCost (α-1)) (d (α-1)/4) M) :
    jetEstimate e ε μ (coupledPrice (d (α-1)/4) (stepCost α ε a A H j * B)) j := by
  have hc := h.1
  have hf : ContDiff ℝ ∞ (fun z => (e z).re) := Complex.reCLM.contDiff.comp hc
  have hg : ContDiff ℝ ∞ (fun z => (e z).im) := Complex.imCLM.contDiff.comp hc
  obtain ⟨u,hu',hx⟩ := strip_extremum s.pos hf j
  obtain ⟨w,hw,hy⟩ := strip_extremum s.pos hg j
  let X := |iteratedDeriv j (fun z => (e z).re) u|
  let Y := |iteratedDeriv j (fun z => (e z).im) w|
  let v := d (α-1)/4
  let m := stepCost α ε a A H j * B
  obtain ⟨h₁,h₂⟩ := h.2.2.1.local_actions s p hL (h₀.trans_le hk.1) hc
  obtain ⟨hr,hi⟩ := graphDensity_reflects hL s.thin p h.2.1
  have hF := graphDensity_smooth hL s.thin p (graphProduct_smooth p hc)
  have hp := graphDensity_periodic φ L e
  have h₁' : v*X ≤ m + μ*Y := by
    have hh := h₁.maximum s p hL h₀ hk (by norm_num : |(1:ℝ)| ≤ 1) hU hf hg
      (fun x => congrArg Complex.re (hp x)) (Complex.reCLM.contDiff.comp hF) hr hj hA hH hB ha hu
      (fun i hi z hz => (hb i hi z hz).1) hx hy hd hu' rfl
    rw [abs_of_pos hμ] at hh
    exact hh
  have h₂' : v*Y ≤ μ*m + μ*X := by
    have hh := h₂.maximum s p hL h₀ hk (by norm_num : |(-1:ℝ)| ≤ 1) hU hg hf
      (fun x => congrArg Complex.im (hp x)) (Complex.imCLM.contDiff.comp hF) hi hj hA hH
      (mul_nonneg hμ.le hB) ha hu (fun i hi z hz => (hb i hi z hz).2) hy hx hd hw rfl
    rw [abs_neg,abs_of_pos hμ,mul_left_comm (stepCost α ε a A H j)] at hh
    exact hh
  have hv : 0 < v := div_pos (Band.d_pos s.exponent) (by norm_num)
  have hm : 0 ≤ m := mul_nonneg (stepCost_nonneg s h₀ hA hH j) hB
  obtain ⟨hx',hy'⟩ := derivative_couple hv hm hμ hμ' hs (abs_nonneg _) (abs_nonneg _) h₁' h₂'
  exact fun z hz => ⟨(hx z hz).trans hx',(hy z hz).trans hy'⟩

theorem profile_estimates [IsProbabilityMeasure (density φ)] (s : Scales (α-1) R ε)
    (p : Bump ε φ) (h₀ : 0 < a) (j : ℕ) :
    ∃ B > 0, ∀ {L δ μ : ℝ} {n : ℕ} {e : ℝ → ℂ} {M : ℝ},
      10*π < L → 0 < δ → δ*L = 2*π → δ*n ∈ Icc a R →
      0 < μ → μ ≤ 1 → 2*μ ≤ d (α-1)/4 →
      RowGap (density φ) α L (δ*n) 2 (rankCost (α-1)) (d (α-1)/4) M →
      UpperMode φ α L δ a R ε μ n e → ∀ i ≤ j, jetEstimate e ε μ B i := by
  induction j with
  | zero =>
    refine ⟨max (upperCap (α-1)) (upperImag (α-1) R a),
      lt_max_of_lt_left (upperCap_pos s),?_⟩
    intro L δ μ n e M _ _ _ _ hμ _ _ _ h i hi
    rw [Nat.eq_zero_of_le_zero hi]
    intro z hz
    rw [iteratedDeriv_zero,iteratedDeriv_zero]
    obtain ⟨_,hx,hy⟩ := h.2.2.2.2 z hz
    exact ⟨hx.trans (le_max_left _ _),hy.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hμ.le)⟩
  | succ j ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨A,hA,ha⟩ := compact_jet_price (p.smooth.pow 2) ε (j+1)
    obtain ⟨H,hH,hu⟩ := shear_price s p (j+1)
    let C := coupledPrice (d (α-1)/4) (stepCost α ε a A H (j+1) * B)
    refine ⟨max B C,lt_max_of_lt_left hB,?_⟩
    intro L δ μ n e M hL hδ hper hk hμ hμ' hs hd h i hi
    have hh := hb hL hδ hper hk hμ hμ' hs hd h
    rcases Nat.lt_or_eq_of_le hi with hi'|rfl
    · exact (hh i (by omega)).mono hμ.le (le_max_left _ _)
    have hL' : 10 < L := by linarith [two_le_pi]
    have hU := shear_smooth (by linarith [s.exponent.1] : 1 < α)
      (by linarith [s.exponent.2]) hL' hδ hper s.thin p
    exact (h.jet_step s p hL' h₀ hk hμ hμ' hs hU (Nat.succ_pos j) hA.le hH.le hB.le ha
      (hu L hL) (fun i hi => hh i (by omega)) hd).mono hμ.le (le_max_right _ _)

end GsqgSingular.Riesz
