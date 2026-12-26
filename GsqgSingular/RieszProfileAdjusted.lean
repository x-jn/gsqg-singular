/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszProfileAction

@[expose] public section

/-!
# Principal row contraction and the lower-order remainder
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Scales Bump density)

variable {α R ε L a k ρ m A X B v M : ℝ} {φ f g F : ℝ → ℝ} {j : ℕ}

theorem shifted_action (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hk : 0 < k)
    (he : ε ≤ 1/10) (p : Bump ε φ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F)
    (hr : Reflects F (upperSource φ f) ρ L) (hj : 0 < j) (m t : ℝ) :
    iteratedDeriv j (foldedAction α L k F) t =
      (∫ z in segment L, (doubleRow α L k (ρ*(-1)^j) t z - m) * (φ z^2*iteratedDeriv j f z)) +
      (∫ z in segment L, (doubleRow α L k (ρ*(-1)^j) t z - m) *
        crossJet (fun x => φ x^2) f j z) := by
  have hL' : 0 < L := by linarith
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  let g := iteratedDeriv j (upperSource φ f)
  let u := fun z => φ z^2 * iteratedDeriv j f z
  let b := doubleRow α L k (ρ*(-1)^j) t
  have hg : Continuous g := (smooth_jet (upperSource_smooth p hf) j).continuous
  have hu' : Continuous u := (p.smooth.continuous.pow 2).mul (smooth_jet hf j).continuous
  have hi : IntegrableOn b (segment L) := doubleRow_integrable hq hL' hk.ne' _ _
  have hc : IntegrableOn (fun z => b z - m) (segment L) :=
    hi.sub (integrableOn_const (by simp [segment]))
  rw [paired_action ha hu hL' hk.ne' hp hF (upperSource_smooth p hf) hr]
  change (∫ z in segment L, b z * g z) = (∫ z in segment L, (b z - m)*u z) +
    (∫ z in segment L, (b z - m)*(g z - u z))
  rw [← integral_add (hc.mul_continuousOn hu'.continuousOn isCompact_Icc)
    (hc.mul_continuousOn (show Continuous (fun z => g z - u z) from hg.sub hu').continuousOn isCompact_Icc)]
  have he' (z : ℝ) : (b z-m)*u z + (b z-m)*(g z-u z) = b z*g z-m*g z := by ring
  simp_rw [he']
  rw [integral_sub (hi.mul_continuousOn hg.continuousOn isCompact_Icc)
    (hg.integrableOn_Icc.const_mul m),integral_const_mul]
  rw [show (∫ z in segment L, g z) = 0 from upperSource_moment hL he p hf hj,mul_zero,sub_zero]

def lowerCost (α ε a A : ℝ) (j : ℕ) :=
  (2 * a^(α-2) + rankCost (α-1)*(2*ε)) * (binomialCost j * A)

theorem lowerCost_nonneg (s : Scales (α-1) R ε) (h₀ : 0 < a) (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ lowerCost α ε a A j := by
  have hc := rankCost_pos s.exponent
  have he := s.pos
  have hj := binomialCost_nonneg j
  unfold lowerCost
  positivity

theorem adjusted_action [IsProbabilityMeasure (density φ)] (s : Scales (α-1) R ε)
    (p : Bump ε φ) (hL : 10 < L) (h₀ : 0 < a) (hk : k ∈ Icc a R) (hρ : |ρ| ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F)
    (hr : Reflects F (upperSource φ f) ρ L) (hj : 0 < j)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (ha : ∀ i ≤ j, ∀ z ∈ Band.I ε, |iteratedDeriv i (fun x => φ x ^ 2) z| ≤ A)
    (hb : ∀ i < j, ∀ z ∈ Band.I ε, |iteratedDeriv i f z| ≤ B)
    (hx : ∀ z ∈ Band.I ε, |iteratedDeriv j f z| ≤ X)
    (hd : RowGap (density φ) α L k 2 (rankCost (α-1)) v M) :
    ∀ᵐ t ∂density φ, |iteratedDeriv j (foldedAction α L k F) t| ≤
        (periodicU (density φ) (α-1) L t - v) * X + lowerCost α ε a A j * B := by
  have hα : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hk' := h₀.trans_le hk.1
  have hs : |ρ*(-1)^j| ≤ 1 := by simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one] using hρ
  have ht := principal_cost s p hL ⟨hk',hk.2⟩ hs hX hx hd
  let g := crossJet (fun z => φ z^2) f j
  have hc : Continuous g := (smooth_jet (upperSource_smooth p hf) j).continuous.sub
    ((p.smooth.continuous.pow 2).mul (smooth_jet hf j).continuous)
  have hg (z : ℝ) (hz : z ∉ Band.I ε) : g z = 0 := by
    change iteratedDeriv j (upperSource φ f) z - φ z ^ 2 * iteratedDeriv j f z = 0
    rw [upperSource_jet_zero p f j hz,upper_support p hz]
    ring
  have hh := remainder_cost s hL h₀ hk.1 hs (rankCost_pos s.exponent).le
    (mul_nonneg (mul_nonneg (binomialCost_nonneg j) hA) hB) hc hg
    (source_remainder p hf hA hB ha hb)
  filter_upwards [ht] with t ht'
  rw [shifted_action hα hu hL hk' s.thin p hf hp hF hr hj (rankCost (α-1))]
  exact (abs_add_le _ _).trans (add_le_add ht' ((hh t).trans_eq (by unfold lowerCost; ring)))

end GsqgSingular.Riesz
