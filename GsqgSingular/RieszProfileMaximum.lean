/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszProfileEquation

@[expose] public section

/-!
# A maximum principle for each derivative of the periodic graph
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Scales Bump density)

variable {α R ε L a k ρ μ A H X Y B v M : ℝ} {φ f g F : ℝ → ℝ} {j : ℕ}

def stepCost (α ε a A H : ℝ) (j : ℕ) :=
  lowerCost α ε a A j + binomialCost j * H

theorem stepCost_nonneg (s : Scales (α-1) R ε) (h₀ : 0 < a) (hA : 0 ≤ A)
    (hH : 0 ≤ H) (j : ℕ) : 0 ≤ stepCost α ε a A H j :=
  add_nonneg (lowerCost_nonneg s h₀ hA j) (mul_nonneg (binomialCost_nonneg j) hH)

theorem LocalAction.maximum [IsProbabilityMeasure (density φ)]
    (h : LocalAction φ α L k μ F f g)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (hL : 10 < L) (h₀ : 0 < a) (hk : k ∈ Icc a R)
    (hρ : |ρ| ≤ 1) (hU : ContDiff ℝ ∞ (shear φ α L))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F)
    (hr : Reflects F (upperSource φ f) ρ L) (hj : 0 < j)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (ha : ∀ i ≤ j, ∀ z ∈ Band.I ε, |iteratedDeriv i (fun x => φ x ^ 2) z| ≤ A)
    (hu : ∀ i ≤ j, ∀ z ∈ Band.I ε, |iteratedDeriv i (shear φ α L) z| ≤ H)
    (hb : ∀ i < j, ∀ z ∈ Band.I ε, |iteratedDeriv i f z| ≤ B)
    (hx : ∀ z ∈ Band.I ε, |iteratedDeriv j f z| ≤ X)
    (hy : ∀ z ∈ Band.I ε, |iteratedDeriv j g z| ≤ Y)
    (hd : RowGap (density φ) α L k 2 (rankCost (α-1)) v M)
    {t : ℝ} (ht : t ∈ Band.I ε) (he : |iteratedDeriv j f t| = X) :
    v * X ≤ stepCost α ε a A H j * B + |μ| * Y := by
  have hX : 0 ≤ X := he ▸ abs_nonneg _
  have hh := adjusted_action s p hL h₀ hk hρ hf hp hF hr hj hA hB hX ha hb hx hd
  refine strip_maximum s p (smooth_jet hf j).continuous hU.continuous ht he ?_
  filter_upwards [hh,h.derivative hU hf hg j,p.profile.strip] with z h₁ h₂ hz
  have h₃ := crossJet_le hU hf hH hB (fun i hi => hu i hi z hz) (fun i hi => hb i hi z hz)
  have h₄ : |μ*iteratedDeriv j g z| ≤ |μ| * Y := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy z hz) (abs_nonneg _)
  have h₅ : shear φ α L z * iteratedDeriv j f z =
      iteratedDeriv j (foldedAction α L k F) z - μ*iteratedDeriv j g z -
        crossJet (shear φ α L) f j z := by rw [h₂]; ring
  rw [h₅]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₄)) h₃).trans_eq ?_)
  unfold stepCost shear
  ring

def coupledPrice (v m : ℝ) := 4*m/v + (m+4*m/v)/v

theorem coupledPrice_nonneg {m : ℝ} (hv : 0 < v) (hm : 0 ≤ m) : 0 ≤ coupledPrice v m := by
  unfold coupledPrice
  positivity

theorem derivative_couple {m : ℝ} (hv : 0 < v) (hm : 0 ≤ m)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hs : 2*μ ≤ v) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h₁ : v*X ≤ m + μ*Y) (h₂ : v*Y ≤ μ*m + μ*X) :
    X ≤ coupledPrice v m ∧ Y ≤ μ*coupledPrice v m := by
  have hx : X ≤ 4*m/v := by
    rw [le_div_iff₀ hv]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hs hX,mul_le_mul_of_nonneg_right hs hY,
      mul_le_of_le_one_left hm hμ',mul_nonneg hv.le hY]
  have hy : Y ≤ μ*((m+4*m/v)/v) := by
    rw [← mul_div_assoc,le_div_iff₀ hv]
    linarith only [h₂,mul_le_mul_of_nonneg_left hx hμ.le]
  unfold coupledPrice
  exact ⟨hx.trans (le_add_of_nonneg_right (by positivity)),
    hy.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hμ.le)⟩

theorem strip_extremum (hε : 0 < ε) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ∃ t ∈ Band.I ε, ∀ z ∈ Band.I ε, |iteratedDeriv j f z| ≤ |iteratedDeriv j f t| := by
  have hi : (Band.I ε).Nonempty := ⟨1,⟨by linarith,by linarith⟩⟩
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMaxOn hi (smooth_jet hf j).continuous.abs.continuousOn
  exact ⟨t,ht,fun _ hz => ht' hz⟩

end GsqgSingular.Riesz
