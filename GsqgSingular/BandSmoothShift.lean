/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothJetInverse

@[expose] public section

/-!
# Pointwise inverse bounds at the first and higher signed frequencies

The first harmonic uses the two-dimensional hyperbolic subspace.
The estimate for higher harmonics holds at every nonnegative shift, including zero.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace GsqgSingular.Band
open Hyperplane

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {ε q R l μ j ζ C : ℝ}

theorem signed_shift_of_pair (s : Scales q R ε) (p : Profile ε ν)
    (hζ : 0 ≤ ζ) (hC : 0 ≤ C)
    (he : ∀ t : ℝ, |t| = ζ → ∀ X : Graph ν,
      ‖X‖ ≤ C * ‖shift (atFrequency s p (l*|j|) 0) t X‖) :
    ShiftBound (graphOperator s p (l*j) 0) ζ C := by
  have hH : Hyperplane.Symmetric (diagonal s p (l*|j|) 0) :=
    block_symmetric (formOp_symmetric s p _ _ _) (formOp_symmetric s p _ _ _)
  have h (t : ℝ) (ht : |t| = ζ) :
      ShiftBound (atFrequency s p (l*|j|) 0) t C :=
    shift_inverse (J := pairRotation _) (κ := l*|j|) (ζ := t) hH hC
      (he t ht) (he (-t) ((abs_neg t).trans ht))
  rcases le_total 0 j with hj|hj
  · have hh := (h ζ (abs_of_nonneg hζ)).graph s p hC
    rwa [abs_of_nonneg hj] at hh
  have hh := ((h (-ζ) ((abs_neg ζ).trans (abs_of_nonneg hζ))).graph s p hC).neg
  rwa [← graphOperator_neg,abs_of_nonpos hj,mul_neg,neg_neg,neg_neg] at hh

def shiftCost (j ζ : ℝ) :=
  if |j| = 1 then (1+ζ)/ζ^2 else (ζ+|j|)⁻¹

theorem shiftCost_nonneg (j : ℝ) (hζ : 0 ≤ ζ) : 0 ≤ shiftCost j ζ := by
  unfold shiftCost
  split <;> positivity

theorem tuned_shift (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l j ζ : ℝ} {x y : Space ν}, Tuned ν q R μ l →
      ⟪e ν,x⟫ = 1 → Mode ν q l 0 μ x y → 0 ≤ ζ →
      (|j| = 1 ∧ 2 * (l*μ) ≤ ζ) ∨ 2 ≤ |j| →
      ShiftBound (graphOperator s p (l*j) 0) ζ (C * shiftCost j ζ) := by
  obtain ⟨A,hA,ha⟩ := fundamental_shift s p
  obtain ⟨D,hD,hd⟩ := high_shift s p
  refine ⟨max A D,lt_max_of_lt_left hA,?_⟩
  intro μ l j ζ x y v hx hm hζ hj
  have hC := hA.le.trans (le_max_left A D)
  refine signed_shift_of_pair s p hζ (mul_nonneg hC (shiftCost_nonneg _ hζ)) ?_
  intro t ht X
  have hl := v.pos s p
  have hμ := v.small.1
  rcases hj with ⟨hj,hs⟩|hj
  · have hz : 0 < ζ := (by positivity : 0 < 2 * (l*μ)).trans_le hs
    have h₁ := ha v hx hm (hs.trans_eq ht.symm) X
    rw [← sq_abs t,ht] at h₁
    rw [shiftCost,ite_eq_left hj,hj,mul_one,← mul_div_assoc,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < ζ^2),mul_comm ‖X‖]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg _))
  have hj' : |j| ≠ 1 := by linarith
  have h₁ := hd v hj t X
  rw [ht] at h₁
  rw [shiftCost,ite_eq_right hj',← div_eq_mul_inv,div_mul_eq_mul_div,
    le_div_iff₀ (by linarith : 0 < ζ+|j|),mul_comm ‖X‖]
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem localCost_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hl : δ ≤ l)
    (hμ : 0 < μ) (hζ : 0 ≤ ζ) (hj : (|j| = 1 ∧ 2 * (l*μ) ≤ ζ) ∨ 2 ≤ |j|) :
    (ζ+|l*j|)⁻¹ ≤ δ⁻¹ * shiftCost j ζ := by
  have hl' := hδ.trans_le hl
  rw [abs_mul,abs_of_pos hl']
  rcases hj with ⟨hj,hs⟩|hj
  · have hz : 0 < ζ := (by positivity : 0 < 2 * (l*μ)).trans_le hs
    refine (inv_anti₀ hz (le_add_of_nonneg_right (by positivity))).trans ?_
    apply le_trans _ (le_mul_of_one_le_left (shiftCost_nonneg _ hζ)
      (one_le_inv₀ hδ |>.mpr hδ'))
    rw [shiftCost,ite_eq_left hj,le_div_iff₀ (by positivity : 0 < ζ^2),sq,
      inv_mul_cancel_left₀ hz.ne']
    exact le_add_of_nonneg_left zero_le_one
  have hj' : |j| ≠ 1 := by linarith
  rw [shiftCost,ite_eq_right hj',← mul_inv]
  apply inv_anti₀ (mul_pos hδ (by linarith))
  rw [mul_add]
  exact add_le_add (mul_le_of_le_one_left hζ hδ') (mul_le_mul_of_nonneg_right hl (abs_nonneg _))

variable {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem smooth_resolvent (s : Scales q R ε) (h : Bump ε φ) (m : ℕ) :
    ∃ C > 0, ∀ {μ l j ζ : ℝ} {x y : Space (density φ)}, Tuned (density φ) q R μ l →
      ⟪e (density φ),x⟫ = 1 → Mode (density φ) q l 0 μ x y → 0 ≤ ζ →
      (|j| = 1 ∧ 2 * (l*μ) ≤ ζ) ∨ 2 ≤ |j| →
      JetInverse ε φ q (l*j) ζ m (C * shiftCost j ζ) := by
  obtain ⟨A,hA,ha⟩ := jet_inverse_of_shift s h m
  obtain ⟨K,hK,hk⟩ := tuned_shift s h.profile
  let δ := min 1 (3/4*kc (density φ) q 0)
  have hδ : 0 < δ := lt_min zero_lt_one
    (mul_pos (by norm_num) (kc_pos s h.profile le_rfl (Bstar_pos s h.profile)))
  refine ⟨A*(K+δ⁻¹),by positivity,?_⟩
  intro μ l j ζ x y v hx hm hζ hj
  have hl : δ ≤ l := (min_le_right _ _).trans v.lower
  have hj' : 0 < |j| := by rcases hj with hj | hj <;> linarith
  have hn := mul_ne_zero (hδ.trans_le hl).ne' (abs_pos.mp hj')
  have hr := ha (l*j) ζ _ hn hζ (mul_nonneg hK.le (shiftCost_nonneg _ hζ))
    (hk v hx hm hζ hj)
  refine hr.weaken ?_
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (localCost_le hδ (min_le_left _ _) hl v.small.1 hζ hj)) hA.le

end GsqgSingular.Band
