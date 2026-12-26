/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetGevrey

@[expose] public section

/-!
# Weighted coefficient sums of a compact packet cutoff

These estimates start from the compact Gevrey bump coefficient
bound, not from analyticity of the cutoff. The variable t is Δ|k|,
the mesh is h = Δ/B, and M is the plateau half-width divided by Δ.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

def multiplier (b : ℕ) (K ρ k : ℝ) :=
  (1+|k|)^b * exp (ρ * min |k| K)

theorem capped_subadditive {K : ℝ} (hK : 0 ≤ K) (x y : ℝ) :
    min |x+y| K ≤ min |x| K + min |y| K := by
  rcases le_total |x| K with hx|hx
  · rw [min_eq_left hx]
    rcases le_total |y| K with hy|hy
    · rw [min_eq_left hy]
      exact (min_le_left _ _).trans (abs_add_le _ _)
    · rw [min_eq_right hy]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
  · rw [min_eq_right hx]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min (abs_nonneg _) hK))

theorem multiplier_submultiplicative {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (b : ℕ) (x y : ℝ) :
    multiplier b K ρ (x+y) ≤ multiplier b K ρ x * multiplier b K ρ y := by
  have h₀ : 1+|x+y| ≤ (1+|x|)*(1+|y|) := by
    linarith only [abs_add_le x y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have h₁ := mul_le_mul_of_nonneg_left (capped_subadditive hK x y) hρ
  rw [mul_add] at h₁
  unfold multiplier
  rw [mul_mul_mul_comm ((1+|x|)^b),← mul_pow,← Real.exp_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₀ _) (Real.exp_le_exp.mpr h₁)
    (by positivity) (by positivity)

theorem capped_cost {K ρ c Δ t : ℝ} (b : ℕ) (ht : 0 ≤ t) (hΔ : 1 ≤ Δ)
    (_hc : 0 < c) (h : ∀ k : ℝ, ρ * min |k| K ≤ c/2 * √(Δ*|k|)) :
    multiplier b K ρ (t/Δ) * exp (-c*√t) ≤ (1+t)^b * exp (-(c/2)*√t) := by
  have hp := zero_lt_one.trans_le hΔ
  have hk := div_nonneg ht hp.le
  have hz := h (t/Δ)
  rw [abs_of_nonneg hk,mul_div_cancel₀ _ hp.ne'] at hz
  rw [multiplier,abs_of_nonneg hk,mul_assoc,← Real.exp_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (div_le_self ht hΔ)) _) (Real.exp_le_exp.mpr (by linarith only [hz]))
    (by positivity) (by positivity)

def cutoffRay (b : ℕ) (K ρ c Δ M h : ℝ) (n : ℕ) :=
  h * plateau M (n*h) *
    (multiplier b K ρ (n*h/Δ) * exp (-c*√(n*h)))

theorem cutoffRay_nonneg {M h : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h)
    (b : ℕ) (K ρ c Δ : ℝ) (n : ℕ) : 0 ≤ cutoffRay b K ρ c Δ M h n :=
  mul_nonneg (mul_nonneg hh (plateau_nonneg hM (by positivity)))
    (by unfold multiplier; positivity)

theorem cutoff_sum {M h K ρ c Δ : ℝ} (b : ℕ)
    (hh : 0 < h) (hx : h ≤ M⁻¹) (hu : 2 ≤ M) (hc : 0 < c) (hΔ : 1 ≤ Δ)
    (hcap : ∀ k : ℝ, ρ * min |k| K ≤ c/2 * √(Δ*|k|)) :
    Summable (cutoffRay b K ρ c Δ M h) ∧
      ∑' n, cutoffRay b K ρ c Δ M h n ≤ 8 * momentCost b (c/2) * log M := by
  have hM : 0 ≤ M := by linarith
  refine plateau_sum b hh hx hu (by positivity)
    (cutoffRay_nonneg hM hh.le _ _ _ _ _) ?_
  intro n
  exact mul_le_mul_of_nonneg_left (capped_cost b (by positivity) hΔ hc hcap)
    (mul_nonneg hh.le (plateau_nonneg hM (by positivity)))

theorem derivative_plateau (M : ℝ) {t : ℝ} (ht : 0 ≤ t) : t * plateau M t ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl|hp
  · simp
  · rw [plateau,ite_eq_right hp.ne']
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ht).trans_eq (mul_inv_cancel₀ hp.ne')

theorem cutoff_derivative {M h K ρ c Δ : ℝ} (b : ℕ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hu : 0 ≤ M) (hc : 0 < c) (hΔ : 1 ≤ Δ)
    (hcap : ∀ k : ℝ, ρ * min |k| K ≤ c/2 * √(Δ*|k|)) :
    Summable (fun n : ℕ => n*h/Δ * cutoffRay b K ρ c Δ M h n) ∧
      ∑' n : ℕ, n*h/Δ * cutoffRay b K ρ c Δ M h n ≤ (momentCost b (c/2)*2)/Δ := by
  have hp := zero_lt_one.trans_le hΔ
  obtain ⟨hs,hv⟩ := gevrey_sum hh hh₁ (by positivity : (0:ℝ)<c/2) b
  have hm (n : ℕ) : n*h/Δ * cutoffRay b K ρ c Δ M h n ≤
      Δ⁻¹ * (h * ((1+n*h)^b * exp (-(c/2)*√(n*h)))) := by
    have ht : 0 ≤ n*h := by positivity
    have h₁ := derivative_plateau M ht
    have h₂ := capped_cost b ht hΔ hc hcap
    rw [cutoffRay]
    calc
      _ = Δ⁻¹ * (h * ((n*h * plateau M (n*h)) *
          (multiplier b K ρ (n*h/Δ) * exp (-c*√(n*h))))) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hh.le
        exact (mul_le_of_le_one_left (by unfold multiplier; positivity) h₁).trans h₂
  have hn (n : ℕ) : 0 ≤ n*h/Δ * cutoffRay b K ρ c Δ M h n :=
    mul_nonneg (by positivity) (cutoffRay_nonneg hu hh.le _ _ _ _ _ _)
  have hw := hs.mul_left Δ⁻¹
  have ht := Summable.of_nonneg_of_le hn hm hw
  refine ⟨ht,(ht.tsum_le_tsum hm hw).trans ?_⟩
  rw [tsum_mul_left,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hv hp.le

theorem high_gevrey {t Δ c : ℝ} (hΔ : 1 ≤ Δ) (hc : 0 < c) (ht : 1/4 ≤ t/Δ) :
    1/4 ≤ t ∧ exp (-(c/2)*√t) ≤ exp (-(c/8)*√Δ) * exp (-(c/4)*√t) := by
  rw [le_div_iff₀ (by linarith : 0 < Δ)] at ht
  have h₀ : 1/4 ≤ t := by linarith
  have hs : √Δ ≤ 2*√t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  rw [← Real.exp_add,Real.exp_le_exp]
  exact ⟨h₀,by linarith only [mul_le_mul_of_nonneg_left hs hc.le]⟩

def highCutoff (b : ℕ) (K ρ c Δ M h : ℝ) (n : ℕ) :=
  if 1/4 ≤ n*h/Δ then cutoffRay b K ρ c Δ M h n else 0

theorem cutoff_high {M h K ρ c Δ : ℝ} (b : ℕ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hu : 0 ≤ M) (hc : 0 < c) (hΔ : 1 ≤ Δ)
    (hcap : ∀ k : ℝ, ρ * min |k| K ≤ c/2 * √(Δ*|k|)) :
    Summable (highCutoff b K ρ c Δ M h) ∧
      ∑' n, highCutoff b K ρ c Δ M h n ≤
        8*momentCost b (c/4)*exp (-(c/8)*√Δ) := by
  obtain ⟨hs,hv⟩ := gevrey_sum hh hh₁ (by positivity : (0:ℝ)<c/4) b
  let W := 4*exp (-(c/8)*√Δ)
  have hW : 0 ≤ W := by unfold W; positivity
  have hm (n : ℕ) : highCutoff b K ρ c Δ M h n ≤
      W * (h * ((1+n*h)^b * exp (-(c/4)*√(n*h)))) := by
    unfold highCutoff
    split
    · rename_i ht
      obtain ⟨h₀,he⟩ := high_gevrey hΔ hc ht
      have h₁ : 0 < n*h := by linarith
      have h₂ : plateau M (n*h) ≤ 4 := by
        rw [plateau,ite_eq_right h₁.ne']
        exact (min_le_right _ _).trans (by rw [← one_div, div_le_iff₀ h₁]; linarith)
      have h₃ := capped_cost b h₁.le hΔ hc hcap
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hh.le)
        (h₃.trans (mul_le_mul_of_nonneg_left he (by positivity)))
        (by unfold multiplier; positivity) (by positivity)).trans_eq ?_
      unfold W
      ring
    · positivity
  have hn (n : ℕ) : 0 ≤ highCutoff b K ρ c Δ M h n := by
    unfold highCutoff
    split
    · exact cutoffRay_nonneg hu hh.le _ _ _ _ _ _
    · exact le_rfl
  have hw := hs.mul_left W
  have ht := Summable.of_nonneg_of_le hn hm hw
  refine ⟨ht,(ht.tsum_le_tsum hm hw).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hv hW).trans_eq (by unfold W; ring)
end GsqgSingular.PacketBudget
