/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetGraph

@[expose] public section

/-!
# Error margins in the central velocity gradient

The scalar controls start from the Taylor formula on the plateau.
The threshold alone has to absorb the vanishing terms.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

def coreRemainder (α l : ℝ) :=
  epsilon l^2 + radius α 20 l ^ (-(1+α))

theorem matrix_small {α G : ℝ} (ha : 1 < α) (hu : α < 2) (hG : 0 < G) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, G * coreRemainder α l ≤ q l ^ (-A) := by
  have hα := zero_lt_one.trans ha
  have hη : 0 < 1/(2*G) := by positivity
  filter_upwards [tendsto_next.eventually_gt_atTop 0,eps_small hη A,
    radius_large hα hu (by norm_num : (1:ℝ) ≤ 20) hη A,
    radius_large hα hu (by norm_num : (1:ℝ) ≤ 20) zero_lt_one 0]
    with l hp he hd hr
  have hq := q_pos l
  have hrp := radius_pos α 20 l
  have hε := epsilon_pos l
  have he' : epsilon l ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_pos_of_pos hp _).le)
  rw [Real.rpow_zero,one_mul] at hr
  have hs : q l ^ A * epsilon l ^ 2 ≤ 1/(2*G) := by
    rw [sq,← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) he').trans he
  have ht : q l ^ A * radius α 20 l ^ (-(1+α)) ≤ 1/(2*G) := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
      (show -(1+α) ≤ -1 by linarith)) (Real.rpow_pos_of_pos hq A).le).trans ?_
    rw [Real.rpow_neg_one,← div_eq_mul_inv,div_le_iff₀ hrp]
    exact hd
  rw [coreRemainder,Real.rpow_neg hq.le,← one_div,le_div_iff₀ (by positivity)]
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*G)).mp hs,
    (le_div_iff₀ (by positivity : 0 < 2*G)).mp ht]

theorem matrix_margins {α c G : ℝ} (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hG : 0 < G) :
    ∀ᶠ l : ℝ in atTop,
      G * coreRemainder α l ≤ nextScale l^(-400:ℝ) ∧
      G * start l + nextScale l^(-400:ℝ) ≤ c/2 ∧
      G * (nextScale l^(-75:ℝ) + start l) ≤ c/2 := by
  have hq : 0 < c/4 := by positivity
  filter_upwards [matrix_small ha hu hG 1,neg_power_small zero_lt_one zero_lt_one zero_lt_one 400,
    tendsto_next.eventually (power_small G (by norm_num : (-75:ℝ) < 0) hq),
    tendsto_next.eventually (power_small G (by norm_num : (-78:ℝ) < 0) hq),
    tendsto_next.eventually (power_small 1 (by norm_num : (-400:ℝ) < 0) hq)]
    with l h₁ h₂ h₃ h₄ h₅
  rw [one_mul,one_mul] at h₂
  rw [Real.rpow_zero,mul_one] at h₃ h₄ h₅
  refine ⟨h₁.trans h₂,?_⟩
  unfold start
  constructor <;> linarith only [h₃,h₄,h₅]

/-- The lower-left entry retains a positive coefficient of r with
an explicit additive error for arbitrarily small r. -/
theorem matrix_elements {α c C G : ℝ} (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hG : 0 < G) (hC : c ≤ C) :
    ∀ᶠ l : ℝ in atTop, ∀ r β₀ β₁ a₁₁ a₁₂ a₂₁ : ℝ,
      0 ≤ r → r ≤ start l → c ≤ β₀ → β₀ ≤ C → c ≤ β₁ → β₁ ≤ C →
      |a₁₁| + |a₁₂-β₀| ≤ G * (r + coreRemainder α l) →
      |a₂₁-β₁*r| ≤ G * (nextScale l^(-75:ℝ)*r + epsilon l^2 + r^2) →
      c/2 ≤ a₁₂ ∧ a₁₂ ≤ 2*C ∧
      |a₁₁| ≤ G*r + nextScale l^(-400:ℝ) ∧
      c/2*r - nextScale l^(-400:ℝ) ≤ a₂₁ ∧ a₂₁ ≤ 2*C*r + nextScale l^(-400:ℝ) := by
  filter_upwards [matrix_margins ha hu hc hG]
    with l h r β₀ β₁ a₁₁ a₁₂ a₂₁ hr hs h₀ H₀ h₁ H₁ he hf
  obtain ⟨hv,hm,hn⟩ := h
  have hv' : G * epsilon l^2 ≤ nextScale l^(-400:ℝ) :=
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_pos_of_pos (radius_pos α 20 l) (-(1+α))).le) hG.le).trans hv
  have hx : |a₁₁| + |a₁₂-β₀| ≤ c/2 := by
    linarith only [he,hv,hm,mul_le_mul_of_nonneg_left hs hG.le]
  have hy : |a₂₁-β₁*r| ≤ c/2*r + nextScale l^(-400:ℝ) := by
    linarith only [hf,hv',mul_le_mul_of_nonneg_right hn hr,
      mul_le_mul_of_nonneg_left hs (mul_nonneg hG.le hr)]
  have hx' := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg a₁₁)).trans hx)
  have hy' := abs_le.mp hy
  refine ⟨by linarith only [hx'.1,h₀],by linarith only [hx'.2,H₀,hC,hc],
    by linarith only [he,hv,abs_nonneg (a₁₂-β₀)],?_,?_⟩
  · linarith only [hy'.1,mul_le_mul_of_nonneg_right h₁ hr]
  · linarith only [hy'.2,mul_le_mul_of_nonneg_right H₁ hr,
      mul_le_mul_of_nonneg_right hC hr,mul_nonneg hc.le hr]
end GsqgSingular.PacketBudget
