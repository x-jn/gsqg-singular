/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCutoff
public import GsqgSingular.PacketBudgetLattice

@[expose] public section

/-!
# Cutoff bounds at every step on the chosen lattice
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

def stepSize (α H l : ℝ) := radius α 30 l / (cells H l : ℝ)

theorem stepSize_pos (α H l : ℝ) : 0 < stepSize α H l :=
  div_pos (radius_pos _ _ _) (cells_pos _ _)

theorem cell_step {α H C : ℝ} (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) :
    ∀ᶠ l : ℝ in atTop, 1 ≤ radius α 30 l ∧ ∀ i ≤ rounds (mass C l),
      stepSize α H l ≤ ((i:ℝ)+2)⁻¹ ∧ stepSize α H l ≤ 1 := by
  filter_upwards [room ha hu (by norm_num : (0:ℝ)<2) hC 0 0,
    radius_large (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ)≤30) zero_lt_one 0,
    cell_room hH zero_lt_one α,eventually_ge_atTop 0] with l hr hΔ hbox hl
  rw [Real.rpow_zero,one_mul] at hΔ
  refine ⟨hΔ,?_⟩
  intro i hi
  have hD : 1 ≤ width α l := Real.one_le_exp (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hR : radius α 40 l ≤ boxSize α l :=
    (Real.rpow_le_self_of_one_le hD (show 1-(α-1)/40 ≤ 1 by linarith)).trans
      (le_mul_of_one_le_right (width_pos α l).le
        (Real.one_le_rpow (q_ge_one l) (by norm_num : (0:ℝ)≤1000)))
  have hb := hbox 1 zero_lt_one (Real.one_le_exp (mul_nonneg (by linarith) hl))
  rw [one_mul,mul_one] at hb
  have hn := hr.2.2.1
  rw [show (2:ℝ)/2=1 by norm_num,one_mul] at hn
  have hi' : (i:ℝ)+2 ≤ (rounds (mass C l):ℝ)+4 := by
    linarith only [show (i:ℝ) ≤ (rounds (mass C l):ℝ) by exact_mod_cast hi]
  have hv : stepSize α H l ≤ ((i:ℝ)+2)⁻¹ := by
    rw [stepSize,← one_div,div_le_div_iff₀ (cells_pos H l) (by positivity),one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right hi' (radius_pos _ _ _).le).trans
      (hn.trans (hR.trans hb))
  exact ⟨hv,hv.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]))⟩

theorem cutoff_lattice {α H C c ρ : ℝ} (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : 0 < c) (hρ : 0 < ρ) :
    ∀ᶠ l : ℝ in atTop, ∀ (b i : ℕ), i ≤ rounds (mass C l) →
      let Δ := radius α 30 l
      let K := cap C l
      let M := (i:ℝ)+2
      let h := stepSize α H l
      let f := cutoffRay b K ρ c Δ M h
      let g := highCutoff b K ρ c Δ M h
      Summable f ∧ (∑' n, f n) ≤ 8 * momentCost b (c/2) * log M ∧
      Summable (fun n : ℕ => n*h/Δ * f n) ∧
        (∑' n : ℕ, n*h/Δ * f n) ≤ (momentCost b (c/2)*2)/Δ ∧
      Summable g ∧ (∑' n, g n) ≤ 8*momentCost b (c/4)*exp (-(c/8)*√Δ) := by
  filter_upwards [cell_step ha hu hH hC,
    cap_room (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ)≤30) hc hρ C]
    with l h hcap b i hi
  have hp := stepSize_pos α H l
  have hM : 2 ≤ (i:ℝ)+2 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₀ : 0 ≤ (i:ℝ)+2 := by positivity
  obtain ⟨h₁,h₂⟩ := h.2 i hi
  obtain ⟨hs,hv⟩ := cutoff_sum b hp h₁ hM hc h.1 hcap
  obtain ⟨ht,hw⟩ := cutoff_derivative b hp h₂ h₀ hc h.1 hcap
  exact ⟨hs,hv,ht,hw,cutoff_high b hp h₂ h₀ hc h.1 hcap⟩

/-- Normalization of the sampled bump, including the exceptional zero
frequency at which the plateau length is used. -/
theorem plateau_sample (n : ℕ) {B Δ : ℝ} (hB : 0 < B) (hΔ : 0 < Δ) (M : ℝ) :
    Δ/B * plateau M (n*(Δ/B)) =
      if n = 0 then B⁻¹*(M*Δ) else B⁻¹ * min (M*Δ) (n/B)⁻¹ := by
  by_cases hn : n = 0
  · simp [hn,plateau]; ring
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [ite_eq_right hn,plateau,ite_eq_right (by positivity),mul_min_of_nonneg _ _ (by positivity),
    mul_min_of_nonneg _ _ (by positivity)]
  congr 1 <;> field_simp
end GsqgSingular.PacketBudget
