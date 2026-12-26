/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSource
public import GsqgSingular.LateGraphCompare

@[expose] public section

/-!
# Source norm of the extraction error

After the conversion to the source norm the error still beats every
fixed power of Q. The bound is uniform in the observation, including
the energy projection used by the linear selection.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Real Horizontal Horizontal.Capped
open LateGraph (Moving Observation)
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

theorem source_room (m n : ℕ) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving,
      P.r₀ = start l → P.D ≤ q l^n →
      P.yCost m * (2 * epsilon l^3) ≤ η * q l ^ A := by
  filter_upwards [epsilon_small hη (↑(n+3:ℕ)) A,
    edge_bounds zero_lt_one (by norm_num : (1:ℝ) < 3/2),
    tendsto_q.eventually_ge_atTop 4,
    tendsto_q.eventually_ge_atTop (√2 + ((m:ℝ)+1))] with l he hs hq hc
  rw [Real.rpow_natCast] at he
  intro P hr hd
  have h₁ := q_ge_one l
  have h₂ : P.r₀⁻¹ ≤ q l := by
    rw [← one_div,div_le_iff₀ P.rpos,hr]
    exact hs.2.2.2.1
  have hu : P.yCost m ≤ q l^(n+2) + q l^(n+2) := by
    refine add_le_add ?_ (hd.trans (pow_le_pow_right₀ h₁ (by omega)))
    refine (mul_le_mul h₂ hc (by positivity) (q_pos l).le).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ h₁ (by omega)
  have hcost : P.yCost m * 2 ≤ q l^(n+3) := by
    calc
      _ ≤ (q l^(n+2) + q l^(n+2)) * 2 := mul_le_mul_of_nonneg_right hu (by norm_num)
      _ = 4 * q l^(n+2) := by ring
      _ ≤ q l * q l^(n+2) := mul_le_mul_of_nonneg_right hq (pow_nonneg (q_pos l).le _)
      _ = _ := (pow_succ' _ _).symm
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hcost (pow_nonneg (epsilon_pos l).le _)).trans he

theorem source_price (m n : ℕ) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.r₀ = start l → P.D ≤ q l^n →
      ∀ {E : Set ℝ} [CompactSpace E] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
        {G : Grid} {K : ℝ} (O : Observation E m X) (U : P.Paths G K E m),
      ‖U‖ ≤ 2 * epsilon l^3 → P.Y O U ≤ η * q l ^ A := by
  filter_upwards [source_room m n A hη] with l h
  intro P hr hd E _ X _ _ G K O U hu
  exact (P.Y_upper O U).trans ((mul_le_mul_of_nonneg_left hu (P.yCost_pos m).le).trans
    (h P hr hd))

end GsqgSingular.PacketBudget
