/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSource
public import GsqgSingular.PacketBudgetPolynomial
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# Scale test for the cutoff commutator on the two clocks

On the earlier interval the input mass may grow like a fixed power
of Q. On the later interval it is bounded independently of L. The
unshifted kernel factor may grow like a fixed power of Q in either
case. One scale suffices for all these comparisons.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Real Filter StripTimes

theorem commutator_threshold {α c P : ℝ} (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hP : 0 < P) (m : ℕ) (A M₀ : ℝ) :
    ∀ᶠ l : ℝ in atTop, 1 ≤ radius α 20 l ∧ 1 ≤ radius α 30 l ∧
      ∀ W M R : ℝ, 0 ≤ W → 0 ≤ M →
      ((W ≤ edge c l ∧ M ≤ q l ^ P) ∨ (W ≤ start l ∧ M ≤ M₀)) →
      R ≤ q l ^ A →
      W * M ≤ 1/8 ∧
      radius α 20 l / radius α 30 l * (R * 2^m * M * markedMoment m) ≤ epsilon l^3 := by
  have hp := zero_lt_one.trans ha
  filter_upwards [radius_large hp hu (by norm_num : (1:ℝ) ≤ 20) zero_lt_one 0,
    radius_large hp hu (by norm_num : (1:ℝ) ≤ 30) zero_lt_one 0,
    edge_bounds hc (by linarith : c < (2*c+2)/2),
    epsilon_small (by norm_num : (0:ℝ) < 1/8) P 0,
    tendsto_next.eventually (power_small M₀ (by norm_num : (-78:ℝ) < 0)
      (by norm_num : (0:ℝ)<1/8)),
    tendsto_q.eventually ((tendsto_rpow_atTop hP).eventually_ge_atTop M₀),
    tendsto_q.eventually_ge_atTop (2^m * markedMoment m),
    remote_small ha hu (A+P+1)] with l hd hΔ he hI hJ hm hq hr
  rw [Real.rpow_zero,one_mul] at hd hΔ
  rw [Real.rpow_zero,mul_one] at hI hJ
  refine ⟨hd,hΔ,?_⟩
  intro W M R hW hM hWM hR
  have hq₀ := q_pos l
  have hMP : M ≤ q l^P := hWM.elim (fun h => h.2) (fun h => h.2.trans hm)
  constructor
  · rcases hWM with ⟨hw,hM'⟩|⟨hw,hM'⟩
    · refine (mul_le_mul (hw.trans he.2.2.2.2.1) hM' hM
        (pow_nonneg (epsilon_pos l).le _)).trans ?_
      rwa [mul_comm]
    · refine (mul_le_mul hw hM' hM (hW.trans hw)).trans ?_
      rw [mul_comm]
      exact hJ
  · have hd₀ := radius_pos α 20 l
    have hΔ₀ := radius_pos α 30 l
    have hk := marked_nonneg m
    have hR₀ := (Real.rpow_pos_of_pos hq₀ A).le
    have h₂ : R * 2^m * M * markedMoment m ≤ q l ^ (A+P+1) := by
      rw [Real.rpow_add hq₀,Real.rpow_add hq₀,Real.rpow_one]
      refine (le_of_eq (by ring : R * 2^m * M * markedMoment m =
        (R*M) * (2^m * markedMoment m))).trans ?_
      exact mul_le_mul (mul_le_mul hR hMP hM hR₀) hq (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left h₂ (div_pos hd₀ hΔ₀).le).trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_pos_of_pos hd₀ (-(α-1))).le)
      (Real.rpow_pos_of_pos hq₀ _).le).trans hr

theorem commutator_scales {α c P : ℝ} (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hP : 0 < P) (m : ℕ) (A M₀ : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let l := Scales.L b i
      1 ≤ radius α 20 l ∧ 1 ≤ radius α 30 l ∧
      ∀ W M R : ℝ, 0 ≤ W → 0 ≤ M →
      ((W ≤ edge c l ∧ M ≤ q l ^ P) ∨ (W ≤ start l ∧ M ≤ M₀)) →
      R ≤ q l ^ A →
      W * M ≤ 1/8 ∧
      radius α 20 l / radius α 30 l * (R * 2^m * M * markedMoment m) ≤ epsilon l^3 :=
  Scales.eventually_all_L (commutator_threshold ha hu hc hP m A M₀)

end GsqgSingular.PacketBudget
