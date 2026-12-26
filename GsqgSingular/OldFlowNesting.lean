/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowCost

@[expose] public section

/-!
# One initial radius for a whole tail of younger strips

The next support has radial size bounded by twice the length of the
moving test square. Its tail lies in the same ball independently of the
final cutoff. The two bounds use exactly the costs used for trajectories.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter Real Scales
set_option maxRecDepth 4096

def initialRadius (α b : ℝ) (i : ℕ) :=
  2*bareRadius α (L b i) (Q b (i+1))*w b i

variable {α b γ : ℝ}

theorem bare_ge_one (ha : 0 ≤ α) (b : ℝ) (i : ℕ) :
    1 ≤ bareRadius α (L b i) (Q b (i+1)) :=
  one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by positivity))
    (one_le_pow₀ (one_le_Q _ _))

theorem eventually_small_radius (α : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      2*bareRadius α (L b i) (Q b (i+1))*separation (L b i) ≤ 1 := by
  filter_upwards [eventually_start_budget α,eventually_margins 0 0,eventually_gt_atTop 0]
    with b hr hm hb
  intro i
  have hm' := (hm i).late_charge (L_pos _ _).le (one_le_Q _ _)
  have hs : 0 < separation (L b i) := exp_pos _
  have ht : 0 < target (L b i) := exp_pos _
  have hp := (L_pos b i).le
  have h₁ : ((L b i)⁻¹)^38 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hp) (inv_le_one_of_one_le₀ (one_lt_L hb i).le)
  linarith only [mul_le_mul_of_nonneg_right (hr i) hs.le,hm',ht,h₁]

theorem eventually_nested (ha : 0 ≤ α) :
    ∀ᶠ b : ℝ in atTop, Antitone (initialRadius α b) := by
  filter_upwards [eventually_small_radius α,eventually_separation] with b hr hs
  apply antitone_nat_of_succ_le
  intro i
  have h := (div_le_iff₀ (w_pos b i)).mp (hs i)
  have hp := w_pos b i
  have h₁ := mul_le_mul_of_nonneg_right (hr (i+1)) hp.le
  have h₂ := mul_le_mul_of_nonneg_left h (zero_le_one.trans (bare_ge_one ha b (i+1)))
  have h₃ := mul_le_mul_of_nonneg_right (bare_ge_one ha b i) hp.le
  unfold initialRadius
  linarith only [h₁,h₂,h₃,hp]

theorem Range.first_vertical {l K p q T : ℝ} (h : Range K l p q T) :
    (l⁻¹)^37 ≤ 1/8 := by
  have hl : 0 < l := by linarith only [h.large]
  have hi := (inv_le_iff_one_le_mul₀ hl).mpr (show 1 ≤ (1/8)*l by linarith only [h.large])
  have hp := inv_pos.mpr hl
  exact (pow_le_of_le_one hp.le (hi.trans (by norm_num)) (by decide : 37 ≠ 0)).trans hi

end GsqgSingular.OldFlow
end
