/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldRows
public import GsqgSingular.RecoveryEnergyPhysical
public import GsqgSingular.CausalObservedClose
public import GsqgSingular.EarlyKernelBounds

@[expose] public section

/-!
# Row-independent elementary constants for comparison
-/

noncomputable section
open Set Filter
namespace GsqgSingular.BareTangent

open Scales FrameChain LayerScale
open RecoveryEnergy (span)

variable {α : ℝ}

theorem eventually_comparison_budget (ha : 1 < α) (hu : α < 2) (C floor K : ℝ) :
    ∀ᶠ b : ℝ in atTop,
      (∀ j, Q b (j+1) + 1/4 ≤ GlobalEnergy.testRadius α b j) ∧
      (∀ j, K ≤ Q b (j+1)) ∧
      (∀ j m : ℕ, 1 ≤ m → EarlyKernel.cost α ≤ Real.exp (Q b (j+1)^m)) ∧
      ∀ {first c S : ℝ} {n : ℕ} {y : ℕ → Stage b}, 0 < first → first ≤ 1 →
        L b 0 ^ (-floor) ≤ first^α → Growth b c C n (lengths y) → S ≤ T b →
        ∀ i, i+1 ≤ n → ∀ s ∈ Icc 0 S, ∀ j < i+1,
          span y first s (i+1) ≤ span y first s j / 4 := by
  filter_upwards [OldField.eventually_room ha hu 1, OldField.eventually_Q K,
    OldField.eventually_Q (EarlyKernel.cost α), RecoveryEnergy.eventual_width_separation C floor]
    with b hr hK hcost hw
  refine ⟨?_, fun j => hK (j+1), ?_, ?_⟩
  · intro j
    have h := (hr 1).1 (j+1)
    rw [OldField.reach, pow_one] at h
    exact h
  · intro j m hm
    have hp : Q b (j+1) ≤ Q b (j+1)^m := by
      simpa only [pow_one] using pow_le_pow_right₀ (one_le_Q b (j+1)) hm
    exact (hcost (j+1)).trans (hp.trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)))
  · intro first c S n y hf hf' hfloor hg hs i hi s ht
    exact hw (Causal.Observed.first_width ha hf hf' hfloor) hg
      (Icc_subset_Icc_right hs ht) (i+1) hi

end GsqgSingular.BareTangent
