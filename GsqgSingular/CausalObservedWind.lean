/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedTime
public import GsqgSingular.OldFieldSetup

@[expose] public section

/-!
# Smooth old velocities on the prefix

Oddness and the pointwise trace condition hold for every trial, even
with the slower clock. Joint smoothness is only used after restricting
to a physical prefix.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.Causal.Observed

open FiniteHistory Scales
variable {α b c C t T S B first : ℝ} {Ω : ℕ → Schauder.Window} {n : ℕ}

section
variable {lo hi : ℕ → ℝ}

theorem centered_even (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (hT : 0 < T) (n : ℕ)
    (x : Schauder.Trials Ω lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) (z : Point) :
    centered ha hu B hT n x i t (-z) = centered ha hu B hT n x i t z :=
  Finset.sum_congr rfl fun j _ => congrArg (fun a : ℝ => Schauder.amplitude x j * (a-1))
    (strip_even ha hu B hT n x j ht z)

theorem speed_periodic (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (hT : 0 < T) (n : ℕ)
    (x : Schauder.Trials Ω lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) :
    Periodic (speed ha hu B hT n x i t) := by
  rw [← velocity_eq ha hu B hT n x i ht]
  exact Synthesis.velocity_periodic _ _

theorem speed_solenoidal (ha : 1 < α) (hu : α < 2) (B : ℝ) (hT : 0 < T) (n : ℕ)
    (x : Schauder.Trials Ω lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) :
    OldField.Solenoidal (speed ha hu.le B hT n x i t) := by
  rw [← velocity_eq ha hu.le B hT n x i ht]
  exact OldField.solenoidal_velocity ha hu (centered_regular ha hu.le B hT n x i ht)
    (centered_even ha hu.le B hT n x i ht)

theorem speed_div (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (hT : 0 < T) (n : ℕ)
    (x : Schauder.Trials Ω lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) :
    FourierDeriv.divergence (speed ha hu B hT n x i t) = 0 := by
  have hr := centered_regular ha hu B hT n x i ht
  rw [← velocity_eq ha hu B hT n x i ht]
  exact FourierDeriv.divergence_free ((Synthesis.velocity_smooth hu hr).of_le (by simp))
    (Synthesis.velocity_periodic _ _) (Synthesis.velocity_law hu hr)

theorem speed_odd (ha : 1 < α) (hu : α < 2) (B : ℝ) (hT : 0 < T) (n : ℕ)
    (x : Schauder.Trials Ω lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) (z : Point) :
    speed ha hu.le B hT n x i t (-z) = -speed ha hu.le B hT n x i t z :=
  (speed_solenoidal ha hu B hT n x i ht).odd z

theorem speed_zero (ha : 1 < α) (hu : α < 2) (B : ℝ) (hT : 0 < T) (n : ℕ)
    (x : Schauder.Trials Ω lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) :
    speed ha hu.le B hT n x i t 0 = 0 :=
  (speed_solenoidal ha hu B hT n x i ht).zero_at_origin

theorem speed_trace (ha : 1 < α) (hu : α < 2) (B : ℝ) (hT : 0 < T) (n : ℕ)
    (x : Schauder.Trials Ω lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) (z : Point) :
    MovingFrame.traceless (fderiv ℝ (speed ha hu.le B hT n x i t) z) :=
  (speed_solenoidal ha hu B hT n x i ht).trace z

end

variable {x : TrialUpdate.Trials Ω α b first c C} {ha : 1 < α} {hu : α < 2}

theorem speed_smooth (hp : FiniteHistory.physical ha hu n B x S) (hs : S ≤ Scales.T b) (i : ℕ) :
    ContDiffOn ℝ ∞ (speed ha hu.le B (T_pos b) n x i).uncurry (TorusFlow.Slab S) := by
  have h := fun j => (Interaction.velocity_smooth hu.le (strip_smooth hp hs j)).const_smul
    (Schauder.amplitude x j)
  change ContDiffOn ℝ ∞ (fun z : ℝ × Point => ∑ j ∈ Finset.range (i+1),
    Schauder.amplitude x j • Synthesis.velocity α (strip ha hu.le B (T_pos b) n x j z.1) z.2)
      (TorusFlow.Slab S)
  exact ContDiffOn.sum (fun j _ => h j)

theorem speed_regular (hp : FiniteHistory.physical ha hu n B x S) (hs : S ≤ Scales.T b) (i : ℕ) :
    TorusFlow.Regular S (speed ha hu.le B (T_pos b) n x i) :=
  TorusFlow.of_smooth hp.2.positive (speed_smooth hp hs i)
    (fun _ ht => speed_periodic ha hu.le B (T_pos b) n x i (Icc_subset_Icc_right hs ht))

end GsqgSingular.Causal.Observed
