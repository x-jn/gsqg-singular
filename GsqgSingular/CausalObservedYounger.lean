/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedClose
public import GsqgSingular.CausalObservedTail

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.Causal.Observed

open Scales FrameChain FiniteHistory PV PV.Convolution
open TrialUpdate (Trials Entry phased agrees rowLengths)

variable {α D : ℝ}

/-- The same bootstrap tests imply the physical forcing estimate. The
endpoint with no younger layers is covered by the decomposition as
well. The assertion here concerns those indices with a child. -/
theorem younger_fixed (ha : 1 < α) (hu : α < 2) (hD : 0 ≤ D) (C' P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {c c' C first S m : ℝ}
      {n : ℕ} (B : ℝ) (x : Trials Ω α b first c C) (o : ℕ → Entry (Trials Ω α b first c C) b)
      (W : ℕ → Path),
      let y := fun i => (o i).y x
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
      LayerScale.Growth b c' C' n (rowLengths o x) → agrees n o x → S ≤ T b →
      RecoveryEnergy.Bounds ha hu B S D m n x y W →
      ∀ i < n, ∀ t ∈ Icc 0 S, ∀ z,
      radius (Synthesis.velocity α (TrialYoung.younger ha hu.le B n x i t) z) ≤
        RecoveryEnergy.span y first t (i+1) * Q b (i+1)^(D+4) ∧
      RecoveryEnergy.span y first t (i+1) * Q b (i+1)^(D+4) ≤
        RecoveryEnergy.span y first t i * Real.exp (-(7/10) * L b i ^ (9/10:ℝ)) := by
  filter_upwards [younger_speed ha hu hD C' P] with b hb
  intro Ω c c' C first S m n B x o W y hf hf' hfa hg hx hS hj i hi t ht z
  rw [younger_velocity ha hu.le B x hi.le (show t ∈ Icc 0 (T b) from ⟨ht.1,ht.2.trans hS⟩),
    Pi.sub_apply]
  exact hb B x (first_width ha hf hf' hfa) hg hS (fun j hj => (hx j hj).2) hj.1 i hi t ht z

end GsqgSingular.Causal.Observed
