/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedWind
public import GsqgSingular.CausalObservedClock
public import GsqgSingular.FlowFrame

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.Causal.Observed

open Scales FrameChain FiniteHistory PV PV.Convolution
open TrialUpdate (Trials Entry phased agrees rowLengths)

variable {α b first : ℝ}

section Final

open TorusFlow
variable {ha : 1 < α} {hu : α < 2} {Ω : ℕ → Schauder.Window} {n : ℕ} {S B c C : ℝ}
  {x : Trials Ω α b first c C} {y : Stage b}

/-- The last frame measures the differential of the physical flow itself.
The interval can end strictly before the clock horizon. -/
theorem final_column (hp : FiniteHistory.physical ha hu n B x S) (hs : S ≤ T b)
    (he : EqOn y.M (matrix ha hu.le B (T_pos b) n x n) (Icc 0 S)) (a u : Icc 0 S) :
    fderiv ℝ (flow (of_solves hp.2) a u) 0 (y.F.g a • y.F.e a) = y.F.g u • y.F.e u := by
  let V := Clock.physicalVelocity ha hu.le B (datum n x)
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hs
  have hX : Trajectory S V (fun _ => 0) := by
    intro r hr
    rw [show V r = _ from total ha hu.le B (T_pos b) n x (hsub hr),
      speed_zero ha hu B (T_pos b) n x n (hsub hr)]
    exact hasDerivWithinAt_const _ _ _
  have hY : FlowJacobian.Variation S V (fun _ => 0) (fun r => y.F.g r • y.F.e r) := by
    intro r hr
    rw [show V r = _ from total ha hu.le B (T_pos b) n x (hsub hr),
      ← matrix_speed ha hu.le B (T_pos b) n x n (hsub hr), ← he hr]
    exact (y.F.first_column (hsub hr)).mono hsub
  exact FlowJacobian.flow_variation hp.2 hX hY a u

theorem final_stretch (hp : FiniteHistory.physical ha hu n B x S) (hs : S ≤ T b)
    (he : EqOn y.M (matrix ha hu.le B (T_pos b) n x n) (Icc 0 S)) (u : Icc 0 S) :
    radius (fderiv ℝ (flow (of_solves hp.2) (start (of_solves hp.2)) u) 0 (1,0)) = y.F.g u := by
  have h := final_column hp hs he (start (of_solves hp.2)) u
  change fderiv ℝ _ 0 (y.F.g 0 • y.F.e 0) = _ at h
  rw [y.F.g_zero,y.F.e_zero,one_smul] at h
  rw [h]
  simpa only [radius,sqLen,sq,MovingFrame.dot] using
    y.F.column_length (Icc_subset_Icc_right hs u.property)

end Final

end GsqgSingular.Causal.Observed
