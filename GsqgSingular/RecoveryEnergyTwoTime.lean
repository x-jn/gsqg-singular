/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyNesting
public import GsqgSingular.RecoveryEnergyScores
public import GsqgSingular.TrialSource

@[expose] public section

/-!
# Time continuity and exact transport for the geometric tests

The transport used here is the two-time flow of the clocked history.
No differentiability or inversion of the clock is needed.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open TrialYoung (rect)

abbrev Time (b : ℝ) := ↥(Icc 0 (T b))

variable {α b c C first B : ℝ} {n : ℕ} {Ω : ℕ → Window}

def carry (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (s t : Time b) : Point ≃ Point :=
  Clock.clockFlow hα hu.le B (T_pos b) (datum n z) s t

theorem carry_self (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (t : Time b) (x : Point) :
    carry hα hu B n z t t x = x :=
  TorusFlow.flow_identity (TorusFlow.lift_regular (T_pos b)
    (Clock.advectionHistory hα hu.le B (T b) (datum n z))) t x

theorem carry_continuous (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (t : Time b) :
    Continuous fun p : Time b × Point => carry hα hu B n z p.1 t p.2 := by
  let d := Clock.displacementHistory hα hu.le B (T_pos b) (datum n z)
  have hd : Continuous (fun p : Time b × Point => d (p.1,t)) :=
    d.continuous.comp (continuous_fst.prodMk continuous_const)
  have hc : Continuous (fun p : Time b × Point => TorusFlow.vector (d (p.1,t)) p.2) :=
    (TrialYoung.field_evaluation.comp (hd.fst.prodMk continuous_snd)).prodMk
      (TrialYoung.field_evaluation.comp (hd.snd.prodMk continuous_snd))
  exact (continuous_snd.add hc).congr fun p =>
    Clock.displacementHistory_eq hα hu.le B (T_pos b) (datum n z) p.1 t p.2

theorem carry_strip (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (j : ℕ) (s t : Time b) (x : Point) :
    strip hα hu.le B (T_pos b) n z j t (carry hα hu B n z s t x) =
      strip hα hu.le B (T_pos b) n z j s x := by
  rw [strip,Clock.clockPassive_pullback hα hu.le B (T_pos b) _ _ t,
    Clock.clockPassive_pullback hα hu.le B (T_pos b) _ _ s,
    Function.comp_apply,Function.comp_apply,carry,Clock.clockFlow_trans]

theorem carry_younger (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (j : ℕ) (s t : Time b) (x : Point) :
    TrialYoung.younger hα hu.le B n z j t (carry hα hu B n z s t x) =
      TrialYoung.younger hα hu.le B n z j s x := by
  refine Finset.sum_congr (rfl : Finset.range (n-j) = Finset.range (n-j)) fun l _ => ?_
  exact congrArg (Schauder.amplitude z (j+l+1) * ·) (carry_strip hα hu B n z _ s t x)

def frameAt (first : ℝ) (y : ℕ → Stage b) (j : ℕ) (s : Time b) : MovingFrame.Mat :=
  TrialGap.axes (axis y j s) (span y first s j)

def coordAt (first : ℝ) (y : ℕ → Stage b) (j : ℕ) (s : Time b) : MovingFrame.Mat :=
  coord (axis y j s) (span y first s j)

theorem frame_continuous (first : ℝ) (y : ℕ → Stage b) (j : ℕ) :
    Continuous (frameAt first y j) :=
  (span_continuous y first j).domRestrict.smul
    (MovingFrame.rotation.continuous.comp (axis_continuous y j).domRestrict)

theorem coord_continuous (hf : 0 < first) (y : ℕ → Stage b) (j : ℕ) :
    Continuous (coordAt first y j) := by
  have hd : ∀ t : Time b, span y first t j ≠ 0 :=
    fun t => (width_pos hf (fun r _ => (y r).F.positive _ t.property)).ne'
  exact ((span_continuous y first j).domRestrict.inv₀ hd).smul
    (MovingFrame.transpose.continuous.comp (axis_continuous y j).domRestrict)

def Xmax (α b first : ℝ) : ℕ → ℝ
  | 0 => horizontal α b first 0
  | i+1 => Q b (i+1)

def Ymax (b : ℝ) : ℕ → ℝ
  | 0 => 1/8
  | i+1 => (L b (i+1) ^ 30)⁻¹

/-- Exact profile and support tests at a single time. -/
def Good (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (t : Time b) : Prop :=
  ∀ j : Fin (n+1),
    (∀ x ∈ rect (horizontal α b first j) (1/2),
      strip hα hu.le B (T_pos b) n z j t (frameAt first y j t x) = 1) ∧
    (∀ x ∈ cell, TrialYoung.younger hα hu.le B n z j t x = 0 ∨
      |(coordAt first y j t x).1| ≤ Xmax α b first j ∧
      |(coordAt first y j t x).2| ≤ Ymax b j)

/-- The strict version uses the closed support of each scalar, including
the closed support of the deficit of a flat maximum. -/
def Inside (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (t : Time b) : Prop :=
  ∀ j : Fin (n+1),
    (∀ x ∈ rect (horizontal α b first j) (1/2),
      frameAt first y j t x ∉ tsupport (strip hα hu.le B (T_pos b) n z j t - 1)) ∧
    (∀ x ∈ cell, x ∈ tsupport (TrialYoung.younger hα hu.le B n z j t) →
      |(coordAt first y j t x).1| < Xmax α b first j ∧
      |(coordAt first y j t x).2| < Ymax b j)

def Enlarged (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (t : Time b) : Prop :=
  ∀ j ≤ n, ∀ x : Point, |x.1| < 2*horizontal α b first j → |x.2| < 11/20 →
    strip hα hu.le B (T_pos b) n z j t (frameAt first y j t x) = 1

def Confined (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (t : Time b) : Prop :=
  ∀ j ≤ n, ∀ x ∈ cell, x ∈ tsupport (TrialYoung.younger hα hu.le B n z j t) →
    |(coordAt first y j t x).1| < Xmax α b first j ∧
    |(coordAt first y j t x).2| < Ymax b j

theorem good_closed (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (hf : 0 < first) :
    IsClosed {t : Time b | Good hα hu B n z y t} := by
  unfold Good
  rw [ofPred_forall]
  refine isClosed_iInter fun j => ?_
  rw [ofPred_and]
  refine IsClosed.inter ?_ ?_
  · rw [ofPred_forall]
    refine isClosed_iInter fun x => ?_
    rw [ofPred_forall]
    refine isClosed_iInter fun _ => ?_
    have hc := (frame_continuous first y j).clm_apply (continuous_const (y := x))
    exact isClosed_eq (TrialYoung.field_evaluation.comp
      ((history hα hu.le B (T_pos b) n j z).continuous.prodMk hc)) continuous_const
  · rw [ofPred_forall]
    refine isClosed_iInter fun x => ?_
    rw [ofPred_forall]
    refine isClosed_iInter fun _ => ?_
    have hu' : Continuous (fun s : Time b => TrialYoung.younger hα hu.le B n z j s x) :=
      TrialYoung.younger_continuous hα hu.le B n j (continuous_const (y := z))
        continuous_id (continuous_const (y := x))
    have hc := (coord_continuous hf y j).clm_apply (continuous_const (y := x))
    rw [ofPred_or,ofPred_and]
    exact (isClosed_eq hu' continuous_const).union
      ((isClosed_le hc.fst.abs continuous_const).inter (isClosed_le hc.snd.abs continuous_const))

end Geometry
end GsqgSingular.RecoveryEnergy
