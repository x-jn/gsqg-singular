/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialBarrier
public import GsqgSingular.TrialYoung
public import GsqgSingular.GlobalEnergy

@[expose] public section

/-!
# The true transport on every physical prefix

The derivative of the physical clock fixes its factor throughout the prefix.
The old labels are separate, and the last label contains all younger strips.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b first c C B S t : ℝ} {n j k : ℕ} {W : ℕ → Window}
    {z : Trials W α b first c C} {hα : 1 < α} {hu : α < 2}

theorem physical_threshold (hp : physical hα hu n B z S) :
    ∀ r ∈ Icc 0 S, Clock.h4 (Clock.transported hα hu.le B (datum n z) r) ≤ B := by
  intro r hr
  have hd : HasDerivWithinAt (Clock.sigma hα hu.le B (datum n z)) 1 (Icc 0 S) r :=
    (hasDerivWithinAt_id r (Icc 0 S)).congr_of_mem hp.1 hr
  have huq := uniqueDiffOn_Icc hp.2.positive r hr
  have h1 := ((Clock.sigma_derivative hα hu.le B (datum n z) hr).derivWithin huq).symm.trans
    (hd.derivWithin huq)
  have hm := inv_eq_one.mp h1
  unfold Clock.factor at hm
  linarith only [hm, le_max_right (0:ℝ)
    (Clock.h4 (Clock.transported hα hu.le B (datum n z) r) - B)]

/-- This identity does not assume anything about the clock at later times. -/
theorem real_strip (hp : physical hα hu n B z S) (hS : S ≤ T b) (i : ℕ) :
    EqOn (strip hα hu.le B (T_pos b) n z i)
      (TorusFlow.passive (TorusFlow.of_solves hp.2) (Schauder.profile z i).val) (Icc 0 S) :=
  Clock.clockPassive_agrees hα hu.le B (T_pos b) hp.2 (physical_threshold hp) hS
    (Schauder.profile z i)

def labels (n j : ℕ) (z : Trials W α b first c C) (k : ℕ) : Field :=
  if k = j then
    ∑ r ∈ Finset.range (n-j),
      Schauder.amplitude z (j+r+1) • (Schauder.profile z (j+r+1)).val
  else Schauder.amplitude z k • (Schauder.profile z k).val

theorem labels_regular (n j : ℕ) (z : Trials W α b first c C) (k : ℕ) :
    SmoothPeriodic (labels n j z k) := by
  unfold labels
  split
  · exact GlobalEnergy.sum_reg fun r _ =>
      GlobalEnergy.smul_reg (Schauder.profile z (j+r+1)).regular _
  · exact GlobalEnergy.smul_reg (Schauder.profile z k).regular _

theorem labels_self (n j : ℕ) (z : Trials W α b first c C) (x : Point) :
    labels n j z j x =
    TrialYoung.tail n j (fun k => Schauder.amplitude z k * (Schauder.profile z k).val x) := by
  simp only [labels, ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TrialYoung.tail]

theorem labels_sum (hj : j ≤ n) (z : Trials W α b first c C) (x : Point) :
    (datum n z).val x = ((∑ k ∈ Finset.range (j+1), labels n j z k x) +
      Schauder.amplitude z j * (Schauder.profile z j).val x) - 0 := by
  let a := fun k => Schauder.amplitude z k * (Schauder.profile z k).val x
  change ∑ k ∈ Finset.range (n+1), a k = _
  have he : (∑ k ∈ Finset.range j, labels n j z k x) = ∑ k ∈ Finset.range j, a k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [labels, ite_eq_right (Finset.mem_range.mp hk).ne]
    rfl
  rw [TrialYoung.decompose hj, Finset.sum_range_succ, Finset.sum_range_succ, he,
    labels_self, sub_zero]
  exact add_right_comm _ _ _

theorem amplitude_pos (hf : 0 < first) (z : Trials W α b first c C) (k : ℕ) :
    0 < Schauder.amplitude z k :=
  (lower_pos hf).trans_le (z.2 k).property.1

theorem older_bound (hf : 0 < first) (z : Trials W α b first c C) (hk : k < j)
    (x : Point) : |labels n j z k x| ≤ Schauder.amplitude z k := by
  rw [labels, ite_eq_right hk.ne, Pi.smul_apply, smul_eq_mul]
  have h : (Schauder.profile z k).val x ∈ Icc (0:ℝ) 1 := (z.1 k).property.1 x
  have ha := (amplitude_pos hf z k).le
  rw [abs_of_nonneg (mul_nonneg ha h.1)]
  exact mul_le_of_le_one_right ha h.2

theorem younger_bound (hf : 0 < first) (hm : TrialYoung.mass n j z ≤ 2 * Schauder.amplitude z j)
    (x : Point) : |labels n j z j x| ≤ 2 * Schauder.amplitude z j := by
  rw [labels_self]
  have h : ∀ k, Schauder.amplitude z k * (Schauder.profile z k).val x ∈
      Icc 0 (Schauder.amplitude z k) := by
    intro k
    have ha := (amplitude_pos hf z k).le
    have h : (Schauder.profile z k).val x ∈ Icc (0:ℝ) 1 := (z.1 k).property.1 x
    exact ⟨mul_nonneg ha h.1, mul_le_of_le_one_right ha h.2⟩
  unfold TrialYoung.tail
  rw [abs_of_nonneg (Finset.sum_nonneg (fun r _ => (h (j+r+1)).1))]
  exact (Finset.sum_le_sum fun r _ => (h (j+r+1)).2).trans hm

theorem older_passive (hp : physical hα hu n B z S) (hS : S ≤ T b) (hk : k < j)
    (ht : t ∈ Icc 0 S) :
    TorusFlow.passive (TorusFlow.of_solves hp.2) (labels n j z k) t =
      Schauder.amplitude z k • strip hα hu.le B (T_pos b) n z k t := by
  rw [labels, ite_eq_right hk.ne, real_strip hp hS k ht]
  rfl

theorem younger_passive (hp : physical hα hu n B z S) (hS : S ≤ T b) (j : ℕ)
    (ht : t ∈ Icc 0 S) :
    TorusFlow.passive (TorusFlow.of_solves hp.2) (labels n j z j) t =
      TrialYoung.younger hα hu.le B n z j t := by
  funext x
  rw [TorusFlow.passive, Function.comp_apply, labels_self]
  unfold TrialYoung.younger TrialYoung.tail
  exact Finset.sum_congr rfl fun r _ => congrArg (fun f : Field =>
    Schauder.amplitude z (j+r+1) * f x) (real_strip hp hS (j+r+1) ht).symm

end GsqgSingular.RecoveryEnergy
