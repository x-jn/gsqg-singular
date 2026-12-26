/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyPrefix

@[expose] public section

/-!
# Strict initialization from the glued initial profiles

The initial comparison uses neither an open physical prefix nor a
nondegenerate division at time zero.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

open GlobalEnergy

variable {α b c C c' C' first B m β D : ℝ} {Ω : ℕ → Window}
    {hα : 1 < α} {hu : α < 2} {n : ℕ} {z : Trials Ω α b first c C}
    {y : ℕ → Stage b} {W : ℕ → Path}

def Initial (β m : ℝ) (n : ℕ) (z : Trials Ω α b first c C) (W : ℕ → Path) : Prop :=
  SupBound first 4 (Schauder.profile z 0).val (Q b 0 ^ β) ∧
  (∀ x ∈ TrialGap.test, (Schauder.profile z 0).val (TrialGap.axes (1,0) first x) = 0) ∧
  ∀ i, i+1 ≤ n → ∃ G : Field, let M := Q b (i+1) ^ m
    FinReg 7 G ∧ SupBound (w b i) 7 G (Q b (i+1) ^ β) ∧
    SupBound (w b i) 6 ((Schauder.profile z (i+1)).val-G) (Real.exp (-80*M)) ∧
    ContDiff ℝ (4:ℕ) (W i 0) ∧
    (∀ v : Word, v.length ≤ 4 → ∀ x ∈ central α b i,
      |GlobalEnergy.jet 1 v (frame (w b i) (MovingFrame.rotation (1,0)) G - W i 0) x| ≤
        Real.exp (-100*M)) ∧ (∀ x ∈ TrialGap.test, W i 0 x = 0)

theorem Initial.moving (hi₀ : Initial β m n z W) (hα : 1 < α) (hu : α < 2)
    (B : ℝ) (hb : 40 ≤ b) (hC : C'+2 ≤ b)
    (hβ : 0 ≤ β) (hm : β+5 ≤ m) (hD : β+3 ≤ D) (hg : Growth b c' C' n (lengths y))
    (i : ℕ) (hi : i+1 ≤ n) :
    Improved α b D m i (span y first 0 (i+1)) (TrialUpdate.axis y (i+1) 0)
      (strip hα hu.le B (T_pos b) n z (i+1) 0) (W i 0) := by
  obtain ⟨G,hG,hbound,hinit,hW,hglue,hzero⟩ := hi₀.2.2 i hi
  have hM := large_budget hb (by linarith : 2 ≤ m) (i+1)
  have hδ : span y first 0 (i+1) = w b i := hg.initial_width (Nat.le_of_succ_le hi)
  have he : TrialUpdate.axis y (i+1) 0 = (1,0) := (y i).F.e_zero
  rw [hδ, he, strip_initial]
  have hb' := RecoveryEnergy.width_cost (first := first) hb hC (by linarith : 2 ≤ m)
    hg (Nat.le_of_succ_le hi) (left_mem_Icc.mpr (T_pos b).le)
  rw [hg.initial_width (Nat.le_of_succ_le hi)] at hb'
  have hq := (Schauder.profile z (i+1)).regular
  have hG' := hG.mono (by decide : 6 ≤ 7)
  have hw := w_pos b i
  have hw' := (w_lt_one b i).le
  have herr := (small_size hw hM hb'
    ((FinReg.of_smooth hq 6).sub hG') hinit).trans
    (Real.exp_le_exp.mpr (by linarith : -40*Q b (i+1)^m ≤ -20*Q b (i+1)^m))
  have hunit : MovingFrame.dot (1,0) (1,0) = 1 := by simp [MovingFrame.dot]
  refine ⟨jet_margin hq hw hD ?_,?_,?_⟩
  · intro v hv x
    exact strict_improvement (large_Q hb _) hβ hw hw' hq hG hbound
      (herr.trans (Real.exp_le_one_iff.mpr (by linarith))) hv x
  · intro v hv x hx
    exact glued_error hq hG' hW hw hw' hM herr (frame_radius hunit) hv (hglue v hv x hx)
  · exact gap_glued hα hu hb (by linarith : 2 ≤ m) i hq hG' hW hw hw' hunit herr
      (fun x hx => hglue [] (by decide) x (test_square_subset hα hu b i hx)) hzero

theorem Initial.margins (hi₀ : Initial β m n z W) (hα : 1 < α) (hu : α < 2)
    (B : ℝ) (hf : 0 < first) (hb : 40 ≤ b) (hC : C'+2 ≤ b)
    (hβ : 0 ≤ β) (hm : β+5 ≤ m) (hD : β+3 ≤ D) (hg : Growth b c' C' n (lengths y)) :
    Margins hα hu B 0 D m n z y W := by
  have h := hi₀.moving hα hu B hb hC hβ hm hD hg
  refine ⟨?_,?_⟩
  · intro t ht j hj
    obtain rfl := ht.2.antisymm ht.1
    cases j with
    | zero =>
      rw [strip_initial]
      refine ⟨jet_margin (Schauder.profile z 0).regular hf hD
        (sup_jet_strict hb hi₀.1),?_⟩
      have hz : (∫ x in TrialGap.test, ((Schauder.profile z 0).val
          (TrialGap.axes (1,0) first x))^2) = ∫ _ in TrialGap.test, (0:ℝ) := by
        refine setIntegral_congr_fun TrialGap.test_compact.measurableSet ?_
        intro x hx
        exact (congrArg (· ^ 2) (hi₀.2.1 x hx)).trans (by norm_num)
      exact hz.trans_lt (by norm_num)
    | succ i => exact ⟨(h i hj).1,(h i hj).2.2.2⟩
  · intro i hi t ht
    obtain rfl := ht.2.antisymm ht.1
    exact h i hi

end GsqgSingular.RecoveryEnergy
