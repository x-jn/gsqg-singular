/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialYoung
public import GsqgSingular.CausalObserved
public import GsqgSingular.GlobalEnergyPassive
@[expose] public section

/-!
# Evaluating the true old velocity and passive layers on trials
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.TrialYoung
open SmoothStability FiniteHistory LayerScale Scales FrameChain
open TrialUpdate (Trials)

variable {α b first c C : ℝ} {W : ℕ → Schauder.Window}
  (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)

theorem speed_continuous {X : Type*} [TopologicalSpace X] (i : ℕ)
    {z : X → Trials W α b first c C} {t : X → Icc 0 (T b)} {x : X → Point}
    (hz : Continuous z) (ht : Continuous t) (hx : Continuous x) :
    Continuous fun v => Causal.Observed.speed hα hu B (T_pos b) n (z v) i (t v) (x v) := by
  unfold Causal.Observed.speed
  apply continuous_finsetSum
  intro k _
  have hs := ((history (W := W) (lo := lower α b first C) (hi := upper α b first c)
    hα hu B (T_pos b) n k).continuous.comp hz).eval ht
  have hv := (continuous_drift hu).comp hs
  exact ((Schauder.continuous_amplitude k).comp hz).smul
    ((field_evaluation.comp (hv.fst.prodMk hx)).prodMk
      (field_evaluation.comp (hv.snd.prodMk hx)))

def layer (z : Trials W α b first c C) (t : ℝ) (j : ℕ) : Field :=
  Schauder.amplitude z j • strip hα hu B (T_pos b) n z j t

theorem layer_regular (z : Trials W α b first c C) (t : Icc 0 (T b)) (j : ℕ) :
    SmoothPeriodic (layer hα hu B n z t j) := by
  have h := strip_regular hα hu B (T_pos b) n z j t.property
  exact ⟨contDiff_const.mul h.1, fun x k => congrArg (Schauder.amplitude z j * ·) (h.2 x k)⟩

theorem layer_even (z : Trials W α b first c C) (t : Icc 0 (T b)) (j : ℕ) (x : Point) :
    layer hα hu B n z t j (-x) = layer hα hu B n z t j x :=
  congrArg (Schauder.amplitude z j * ·) (strip_even hα hu B n z j t x)

theorem layer_bound (hf : 0 < first) (z : Trials W α b first c C)
    (t : Icc 0 (T b)) (j : ℕ) (x : Point) :
    |layer hα hu B n z t j x| ≤ Schauder.amplitude z j := by
  have ha : 0 ≤ Schauder.amplitude z j := (lower_pos hf).le.trans (z.2 j).property.1
  obtain ⟨h₁,h₂⟩ := strip_range hα hu B n z j t x
  change |Schauder.amplitude z j * _| ≤ _
  rw [abs_of_nonneg (mul_nonneg ha h₁)]
  exact mul_le_of_le_one_right ha h₂

theorem speed_sum (z : Trials W α b first c C) (t : Icc 0 (T b)) (i : ℕ) :
    Causal.Observed.speed hα hu B (T_pos b) n z i t =
      ∑ j ∈ Finset.range (i+1), Synthesis.velocity α (layer hα hu B n z t j) := by
  funext x
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [layer,GlobalEnergy.velocity_smul hu (strip_regular hα hu B (T_pos b) n z j t.property)]
  rfl

theorem younger_eq_sum (z : Trials W α b first c C) (t : ℝ) (i : ℕ) :
    younger hα hu B n z i t =
      ∑ k ∈ Finset.range (n-i), layer hα hu B n z t (i+k+1) := by
  funext x
  rw [Finset.sum_apply]
  rfl

theorem younger_succ (z : Trials W α b first c C) (t : ℝ) {i : ℕ} (hi : i < n) :
    younger hα hu B n z i t =
      layer hα hu B n z t (i+1) + younger hα hu B n z (i+1) t := by
  rw [younger_eq_sum, younger_eq_sum, show n-i = n-(i+1)+1 by omega, Finset.sum_range_succ',
    Nat.add_zero, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show i+(j+1)+1 = i+1+j+1 by omega]

theorem mass_global (ha : 0 < α) (hc : 0 < c) (n : ℕ) (z : Trials W α b first c C)
    (i : ℕ) : mass n i z ≤ (↑(n-i) : ℝ) := by
  apply (mass_le n i z).trans
  apply le_trans (b := ∑ _ ∈ Finset.range (n-i), (1:ℝ))
  · refine Finset.sum_le_sum fun j _ => Real.exp_le_one_iff.mpr ?_
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (L_pos _ _).le
  simp

end GsqgSingular.TrialYoung
