/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyFirst
public import GsqgSingular.RecoveryEnergyLater

@[expose] public section

/-!
# Strict profile improvement and terminal gap on an entire prefix

The first layer and the moving layers may be supplied independently.
The amplitudes, transported profiles, frames and time interval are shared.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b c C c' C' first B S k β m D K : ℝ} {n : ℕ} {Ω : ℕ → Window}
    {hα : 1 < α} {hu : α < 2} {z : Trials Ω α b first c C} {y : ℕ → Stage b}
    {W : ℕ → Path}

/-- The local model W i belongs to the moving layer i+1.
The first, nonmoving profile is instead supplied in physical coordinates. -/
def Inputs (hα : 1 < α) (hu : α < 2) (B S k m β : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path) : Prop :=
  (∃ F p : Path, Seed hα hu B S β n z F p) ∧
  ∀ i, i+1 ≤ n → ∃ P, Comparison hα hu B S k m β n z y i (W i) P

def Margins (hα : 1 < α) (hu : α < 2) (B S D m : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path) : Prop :=
  let q := strip hα hu.le B (T_pos b) n z
  (∀ t ∈ Icc 0 S, ∀ j ≤ n, JetMargin (span y first t j) (q j t) (Q b j ^ D) ∧
    (∫ x in TrialGap.test, q j t (TrialGap.axes (axis y j t) (span y first t j) x)^2) <
      1/16) ∧
  ∀ i, i+1 ≤ n → ∀ t ∈ Icc 0 S,
    Improved α b D m i (span y first t (i+1)) (axis y (i+1) t) (q (i+1) t) (W i t)

theorem Later.margins (h : Later hα hu K)
    (hk : K ≤ k) (hb : 40 ≤ b) (hp : GlobalEnergy.prefactor α GlobalEnergy.Cut.shape k ≤ b)
    (hC : C'+2 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hβ : 0 ≤ β) (hm : β+5 ≤ m) (hD : β+3 ≤ D)
    (hg : Growth b c' C' n (lengths y)) (ha : Matched n z y)
    (hmass : ∀ i, i+1 ≤ n → TrialYoung.mass n (i+1) z ≤ 2 * Schauder.amplitude z (i+1))
    (hS : S ≤ T b) (hphys : physical hα hu n B z S)
    (hs : Inputs hα hu B S k m β n z y W) :
    Margins hα hu B S D m n z y W := by
  obtain ⟨⟨F,p,hseed⟩,hmoving⟩ := hs
  have hall (i : ℕ) (hi : i+1 ≤ n) :=
    h hk hb hp hC hf hf' hβ hm hD hg ha hi (hmass _ hi) hS hphys
      (hmoving i hi).choose_spec
  refine ⟨?_,hall⟩
  intro t ht j hj
  cases j with
  | zero => exact hseed.margin hphys hf hS hb hD ht
  | succ i =>
    have hh := hall i hj t ht
    exact ⟨hh.1,hh.2.2.2⟩

theorem width_le_one (hf' : first ≤ 1)
    (hs : Inputs hα hu B S k m β n z y W) {t : ℝ} (ht : t ∈ Icc 0 S)
    {j} (hj : j ≤ n) : span y first t j ≤ 1 := by
  cases j with
  | zero => exact hf'
  | succ i =>
    obtain ⟨P,h⟩ := hs.2 i hj
    have hl := h.2.1.1 t ht 0 (Nat.succ_pos _)
    exact hl.trans (show first / 4 ≤ 1 by linarith)

theorem Margins.controlled (h : Margins hα hu B S D m n z y W)
    (hf : 0 < first) (hf' : first ≤ 1) (hD : 1 ≤ D)
    (hg : Growth b c' C' n (lengths y)) (hS : S ≤ T b)
    (hs : Inputs hα hu B S k m β n z y W) :
    ∀ t ∈ Icc 0 S, FiniteHistory.controlled b first D n (lengths y)
      (strip hα hu.le B (T_pos b) n z) t := by
  intro t ht j hj v hv x _
  have hδ := hg.width hf hj (Icc_subset_Icc_right hS ht)
  have hsmall := (h.1 t ht j hj).1.uniform hδ (width_le_one hf' hs ht hj) v hv x
  have hq := (Real.rpow_pos_of_pos (Q_pos b j) D).le
  exact hsmall.le.trans ((half_le_self hq).trans (le_mul_of_one_le_left hq hD))

theorem Margins.gap (h : Margins hα hu B S D m n z y W) (hS : 0 ≤ S) :
    TrialGap.small (strip hα hu.le B (T_pos b) n z n S)
      (axis y n S) (width b first (lengths y) n S) :=
  (h.1 S (right_mem_Icc.mpr hS) n le_rfl).2.le.trans (by norm_num)

theorem Later.outputs (h : Later hα hu K)
    (hk : K ≤ k) (hb : 40 ≤ b) (hp : GlobalEnergy.prefactor α GlobalEnergy.Cut.shape k ≤ b)
    (hC : C'+2 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hβ : 0 ≤ β) (hm : β+5 ≤ m) (hD : β+3 ≤ D)
    (hg : Growth b c' C' n (lengths y)) (ha : Matched n z y)
    (hmass : ∀ i, i+1 ≤ n → TrialYoung.mass n (i+1) z ≤ 2 * Schauder.amplitude z (i+1))
    (hS : S ≤ T b) (hphys : physical hα hu n B z S)
    (hs : Inputs hα hu B S k m β n z y W) :
    Margins hα hu B S D m n z y W ∧
    (∀ t ∈ Icc 0 S, controlled b first D n (lengths y)
      (strip hα hu.le B (T_pos b) n z) t) ∧
    TrialGap.small (strip hα hu.le B (T_pos b) n z n S)
      (axis y n S) (width b first (lengths y) n S) := by
  have ho := h.margins hk hb hp hC hf hf' hβ hm hD hg ha hmass hS hphys hs
  exact ⟨ho, ho.controlled hf hf' (by linarith) hg hS hs,ho.gap hphys.2.positive.le⟩

end GsqgSingular.RecoveryEnergy
