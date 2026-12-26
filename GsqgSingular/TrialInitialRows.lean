/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialInitialScales
public import GsqgSingular.RecoveryEnergyInitial
public import GsqgSingular.OldFlowHistory

@[expose] public section

/-! # Initial conditions for the geometric and energy comparisons -/

noncomputable section
open Set Real Filter
open scoped ContDiff
namespace GsqgSingular.TrialInitial
open Scales StripMollify GlobalEnergy RecoveryEnergy.Geometry
open TrialUpdate (Trials)

variable {α b β m first c C : ℝ} {W : ℕ → Path} {D : ℕ → ℝ}
  {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C} {n : ℕ}

def Placed (m : ℝ) (D : ℕ → ℝ) (n : ℕ) (z : Trials Ω α b first c C) (W : ℕ → Path) : Prop :=
  ∀ i < n, ∃ (a : Fit (extent α b i) (blur b m i) (w b i)) (h : Slice (W i 0)),
    (Schauder.profile z (i+1)).val = (pack a h).val ∧ Bounded 7 (W i 0) D

theorem Placed.starts (h : Placed m D n z W) : OldFlow.Starts n z := by
  refine OldFlow.Starts.of_square ?_
  intro i hi x hx hn
  obtain ⟨a,hW,he,_⟩ := h i hi
  rw [he] at hn
  have hh := mt (pack_outer a hW hx) hn
  rw [not_or,not_le,not_le] at hh
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm]
  exact max_le hh.1.le (hh.2.le.trans (mul_le_mul_of_nonneg_right
    (show 5/4 ≤ extent α b i by linarith [a.large]) a.width.le))

theorem Placed.flat (h : Placed m D n z W) (ha : 1 < α) (hu : α < 2) (hb : 10 ≤ b)
    (i : ℕ) (hi : i < n) (x : Point) (hx : |x.1| < localZone α b i) (hy : |x.2| < 14/25) :
    (Schauder.profile z (i+1)).val (w b i • x) = 1 := by
  obtain ⟨a,hW,he,_⟩ := h i hi
  rw [he]
  exact pack_flat a hW (by linarith [extent_lower α hb i,zone_le ha hu b i,base_le ha b i])
    (by linarith)

theorem Placed.start_flat (h : Placed m D n z W) (ha : 1 < α) (hu : α < 2) (hb : 10 ≤ b)
    (i : ℕ) (hi : i < n) (x : Point) (hx : |x.1| < 2*testRadius α b i) (hy : |x.2| < 11/20) :
    (Schauder.profile z (i+1)).val (w b i • x) = 1 := by
  obtain ⟨a,hW,he,_⟩ := h i hi
  have hle : testRadius α b i ≤ localZone α b i := by
    change √(localCut α b i) ≤ _
    rw [sqrt_eq_rpow,localZone]
    exact rpow_le_rpow_of_exponent_le (cutoff_one ha hu _ _) (by norm_num)
  rw [he]
  exact pack_flat a hW (by linarith [extent_lower α hb i,zone_le ha hu b i,base_le ha b i])
    (by linarith)

theorem Placed.initial (h : Placed m D n z W) (ha : 1 < α) (hb : 10 ≤ b)
    (hm : 1 ≤ m) (hβ : 1 ≤ β) (hD : ∀ k ≤ 7, uniformBound D k ≤ b)
    (h₀ : SupBound first 4 (Schauder.profile z 0).val (Q b 0 ^ β))
    (hz : ∀ x ∈ TrialGap.test, (Schauder.profile z 0).val (TrialGap.axes (1,0) first x) = 0) :
    RecoveryEnergy.Initial β m n z W := by
  refine ⟨h₀,hz,?_⟩
  intro i hi
  obtain ⟨a,hW,he,H⟩ := h i hi
  rw [he]
  exact ⟨_,one_layer ha hb hm hβ hD a hW H⟩

end GsqgSingular.TrialInitial
