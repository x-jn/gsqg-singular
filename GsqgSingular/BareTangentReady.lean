/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPath
public import GsqgSingular.BareTangentGlued
public import GsqgSingular.BareTangentRecovered

@[expose] public section

/-!
# The two geometric tests for the explicit recovered profile
-/

noncomputable section
open Real Set
namespace GsqgSingular.BareTangent

open Scales LayerScale FrameChain
open OldFlow (bareRadius)
open OldField (rowVelocity)
open BareGlue (Confined paste)
open RecoveryEnergy (span region)
open TrialUpdate (axis)

variable {α e b first B c C S : ℝ} {φ : ℝ → ℝ} {m n i : ℕ}
variable {W : ℕ → Schauder.Window} {z : TrialUpdate.Trials W α b first c C}
    {y : ℕ → Stage b} {ha : 1 < α} {hu : α < 2}

theorem recoveredEstimate.glued {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b}
    (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    {s : ℝ} (hs : s ∈ Icc 0 S) {V : Field}
    (hv : Confined (exp (α/100 * √(L b i))) V)
    (hz : ∀ x ∈ RecoveryEnergy.central α b i, |x.2| ≤ 1/2 → V x = 0) :
    let δ := span y first s (i+1)
    let e := axis y (i+1) s
    let P := barePath ha hu φ m B n z y hi h₀ hS
    let G := paste δ e (P s) V
    (∀ x ∈ RecoveryEnergy.central α b i, |x.2| ≤ 1/2 → G (TrialGap.axes e δ x) = 1) ∧
    (∀ j < i+1, ∀ x ∈ tsupport G, ∀ x' ∉ region α first y s j,
      span y first s j / 10 ≤ PV.radius (x'-x)) := by
  obtain ⟨_,h₁,h₂⟩ := h
  let t : Icc 0 S := ⟨s,hs⟩
  exact paste_conditions (α := α) (first := first) (t := s) y i
    (Icc_subset_Icc_right hS hs) (P := barePath ha hu φ m B n z y hi h₀ hS s)
    (h₂ t).1 (h₂ t).2 (h₁ t) hv hz

/-- Assemble with the same full-time bare path on every shorter prefix. -/
theorem recoveredEstimate.glued_full {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b}
    (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    {s : ℝ} (hs : s ∈ Icc 0 S) {V : Field}
    (hv : Confined (exp (α/100 * √(L b i))) V)
    (hz : ∀ x ∈ RecoveryEnergy.central α b i, |x.2| ≤ 1/2 → V x = 0) :
    let δ := span y first s (i+1)
    let e := axis y (i+1) s
    let P := barePath ha hu φ m B n z y hi (T_pos b) le_rfl
    let G := paste δ e (P s) V
    (∀ x ∈ RecoveryEnergy.central α b i, |x.2| ≤ 1/2 → G (TrialGap.axes e δ x) = 1) ∧
    (∀ j < i+1, ∀ x ∈ tsupport G, ∀ x' ∉ region α first y s j,
      span y first s j / 10 ≤ PV.radius (x'-x)) := by
  dsimp only
  rw [← barePath_prefix ha hu φ m B n z y hi h₀ hS hs]
  exact h.glued hs hv hz

end GsqgSingular.BareTangent
