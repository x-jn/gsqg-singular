/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPath
public import GsqgSingular.BareTangentRecovered
public import GsqgSingular.RecoveryEnergyExterior

@[expose] public section

/-!
# The matched amplitude and the outer velocity in the physical equation
-/

noncomputable section
open Real Set
namespace GsqgSingular.BareTangent

open Scales LayerScale FrameChain
open OldFlow (bareRadius)
open OldField (rowVelocity)
open RecoveryEnergy (span Matched outerVelocity)

variable {α b first B c C c' C' S : ℝ} {φ : ℝ → ℝ} {m n i : ℕ}
variable {W : ℕ → Schauder.Window} {z : TrialUpdate.Trials W α b first c C}
    {y : ℕ → Stage b} {ha : 1 < α} {hu : α < 2}
    {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b}

theorem outer_eq (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : TrialUpdate.Trials W α b first c C) (y : ℕ → Stage b) (i : ℕ) :
    outerVelocity ha hu B n z y i = rowVelocity ha hu B n z y i := rfl

theorem outer_regular (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : TrialUpdate.Trials W α b first c C) (y : ℕ → Stage b)
    {i : ℕ} (hi : i ≤ n) (h₀ : 0 < S) (hS : S ≤ T b) :
    TorusFlow.Regular S (outerVelocity ha hu B n z y i) :=
  wind_regular ha hu B n z y hi h₀ hS

theorem outer_family (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : TrialUpdate.Trials W α b first c C) (y : ℕ → Stage b)
    {i : ℕ} (hi : i ≤ n) (hS : S ≤ T b) :
    TorusFlow.Family (fun s : Icc 0 S => outerVelocity ha hu B n z y i s) :=
  wind_family ha hu B n z y hi hS

theorem recoveredEstimate.matched (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    (ha' : Matched n z y) (hj : i+1 ≤ n) :
    let r := bareRadius α (L b i) (Q b (i+1))
    let a := Schauder.amplitude z (i+1)
    let K := moving (y i).F α (w b i) (Causal.Observed.cutoff α b i) a
    bareEstimate K (outer_regular ha hu B n z y hi h₀ hS) a (Q b (i+1)) m
      (seed φ (w b i) r) (copies (Metric.closedBall 0 (w b i*r)))
      (barePath ha hu φ m B n z y hi h₀ hS) := by
  dsimp only
  rw [ha' _ hj]
  exact h.1

/-- One full-clock profile serves every shorter physical comparison. -/
theorem recoveredEstimate.matched_full (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    (ha' : Matched n z y) (hj : i+1 ≤ n) :
    let r := bareRadius α (L b i) (Q b (i+1))
    let a := Schauder.amplitude z (i+1)
    let K := moving (y i).F α (w b i) (Causal.Observed.cutoff α b i) a
    bareEstimate K (outer_regular ha hu B n z y hi h₀ hS) a (Q b (i+1)) m
      (seed φ (w b i) r) (copies (Metric.closedBall 0 (w b i*r)))
      (barePath ha hu φ m B n z y hi (T_pos b) le_rfl) :=
  (h.matched ha' hj).congr (barePath_prefix ha hu φ m B n z y hi h₀ hS)

theorem recoveredEstimate.small (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS) :
    ∀ s ∈ Icc 0 S, 2*span y first s (i+1)*exp (α/100 * √(L b i)) < 1 :=
  fun s hs => (h.2.2 ⟨s,hs⟩).1

theorem matched_rate (ha : 1 < α) (hu : α < 2) (hf : 0 < first)
    (hg : Growth b c' C' n (lengths y)) (ha' : Matched n z y)
    (hS : S ≤ T b) (hj : i+1 ≤ n) :
    ∀ s ∈ Icc 0 S, |GlobalEnergy.factor α (Schauder.amplitude z (i+1))
      (span y first s (i+1))| ≤ 4 * H b (i+1) := by
  intro s hs
  have ht := Icc_subset_Icc_right hS hs
  have hδ : 0 < span y first s (i+1) := (y i).F.δ_pos (w_pos b i) ht
  have hp : 0 < GlobalEnergy.factor α (Schauder.amplitude z (i+1))
      (span y first s (i+1)) :=
    mul_pos (RecoveryEnergy.amplitude_pos hf z (i+1)) (rpow_pos_of_pos hδ _)
  rw [abs_of_pos hp]
  exact RecoveryEnergy.factor_bound ha hu hf hg ha' hj ht

end GsqgSingular.BareTangent
