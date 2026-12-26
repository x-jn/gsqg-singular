/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowChain
public import GsqgSingular.OldFieldTransition
public import GsqgSingular.FirstProfileState
public import GsqgSingular.RecoveryEnergyFirst
public import GsqgSingular.CausalObservedBudget

@[expose] public section

/-!
# Scalar inputs and old-flow outputs of a trial

The number j counts the rows under observation. The case j=n suffices
to improve closed supports. The case j=n+1 also controls the last row
when building one further layer.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale FiniteHistory
open TrialUpdate (Trials)
open FirstProfile (GraphData scalar)
open GraphLevel (signedDensity Event)
open FirstStretch (trivialFrame)
open FirstScale (waveCount)
open Causal.Observed (comparison)
set_option maxRecDepth 4096

variable {α b first B c C S c₀ K : ℝ} {ha : 1 < α} {hu : α < 2}
    {n j : ℕ} {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C}
    {y : ℕ → Stage b} {f : ℕ → ℝ}

open Stretch (wave)
open OldField (Tested)

def Chart (e : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ) (κ K₀ l q a S d f : ℝ)
    (s : ℝ → ℝ) (W : Path) : Prop :=
  (∀ t ∈ Icc 0 S, Measurable (W t) ∧ ∀ x, W t x ∈ Icc 0 1) ∧
  (∀ t ∈ Ioo 0 (min a S), ∃ E ∈ Icc 0 ((q⁻¹)^510), Tested e φ u κ 0 E (W t) d) ∧
  (∀ t ∈ Icc a S, let r := wave l⁻¹ f (s t)
    ∃ ξ E, 0 ≤ E ∧ E ≤ (l⁻¹)^40*r+(q⁻¹)^510 ∧ |ξ-κ| ≤ K₀*(l⁻¹)^30 ∧
      Tested e φ u ξ r E (W t) d)


def SeedGraph (ha : 1 < α) (hu : α < 2) (B S e D κ f : ℝ) (φ : ℝ → ℝ)
    (n : ℕ) (z : Trials Ω α b first c C) : Prop :=
  let m := waveCount α (L b 0)
  ∃ (P : ℝ) (hP : 0 < P) (β μ E : ℝ) (u : ℝ → ℂ) (F' a : Path) (Z : Event → ℝ)
    (J : ℕ → ℝ), let F := scalar hP (T b) f first (signedDensity φ) Z
    f*P = 2*π*m ∧ first = f/(m:ℝ) ∧ RecoveryEnergy.Seed ha hu B S β n z F F' ∧
    GraphData α (L b 0) P first f e D E m J φ u a Z ∧
    (∀ t ∈ Icc 0 (T b), SmoothPeriodic (F t)) ∧ Band.SmoothWave e φ (α-1) f μ u ∧
    ∀ y ∈ Band.I e, κ ≤ (u y).re

def NextGraph (α S e A κ c₀ f : ℝ) (φ : ℝ → ℝ) (p : Stage b) (i : ℕ) (W : Path) : Prop :=
  ∃ (μ : ℝ) (u : ℝ → ℂ), Band.SmoothWave e φ (α-1) f μ u ∧
    Band.JetBound e u 1 A ∧ (∀ y ∈ Band.I e, κ ≤ (u y).re) ∧
    Chart e φ u f 1 (L b (i+1)) (Q b (i+1)) (lateEntry α c₀ f i p)
      S (comparison α b i) f (TimeChange.clock (T b) (p.speed α i)) W

def Graphs (ha : 1 < α) (hu : α < 2) (B S e D A κ c₀ : ℝ) (φ : ℝ → ℝ)
    (n j : ℕ) (z : Trials Ω α b first c C) (y : ℕ → Stage b)
    (f : ℕ → ℝ) (W : ℕ → Path) : Prop :=
  (0 < j → SeedGraph ha hu B S e D κ (f 0) φ n z) ∧
  ∀ i, i+1 < j → NextGraph α S e A κ c₀ (f (i+1)) φ (y i) i (W i)

end GsqgSingular.OldFlow
end
