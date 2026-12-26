/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoicePrefix
public import GsqgSingular.BareTangentYoungBounds
public import GsqgSingular.BareGlueOne
public import GsqgSingular.BareGlueDivision
public import GsqgSingular.RecoveryEnergyExterior
public import GsqgSingular.CausalObservedTrial

@[expose] public section

/-! # Local fields before and after fixing the trial -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.TrialChoice
open Scales FrameChain SmoothStability StripMollify TrialInitial Causal.Observed
open TrialUpdate (Domain Entry box phased agrees)

variable {α b first c C τ c₀ m A B M : ℝ} {n : ℕ} {d : WaveBounds}
  {K H J : ℕ → ℝ} {ha : 1 < α} {hu : α < 2}
  {s : Domain α b first c C K → ℝ → Path → Prop}
  {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
  {o : ℕ → Entry (Domain α b first c C K) b} {x : Domain α b first c C K}
  {g : Path} {W : ℕ → Path}

open BareGlue (accurate wind frameRadius)
open BareTangent (prepared)
open RecoveryEnergy (outerVelocity span)

variable {i l : ℕ} {t : ℝ} {V P : Field}

/-- Only this stage is used by the exterior transform at index i. -/
def outside (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (y : Stage b) (i : ℕ) :=
  wind y.F (w b i) (outerVelocity ha hu B n x (fun _ => y) i)

theorem outside_eq (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (y : ℕ → Stage b) (i : ℕ) :
    outside ha hu B n x (y i) i = wind (y i).F (w b i) (outerVelocity ha hu B n x y i) :=
  rfl

def packet (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (y : Stage b) (i l : ℕ) (t : ℝ) :=
  accurate α (cutoff α b i) (y.speed α i t) (frameRadius α b i) (Q b (i+1)^l)
    (outside ha hu B n x y i t + prepared ha hu B n x y i t)

def slow (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (y : Stage b) (i l : ℕ) (t : ℝ) :=
  accurate α (cutoff α b i) (y.speed α i t) (frameRadius α b i) (Q b (i+1)^l)
    (outside ha hu B n x y i t)
theorem packet.matched (hf : 0 < first) (hx : agrees n o x) (hi : i < n)
    (ht : t ∈ Icc 0 (T b))
    (h : packet ha hu B n x ((o i).y x) i l t V P) :
    let y := fun j => (o j).y x
    accurate α (cutoff α b i)
      (GlobalEnergy.factor α (Schauder.amplitude x (i+1)) (span y first t (i+1)))
      (frameRadius α b i) (Q b (i+1)^l)
      (wind (y i).F (w b i) (outerVelocity ha hu B n x y i) t +
        prepared ha hu B n x (y i) i t) V P := by
  rw [packet, speed_eq hf ht hx hi] at h
  exact h

theorem slow.matched (hf : 0 < first) (hx : agrees n o x) (hi : i < n)
    (ht : t ∈ Icc 0 (T b))
    (h : slow ha hu B n x ((o i).y x) i l t V P) :
    let y := fun j => (o j).y x
    accurate α (cutoff α b i)
      (GlobalEnergy.factor α (Schauder.amplitude x (i+1)) (span y first t (i+1)))
      (frameRadius α b i) (Q b (i+1)^l)
      (wind (y i).F (w b i) (outerVelocity ha hu B n x y i) t) V P := by
  rw [slow, speed_eq hf ht hx hi] at h
  exact h

end GsqgSingular.TrialChoice
