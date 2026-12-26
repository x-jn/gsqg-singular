/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileTime
public import GsqgSingular.LateProfileRead
public import GsqgSingular.LateIterationDeriv
public import GsqgSingular.SlowGraphSamples

@[expose] public section

/-!
# Reading the final lattice paths on the common physical clock

The same row supplies the differentiated graph and the continuous
coefficient path. Only the latter is padded to the common interval.
-/

noncomputable section
open Set
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters project_cont)
open TimeChange (freq clock Change)
open StripTimes (q)
open GraphLevel (Event)
open LateProfile.Lattice (sheet combined_samples)
open LateProfile.Plane (Samples)
open Horizontal.Capped (Grid)
open Horizontal.VerticalJet (domain)
open LateIteration (Row Tracked)
open LateGraph (Moving)
open SlowGraph (Profile Prepared continuous_slice)

set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {b e τ c C₀ K : ℝ} {i m w : ℕ} {a : Parameters}
  {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
  {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
  {F : RowFamily a b i X} {G : Grid} {D : X → Moving}

abbrev commonTimes (l : ℝ) := Icc (-(q l ^ 2)) 0

def onClock (α : ℝ) (i : ℕ) (Y : X → Stage b) (x : X) :=
  clock (T b) ((Y x).speed α i)

def corrected (Zb : X → Event → ℝ) (v : X → ℝ → ℝ)
    (U : ∀ x, Row (D x) G K (domain e) w) (x : X) :=
  LateProfile.Primitive.graph (Zb x) (sheet (v x) (U x).u)

theorem Timed.sample_clock (ht : Timed a C₀ c τ b m i Y θ P F) :
    Continuous fun z : X × Icc (0:ℝ) 1 => onClock a.α i Y z.1 (sampleTime F z) := by
  have hmem (z : X × Icc (0:ℝ) 1) : sampleTime F z ∈ Icc 0 (T b) :=
    Icc_subset_Icc_left (F.endTime z.1).1 (sampleTime_mem F z)
  have he : ClockContinuity.vel a.α (q (L b i)*H b i) (fun x => (Y x).F) =
      fun x => (Y x).speed a.α i := by
    rw [PacketBudget.q_scales,← H_succ]
    rfl
  have h := ht.2.2.1.change.clock
  rw [he] at h
  exact h.comp (continuous_fst.prodMk ((sampleTime_cont F).subtype_mk hmem))

set_option maxHeartbeats 900000 in
theorem Timed.graph_samples
    (ht : Timed a C₀ c τ b m i Y θ P F) (hw : 0 < w)
    {Zb : X → Event → ℝ} {U : ∀ x, Row (D x) G K (domain e) w}
    (hclock : ∀ x, Change (F.S x) (T b) ((Y x).speed a.α i))
    (hq : ∀ x, (D x).Q = q (L b i))
    (hs : ∀ x, (D x).a = onClock a.α i Y x (F.S x))
    (hd : ∀ x, (U x).Derivatives)
    (hr : Tracked (commonTimes (L b i)) (Q := D) (fun x => (U x).v))
    (hb : Samples e (fun z : X × Icc (0:ℝ) 1 => TimeChange.freq F.f (T b) (Y z.1).F.g)
      (sampleTime F) (fun z => Zb z.1)) :
    Samples e (fun z : X × Icc (0:ℝ) 1 => TimeChange.freq F.f (T b) (Y z.1).F.g)
      (sampleTime F) (fun z => corrected (D := D) Zb (onClock a.α i Y) U z.1) := by
  let A := X × Icc (0:ℝ) 1
  have hmem (z : A) : onClock a.α i Y z.1 (sampleTime F z) ∈ Icc (D z.1).a 0 := by
    rw [hs]
    change _ ∈ TimeChange.span (F.S z.1) (T b) ((Y z.1).speed a.α i)
    rw [← (hclock z.1).onto]
    exact mem_image_of_mem _ (sampleTime_mem F z)
  have hall (z : A) :
      onClock a.α i Y z.1 (sampleTime F z) ∈ commonTimes (L b i) := by
    have h := (D z.1).start
    rw [hq] at h
    exact Icc_subset_Icc_left h (hmem z)
  refine combined_samples (Q := fun z : A => D z.1)
    (u := fun z => (U z.1).u) (v := fun z => (U z.1).v)
    (b := fun z => Zb z.1) (s := sampleTime F) (I := commonTimes (L b i))
    (σ := fun z => onClock a.α i Y z.1)
    (lam := fun z => TimeChange.freq F.f (T b) (Y z.1).F.g)
    hw hmem (fun z => (hd z.1).1) ?_ hall ht.sample_clock ht.sample_frequency hb
  exact Continuous.comp hr continuous_fst

end GsqgSingular.MovingProfile
end
