/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileLatticeRows
public import GsqgSingular.MovingProfileSamples

@[expose] public section

/-! # The physical profile obtained from one continuous family of lattice runs -/

noncomputable section
open Set Filter
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters project_cont)
open SmoothStability FiniteHistory
open EarlyEnergy.Stream.Joining (Run)
open TrialUpdate (Domain)
open TrialChoice (admissible_times)
open TimeChange (freq)
open StripTimes (q)
open LateGraph (Moving)
open LateIteration (Tracked)
open LateProfile.Plane (Samples)
open GraphLevel (Event)
open SlowGraph (Profile continuous_slice)

set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

variable {a : Parameters} {e c C' τ κ K b C₀ : ℝ} {N m w i p b₁ b₂ : ℕ} {φ : ℝ → ℝ}
  {P₀ : Profile a.α e N} {A : ℕ → ℝ} {hr : a.c ≤ 1}

theorem Timed.run_samples {X : Type} [TopologicalSpace X]
    {Y : X → Stage b} {θ : X → Path}
    {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
    {F : RowFamily a b i X} {D : X → Moving} {Zb : X → Event → ℝ}
    (ht : Timed a C₀ c τ b m i Y θ P F) (hw : 0 < w)
    (s : ∀ x, Run a.α e a.C a.H (L b i) (D x) w p)
    (hclock : ∀ x, TimeChange.Change (F.S x) (T b) ((Y x).speed a.α i))
    (hq : ∀ x, (D x).Q = q (L b i))
    (hs : ∀ x, (D x).a = onClock a.α i Y x (F.S x))
    (hc : ∀ x, (s x).clock = onClock a.α i Y x)
    (hr : Tracked (commonTimes (L b i)) (Q := D) (fun x => (atEnd (s x)).v))
    (hd : ∀ x, (atEnd (s x)).Derivatives)
    (hb : Samples e (fun z : X × Icc (0:ℝ) 1 => TimeChange.freq F.f (T b) (Y z.1).F.g)
      (sampleTime F) (fun z => Zb z.1)) :
    Samples e (fun z : X × Icc (0:ℝ) 1 => TimeChange.freq F.f (T b) (Y z.1).F.g)
      (sampleTime F) (fun z => (s z.1).graph (Zb z.1)) := by
  let Z := corrected (D := D) Zb (onClock a.α i Y) (fun x => atEnd (s x))
  have he : (fun x => (s x).graph (Zb x)) = Z := by
    funext x
    rw [Run.graph,Run.iterate,hc]
    rfl
  simp only [show ∀ x, (s x).graph (Zb x) = Z x from congrFun he]
  exact ht.graph_samples (D := D) (U := fun x => atEnd (s x)) hw
    hclock hq hs hd hr hb

theorem raw_of_lattice (hc : 0 < c) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hw : 0 < w) (h : LatticeRows a c C' τ e κ K φ m P₀ A w p b₁ b₂ hr) :
    Raw a c C' τ e κ K φ m P₀ A := by
  intro C₀ hC₀
  obtain ⟨Dg,Q₀,R,j,B₀,r,hg,hQ,hR,hj,hB₀,hinput⟩ := h C₀ hC₀
  refine ⟨Dg,Q₀,R,j,B₀,r,hg,hQ,hR,hj,hB₀,?_⟩
  filter_upwards [hinput,admissible_times a hc ht ht'] with b hpass hb
  intro first B cap n i Y P hf hf' hwidth hB hi hY had sel bg X
  obtain ⟨f,hf₀,hrow⟩ := hpass hf hf' hwidth hB hi hY had sel bg
  refine ⟨f,hf₀,?_⟩
  intro F he htime hP Wb Zb lam size
  obtain ⟨s,hc₀,htr,hs⟩ := hrow F he htime hb
  refine ⟨fun x => (s x).graph (Zb x),?_,fun x => (hs x).2⟩
  let _ : TopologicalSpace.PseudoMetrizableSpace Smooth :=
    observe_embedding.toIsInducing.pseudoMetrizableSpace
  have hclock := (hb i).2 had (show F.f ∈ Icc a.lo a.hi by rw [he]; exact hf₀) htime
  have hslow := bg.samples_on_window (X := EarlyEnergy.project P) F (T_pos b) (project_cont P) hR hj
  refine htime.run_samples (Zb := Zb) hw s (fun x => (hclock x).rescale)
    (fun _ => rfl) (fun _ => rfl) hc₀ htr (fun x => (hs x).1) ?_
  simp only [htime.frequency] at hslow
  exact hslow

end GsqgSingular.MovingProfile
end
