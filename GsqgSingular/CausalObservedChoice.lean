/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedWave
public import GsqgSingular.TrialUpdate

@[expose] public section

/-!
# Inserting the causal projection in an uncorrected choice

A profile selection has to provide the gradient and a valid scalar
frequency. Its profile and gradient are unchanged when the projection
is inserted. Every admissible output of the resulting finite chain
retains the prefix test.
-/

noncomputable section
open Set
namespace GsqgSingular.Causal.Observed
open Scales FrameChain Schauder SmoothStability
open TrialUpdate (phased seedRule stepRule Entry)

def raw (w : Wave) : Wave := ⟨w.f,w.A,0⟩

variable {α b c C c₀ τ : ℝ} {d : WaveBounds}
  {Ω : ℕ → Window} {lo hi : ℕ → ℝ}

section
variable (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)

def projectedSeed (b τ : ℝ) (s : Trials Ω lo hi → Wave → Smooth → Prop)
    (x : Trials Ω lo hi) (w : Wave) (p : Smooth) : Prop :=
  s x (raw w) p ∧ Recovers (T b) (firstStart b τ) (tolerance b 0) (L b 0)
    (matrix ha hu B (T_pos b) n x 0) w.A w.R

def projectedStep (τ : ℝ) (r : ℕ → Trials Ω lo hi → Stage b → Wave → Smooth → Prop)
    (i : ℕ) (x : Trials Ω lo hi) (y : Stage b) (w : Wave) (p : Smooth) : Prop :=
  r i x y (raw w) p ∧ Recovers (T b) (startTime b τ (i+1)) (tolerance b (i+1)) (rate b (i+1))
    (matrix ha hu B (T_pos b) n x (i+1)) (PredictionRate.predicted y.F (y.speed α i) w.A) w.R

theorem first_choice (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    {s : Trials Ω lo hi → Wave → Smooth → Prop}
    (f : Trials Ω lo hi → ℝ) (A : Trials Ω lo hi → ℝ → MovingFrame.Mat) (p : Trials Ω lo hi → Smooth)
    (hs : seedRule Ω s (fun x => ⟨f x,A x,0⟩) p)
    (hc : Continuous fun z : Trials Ω lo hi × Time (T b) => A z.1 z.2)
    (hA : ∀ x, (⟨f x,A x,0⟩ : Wave).first d b τ) :
    firstChoice (seedRule Ω (projectedSeed ha hu B n b τ s)) d b τ := by
  obtain ⟨U,hU,h⟩ := first_wave ha hu B n ht ht' f A hc hA
  refine ⟨U,p,⟨hs.1,?_⟩,hU,fun x => (h x).2.2.1⟩
  intro x
  obtain ⟨hf,hA,_,hr⟩ := h x
  refine ⟨?_,hr⟩
  rw [raw,hf,hA]
  exact hs.2 x

theorem next_choice (hb : 40 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    {r : ℕ → Trials Ω lo hi → Stage b → Wave → Smooth → Prop} (i : ℕ)
    (h : ∀ y : Trials Ω lo hi → Stage b, Family y → (∀ x, (y x).admissible c C τ i) →
      ∃ (f : Trials Ω lo hi → ℝ) (A : Trials Ω lo hi → ℝ → MovingFrame.Mat)
        (p : Trials Ω lo hi → Smooth),
        stepRule Ω r i y (fun x => ⟨f x,A x,0⟩) p ∧
        Continuous (fun z : Trials Ω lo hi × Time (T b) => A z.1 z.2) ∧
        ∀ x, (⟨f x,A x,0⟩ : Wave).next d α τ c₀ i (y x)) :
    nextChoice (stepRule Ω (projectedStep ha hu B n τ r)) d α c C τ c₀ i := by
  intro y hy hm
  obtain ⟨f,A,p,hr,hc,hA⟩ := h y hy hm
  obtain ⟨U,hU,hw⟩ := next_wave ha hu B n hb ht ht' i y hy f A hc hA
  refine ⟨U,p,⟨hr.1,?_⟩,hU,fun x => (hw x).2.2.1⟩
  intro x
  obtain ⟨hf,hA,_,hp⟩ := hw x
  refine ⟨?_,hp⟩
  rw [raw,hf,hA]
  exact hr.2 x

end

variable {ha : 1 < α} {hu : α ≤ 2} {B : ℝ} {n : ℕ}

theorem projected_properties {s : Trials Ω lo hi → Wave → Smooth → Prop}
    {r : ℕ → Trials Ω lo hi → Stage b → Wave → Smooth → Prop}
    {o : ℕ → Entry (Trials Ω lo hi) b}
    (h : phased Ω (projectedSeed ha hu B n b τ s) (projectedStep ha hu B n τ r)
      d α c C τ c₀ n o) (x : Trials Ω lo hi) :
    projectedSeed ha hu B n b τ s x ((o 0).wave x) ((o 0).aux x) ∧
    ∀ i < n, projectedStep ha hu B n τ r i x ((o i).y x)
      ((o (i+1)).wave x) ((o (i+1)).aux x) :=
  ⟨h.1.1.2 x,fun i hi => (h.2.2.1 i hi).1.2 x⟩

end GsqgSingular.Causal.Observed
