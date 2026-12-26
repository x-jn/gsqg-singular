/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.FrameFamilies
public import GsqgSingular.LayerAmplitude
public import GsqgSingular.FiniteConstruction

@[expose] public section

/-!
# Continuous finite updates out of one-step strip choices

The initial profile and the amplitude are updated together through
the last active index. All other coordinates remain unchanged.
-/

noncomputable section
open Set Real
namespace GsqgSingular.TrialUpdate
open FrameChain LayerScale Scales SmoothStability
open Schauder (Window profile)

variable {W : ℕ → Window} {α b first c C τ c₀ : ℝ} {n i : ℕ} {d : WaveBounds}

abbrev Trials (W : ℕ → Window) (α b first c C : ℝ) :=
  Schauder.Trials W (lower α b first C) (upper α b first c)

abbrev Entry (X : Type*) (b : ℝ) := Output X (X → Smooth) b

section Rules
variable {X : Type*} [TopologicalSpace X]

def ready (w : Window) (p : X → Smooth) : Prop :=
  (∀ x, p x ∈ w.profiles) ∧ (∀ z, Continuous fun x => (p x).val z)

def seedRule (W : ℕ → Window) (s : X → Wave → Smooth → Prop)
    (U : X → Wave) (p : X → Smooth) : Prop :=
  ready (W 0) p ∧ ∀ x, s x (U x) (p x)

def stepRule (W : ℕ → Window) (r : ℕ → X → Stage b → Wave → Smooth → Prop)
    (i : ℕ) (y : X → Stage b) (U : X → Wave) (p : X → Smooth) : Prop :=
  ready (W (i+1)) p ∧ ∀ x, r i x (y x) (U x) (p x)

variable {s : X → Wave → Smooth → Prop}
  {r : ℕ → X → Stage b → Wave → Smooth → Prop}
  {o : ℕ → Entry X b}

abbrev phased (W : ℕ → Window) (s : X → Wave → Smooth → Prop)
    (r : ℕ → X → Stage b → Wave → Smooth → Prop) :=
  chain (seedRule W s) (stepRule W r)

theorem ready_at (h : phased W s r d α c C τ c₀ n o) (hi : i ≤ n) :
    ready (W i) (o i).aux := by
  cases i with
  | zero => exact h.1.1.1
  | succ j => exact (h.2.2.1 j hi).1.1

def rowLengths (o : ℕ → Entry X b) (x : X) :=
  lengths (fun i => (o i).y x)

theorem amplitude_at (hα : 0 < α) (hb : 0 < b) (hC : 1 ≤ C) (hr : room α b c)
    (h : phased W s r d α c C τ c₀ n o) (hi : i ≤ n) (x : X) :
    amplitude α b first (rowLengths o x) i ∈ Icc (lower α b first C i) (upper α b first c i) := by
  cases i with
  | zero =>
    rw [amplitude_zero]
    exact ⟨le_rfl,le_rfl⟩
  | succ j =>
    have hm := (h.2.1 j (Nat.le_of_succ_le hi)).2 x
    rw [Stage.admissible] at hm
    exact amplitude_bounds hα hb hC hr hm.grow

theorem amplitude_cont (hα : 0 < α) (h : phased W s r d α c C τ c₀ n o)
    (hi : i ≤ n) :
    Continuous fun x => amplitude α b first (rowLengths o x) i := by
  cases i with
  | zero => simp only [amplitude_zero]; exact continuous_const
  | succ j => exact (h.2.1 j (Nat.le_of_succ_le hi)).1.amplitude hα j

end Rules


variable {s : (Trials W α b first c C) → Wave → Smooth → Prop}
  {r : ℕ → (Trials W α b first c C) → Stage b → Wave → Smooth → Prop}
  {o : ℕ → Entry (Trials W α b first c C) b}

def agrees (n : ℕ) (o : ℕ → Entry (Trials W α b first c C) b) (x : (Trials W α b first c C)) : Prop :=
  ∀ i ≤ n, profile x i = (o i).aux x ∧
    Schauder.amplitude x i = amplitude α b first (rowLengths o x) i

/-- This finite update is concrete, including both coordinates of every
inactive component of the product. -/
theorem makeUpdate (hα : 0 < α) (hb : 0 < b) (hC : 1 ≤ C) (hr : room α b c)
    (h : phased W s r d α c C τ c₀ n o) :
    ∃ F : (Trials W α b first c C) → (Trials W α b first c C), (∀ i z, Continuous fun x => (profile (F x) i).val z) ∧
      (∀ i, Continuous fun x => Schauder.amplitude (F x) i) ∧
      ∀ x, F x = x → agrees n o x := by
  let F : (Trials W α b first c C) → (Trials W α b first c C) := fun x =>
    (fun i => if hi : i ≤ n then ⟨_,(ready_at h hi).1 x⟩ else x.1 i,
     fun i => if hi : i ≤ n then ⟨_,amplitude_at hα hb hC hr h hi x⟩ else x.2 i)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i z
    by_cases hi : i ≤ n
    · simp only [F,profile,dite_eq_left hi]
      exact (ready_at h hi).2 z
    · simp only [F,profile,dite_eq_right hi]
      exact (Schauder.continuous_value z).comp (Schauder.continuous_profile i)
  · intro i
    by_cases hi : i ≤ n
    · simp only [F,Schauder.amplitude,dite_eq_left hi]
      exact amplitude_cont hα h hi
    · simp only [F,Schauder.amplitude,dite_eq_right hi]
      exact Schauder.continuous_amplitude _
  · intro x hx i hi
    constructor
    · apply (congrArg (fun z => profile z i) hx.symm).trans
      simp only [F,profile,dite_eq_left hi]
    · apply (congrArg (fun z => Schauder.amplitude z i) hx.symm).trans
      simp only [F,Schauder.amplitude,dite_eq_left hi]

/-- Composition with the finite prefix test. The one-step choices do
not require input profiles at any later index to be fixed. -/
theorem update_of_steps (hα : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hC : 1 ≤ C) (hr : room α b c) (hd : d.good)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    (hs : firstChoice (seedRule W s) d b τ)
    (hn : ∀ i, i+1 ≤ n → nextChoice (stepRule W r) d α c C τ c₀ i)
    {D a R B : ℝ}
    (hp : ∀ p : ℕ → Entry (Trials W α b first c C) b, phased W s r d α c C τ c₀ n p →
      ∀ x, agrees n p x → FiniteHistory.recovery hα hu b first D a R n B x (rowLengths p x)) :
    FiniteHistory.update hα hu b first c (budget d c₀ C) D a R W
      (lower α b first C) (upper α b first c) n B := by
  have ha := zero_lt_one.trans hα
  obtain ⟨p,hp'⟩ := exists_chain hd ha ht ht' h₀ hl hs hn
  obtain ⟨F,hFc,hFa,hF⟩ := makeUpdate ha hb hC hr hp'
  refine ⟨F,hFc,hFa,fun x hx => ⟨rowLengths p x,hp'.growth_at hl x,?_,hp p hp' x (hF x hx)⟩⟩
  exact fun i hi => (hF x hx i hi).2

end GsqgSingular.TrialUpdate
