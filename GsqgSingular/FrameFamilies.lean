/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.FrameGrowth

@[expose] public section

/-!
# Finite iteration with a parameter

An auxiliary output of arbitrary type can travel with each wave. In the
fixed-point argument it includes the actual initial profile, and the
conditions on this output only refer to the trial and the parent stage.
-/

noncomputable section
open Set Real
namespace GsqgSingular.FrameChain
open Scales LayerScale MovingFrame

variable {X : Type*} [TopologicalSpace X] {E : Type*}
  {d : WaveBounds} {α b c C τ c₀ : ℝ} {n i : ℕ}

/-- The old matrix and its angular reference are both retained. -/
structure Output (X E : Type*) (b : ℝ) where
  y : X → Stage b
  wave : X → Wave
  aux : E

variable (init : (X → Wave) → E → Prop)
  (step : ℕ → (X → Stage b) → (X → Wave) → E → Prop)

def start (d : WaveBounds) (b τ : ℝ) (o : Output X E b) : Prop :=
  init o.wave o.aux ∧ WaveFamily b o.wave ∧
  (∀ x, (o.wave x).first d b τ) ∧
  ∃ F : ∀ x, Frame (T b) ((o.wave x).A + (o.wave x).R),
    o.y = fun x => (o.wave x).seed (b := b) (F x)

def link (d : WaveBounds) (α τ c₀ : ℝ) (i : ℕ) (o p : Output X E b) : Prop :=
  step i o.y p.wave p.aux ∧ WaveFamily b p.wave ∧
  (∀ x, (p.wave x).next d α τ c₀ i (o.y x)) ∧
  ∃ F : ∀ x, Frame (T b) ((p.wave x).coeff α i (o.y x)),
    p.y = fun x => (p.wave x).advance α i (o.y x) (F x)

def chain (d : WaveBounds) (α c C τ c₀ : ℝ) (n : ℕ) (o : ℕ → Output X E b) : Prop :=
  start init d b τ (o 0) ∧
  (∀ i ≤ n, Family (o i).y ∧ ∀ x, ((o i).y x).admissible c C τ i) ∧
  (∀ i, i+1 ≤ n → link step d α τ c₀ i (o i) (o (i+1))) ∧
  ∀ i, i+1 ≤ n → ∀ x, follows b (budget d c₀ C) i ((o i).y x).F.g ((o (i+1)).y x).F.g

def firstChoice (d : WaveBounds) (b τ : ℝ) : Prop :=
  ∃ (U : X → Wave) (e : E), init U e ∧ WaveFamily b U ∧ ∀ x, (U x).first d b τ

def nextChoice (d : WaveBounds) (α c C τ c₀ : ℝ) (i : ℕ) : Prop :=
  ∀ y : X → Stage b, Family y → (∀ x, (y x).admissible c C τ i) →
    ∃ (U : X → Wave) (e : E), step i y U e ∧ WaveFamily b U ∧
      ∀ x, (U x).next d α τ c₀ i (y x)

variable {init step}

theorem first_exists (hl : laws d α b c C τ c₀) (h : firstChoice init d b τ) :
    ∃ o : Output X E b, start init d b τ o ∧ Family o.y ∧
      ∀ x, (o.y x).admissible c C τ 0 := by
  obtain ⟨U,e,hp,hU,hd⟩ := h
  let F := fun x => Classical.choice (hl.2.2.1 (U x) (hd x)).1
  exact ⟨⟨fun x => (U x).seed (b := b) (F x),U,e⟩, ⟨hp,hU,hd,F,rfl⟩, hU.seed F,
    fun x => (hl.2.2.1 _ (hd x)).2 (F x)⟩

theorem next_exists (hd : d.good) (hα : 0 < α) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    (h : nextChoice step d α c C τ c₀ i)
    (o : Output X E b) (ho : Family o.y) (hy : ∀ x, (o.y x).admissible c C τ i) :
    ∃ p : Output X E b, link step d α τ c₀ i o p ∧ Family p.y ∧
      (∀ x, (p.y x).admissible c C τ (i+1)) ∧
      ∀ x, follows b (budget d c₀ C) i (o.y x).F.g (p.y x).F.g := by
  obtain ⟨U,e,hp,hU,hw⟩ := h o.y ho hy
  have hm := fun x => advance hd ht ht' h₀ hl (hy x) (hw x)
  let F := fun x => Classical.choice (hm x).1
  exact ⟨⟨fun x => (U x).advance α i (o.y x) (F x),U,e⟩,⟨hp,hU,hw,F,rfl⟩,
    ho.advance hα i hU F,fun x => ((hm x).2 (F x)).1,fun x => ((hm x).2 (F x)).2.2.1⟩

theorem exists_chain (hd : d.good) (hα : 0 < α) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀) (h : firstChoice init d b τ)
    (hs : ∀ i, i+1 ≤ n → nextChoice step d α c C τ c₀ i) :
    ∃ o : ℕ → Output X E b, chain init step d α c C τ c₀ n o := by
  induction n with
  | zero =>
    obtain ⟨p,hp,hc,hm⟩ := first_exists hl h
    exact ⟨fun _ => p, hp, fun i hi => by
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact ⟨hc,hm⟩, fun i hi => by omega, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨o,hi,hf,hs',hr⟩ := ih (fun i hi => hs i (Nat.le_succ_of_le hi))
    obtain ⟨p,hp,hc,hm,he⟩ :=
      next_exists hd hα ht ht' h₀ hl (hs n le_rfl) (o n) (hf n le_rfl).1 (hf n le_rfl).2
    let a : ℕ → Output X E b := fun i => if i ≤ n then o i else p
    have ha {i} (hi : i ≤ n) : a i = o i := ite_eq_left hi
    have hb : a (n+1) = p := ite_eq_right (by omega)
    refine ⟨a, by rw [ha (Nat.zero_le _)]; exact hi, ?_, ?_, ?_⟩
    · intro i hi'
      rcases le_or_gt i n with hj | hj
      · rw [ha hj]; exact hf i hj
      · obtain rfl : i = n+1 := by omega
        rw [hb]; exact ⟨hc,hm⟩
    · intro i hi'
      rw [ha (Nat.le_of_succ_le_succ hi')]
      rcases lt_or_eq_of_le (Nat.le_of_succ_le_succ hi') with hj | rfl
      · rw [ha hj]; exact hs' i hj
      · rw [hb]; exact hp
    · intro i hi'
      rw [ha (Nat.le_of_succ_le_succ hi')]
      rcases lt_or_eq_of_le (Nat.le_of_succ_le_succ hi') with hj | rfl
      · rw [ha hj]; exact hr i hj
      · rw [hb]; exact he

theorem chain.growth_at (hl : laws d α b c C τ c₀) {o : ℕ → Output X E b}
    (h : chain init step d α c C τ c₀ n o) (x : X) :
    Growth b c (budget d c₀ C) n (lengths (fun i => (o i).y x)) :=
  growth (y := fun i => (o i).y x) hl (fun i hi => (h.2.1 i hi).2 x)
    (fun i hi => h.2.2.2 i hi x)

end GsqgSingular.FrameChain
