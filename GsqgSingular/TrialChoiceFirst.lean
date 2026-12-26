/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialSource
public import GsqgSingular.CausalObservedChoice
public import GsqgSingular.FirstProfileAssignment
public import GsqgSingular.TrialClosure

@[expose] public section

/-!
# The first trial uses the actual initial state and central velocity

The common derivative window can be enlarged after the first-strip cap
has been chosen. Its enlargement also changes the input space.
-/

noncomputable section
open Set
namespace GsqgSingular.TrialChoice
open Scales FrameChain SmoothStability Causal.Observed
open TrialUpdate (Domain seedRule box box_mem)

variable {α b first c C τ M f : ℝ} {d : WaveBounds} {K J : ℕ → ℝ}

theorem wider {X : Type*} [TopologicalSpace X] {p : X → Smooth} (hf : 0 < first)
    (hf' : first ≤ 1) (hK : ∀ k, J k ≤ K k)
    (h : TrialUpdate.ready (box b first J 0) p) :
    TrialUpdate.ready (box b first K 0) p := by
  refine ⟨?_,h.2⟩
  intro x
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (box_mem hf hf' _).mp (h.1 x)
  exact (box_mem hf hf' _).mpr ⟨h₁,h₂,h₃,fun v => (h₄ v).trans (hK _)⟩

variable (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
  (R : Domain α b first c C K → ℝ → Path → Prop)

def seed (M : ℝ) (d : WaveBounds) (J : ℕ → ℝ)
    (x : Domain α b first c C K) (v : Wave) (p : Smooth) : Prop :=
  ∃ g : Path, FirstProfile.State α b first v.f (1/16) M d J
    (TrialYoung.initialData ha hu.le B n (1/16) x) g ∧
    p.val = g 0 ∧ v.A = FirstProfile.matrix α first g ∧ R x v.f g

theorem initial (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hf : 0 < first) (hf' : first ≤ 1)
    (hK : ∀ k, J k ≤ K k) {g : Domain α b first c C K → Path}
    (h : FirstProfile.Assignment α b first f (1/16) M d J
      (fun x => TrialYoung.initialData ha hu.le B n (1/16) x) g)
    (hr : ∀ x, R x f (g x)) :
    firstChoice (seedRule (box b first K)
      (projectedSeed ha hu.le B n b τ (seed ha hu B n R M d J))) d b τ := by
  refine first_choice ha hu.le B n ht ht' (fun _ => f)
    (fun x => FirstProfile.matrix α first (g x)) (FirstProfile.snapshot h.state)
    ⟨wider hf hf' hK h.ready,?_⟩ h.continuous (fun x => (h.state x).first τ)
  exact fun x => ⟨g x,h.state x,rfl,rfl,hr x⟩

end GsqgSingular.TrialChoice
