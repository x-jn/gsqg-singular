/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceApply

@[expose] public section

/-!
# Finite model assignments before extracting a specific limit

The first and subsequent profiles belong to one chain. Their
comparison conclusions are required at the same fixed point.
-/

noncomputable section
open Set
namespace GsqgSingular.Causal.Observed.Diagonal

open Scales FrameChain TrialChoice
open RecoveryEnergy (Margins Plateaus Nested)
open TrialUpdate (Domain Entry agrees)

variable {α : ℝ}

def Models (ha : 1 < α) (hu : α < 2) (d : WaveBounds)
    (b first c C D τ c₀ M A m : ℝ) (K H J R : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (B : ℝ), 0 < B →
    ∃ (s : Domain α b first c C K → ℝ → Path → Prop)
      (r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop)
      (f : ℝ) (g : Domain α b first c C K → Path),
      FirstProfile.Assignment α b first f (1/16) M d H
        (fun x => TrialYoung.initialData ha hu.le B n (1/16) x) g ∧
      (∀ x, s x f (g x)) ∧ (∀ i < n, Selects d τ c₀ A J R r i) ∧
      ∀ (o : ℕ → Entry (Domain α b first c C K) b) (x : Domain α b first c C K),
        Projected ha hu B n s r M A m τ c₀ d H J o → agrees n o x →
        ∀ (g₀ : Path) (W : ℕ → Path), Row ha hu B n s r M A m d H J o x g₀ W →
        let y := fun i => (o i).y x
        FiniteHistory.recovery ha hu b first D (1/2) 3 n B x (lengths y) ∧
        ∀ S ∈ Ioc 0 (T b), FiniteHistory.physical ha hu n B x S →
          Margins ha hu B S D m n x y W ∧
            Plateaus ha hu B S n x y ∧ Nested ha hu B S n x y

end GsqgSingular.Causal.Observed.Diagonal
