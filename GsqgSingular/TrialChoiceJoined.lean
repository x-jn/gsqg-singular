/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceStopped
public import GsqgSingular.MovingProfileMotion

@[expose] public section

/-! # Joint tests on the same stage and every compatible physical prefix -/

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

open BareGlue (Track frameRadius JetBound)
open BareTangent (recoveredEstimate barePath)
open RecoveryEnergy (Matched Plateaus)
open LayerScale (Growth)

variable {i l : ℕ} {a S k β e C' : ℝ} {φ : ℝ → ℝ} {U V E P L' q : Path}

/-- The two paths are given in their own time variables. The earlier
path runs from 0 to a and the later one from 0 to T-a. All comparisons
below refer to the very same trial field and the original stage. -/
def joined (ha : 1 < α) (hu : α < 2) (B C' β : ℝ) (φ : ℝ → ℝ) (n l i : ℕ)
    (x : Domain α b first c C K) (p : Stage b) (_ : ℝ) (V : Path) : Prop :=
  MovingProfile.Swept α b i p V ∧
  ∃ (a : ℝ) (E P L' q U R : Path),
    0 ≤ a ∧ a ≤ T b ∧ Track a 6 E P ∧ Track (T b-a) 6 L' q ∧
    (∀ t ∈ Icc 0 a, V t = E t) ∧ (∀ t ∈ Icc 0 (T b-a), V (t+a) = L' t) ∧
    Track (T b) 6 U R ∧ U 0 = (fun z => Band.b φ z.2) ∧
    (∀ t ∈ Icc 0 (T b), ∀ z : Point, |z.2| ≤ 1/2 → U t z = 1) ∧
    (∀ t ∈ Icc 0 (T b), finiteField α b β i U t (V t)) ∧
    ∀ (y : ℕ → Stage b), y i = p → Growth b c C' n (lengths y) → Matched n x y →
    ∀ (hi : i < n) (S : ℝ) (hS : S ∈ Ioc 0 (T b)),
      Plateaus ha hu B S n x y →
      EqOn (y i).M (matrix ha hu.le B (T_pos b) n x i) (Icc 0 S) →
      recoveredEstimate ha hu φ l B n x y hi.le hS.1 hS.2 →
      (∀ t ∈ Icc 0 a, t ≤ S → packet ha hu B n x p i l t (E t) (P t)) ∧
      (∀ t ∈ Icc 0 (T b-a), t+a ≤ S → packet ha hu B n x p i l (t+a) (L' t) (q t)) ∧
      (∀ t ∈ Icc 0 S, slow ha hu B n x p i l t (U t) (R t)) ∧
      ∀ t ∈ Icc 0 S, JetBound (3*frameRadius α b i) 7
        ((barePath ha hu φ l B n x y hi.le hS.1 hS.2 t ∘ p.F.A (w b i) t) - U t)
        (Real.exp (-400 * Q b (i+1)^l))

end GsqgSingular.TrialChoice
