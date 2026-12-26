/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoicePrepare

@[expose] public section

/-! # From actual model selections to the common finite trial map -/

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

open RecoveryEnergy LayerScale FiniteHistory
open TrialUpdate (seedRule stepRule)
open RecoveryEnergy.Geometry (Motion Confined)

variable {k β Λ : ℝ} {R : ℕ → ℝ}

/-- Fully quantified moving selection. The whole family of input frames
is prescribed before the choice. Only a single index is solved here. -/
def Selects (d : WaveBounds) (τ c₀ A : ℝ) (J R : ℕ → ℝ)
    (r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop) (i : ℕ) : Prop :=
  ∀ y : Domain α b first c C K → Stage b, Family y →
    (∀ x, (y x).admissible c C τ i) →
    ∃ (f : Domain α b first c C K → ℝ) (V : Domain α b first c C K → Path),
      (∀ x, Unscaled b A J (V x)) ∧
      (∀ x, High (L b i) R J (V x 0)) ∧
      Continuous (fun z : Domain α b first c C K × Point => V z.1 0 z.2) ∧
      Continuous (fun z : Domain α b first c C K × Icc 0 (T b) =>
        central α b i (V z.1) z.2) ∧
      (∀ x, (⟨f x,central α b i (V x),0⟩ : Wave).next d α τ c₀ i (y x)) ∧
      ∀ x, r i x (y x) (f x) (V x)

/-- For a fixed length and clock the frequency, graph and scalar of
each strip must be kept together. The two rules s and r can record all
the intrinsic properties of the graph selections. -/
theorem assemble (ha : 1 < α) (hu : α < 2)
    (hb : 40 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hf : 0 < first) (hf' : first ≤ 1)
    (hK : ∀ i, 1 ≤ K i) (hw : ∀ i, H i ≤ K i) (hcap : OutputBound b m R J K)
    (hfit : ∀ i, Fit (extent α b i) (blur b m i) (w b i))
    (chooseModels : ∀ (n : ℕ) (B : ℝ), 0 < B →
      ∃ (s : Domain α b first c C K → ℝ → Path → Prop)
        (r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop)
        (f : ℝ) (g : Domain α b first c C K → Path),
        FirstProfile.Assignment α b first f (1/16) M d H
          (fun x => TrialYoung.initialData ha hu.le B n (1/16) x) g ∧
        (∀ x, s x f (g x)) ∧ (∀ i < n, Selects d τ c₀ A J R r i) ∧
        ∀ (o : ℕ → Entry (Domain α b first c C K) b) (x : Domain α b first c C K),
          Projected ha hu B n s r M A m τ c₀ d H J o → agrees n o x →
          ∀ (g₀ : Path) (W : ℕ → Path), Row ha hu B n s r M A m d H J o x g₀ W →
          ∃ E : Fin 1 → ℝ → ℝ, Preparation ha hu B k m β (β+3) n x (fun i => (o i).y x) W E) :
    PreparedChoices ha hu d b first c C τ c₀ k β (β+3) m K := by
  intro n B hB
  obtain ⟨s,r,f,g,hfirst,hs,hnext,he⟩ := chooseModels n B hB
  refine ⟨projectedSeed ha hu.le B n b τ (seed ha hu B n s M d H),
    projectedStep ha hu.le B n τ (moving r A m J),
    initial ha hu B n s ht ht' hf hf' hw hfirst hs,?_,?_⟩
  · intro i hi
    exact TrialChoice.next r ha hu B n hb ht ht' hf hf' hK hcap (hfit i) (hnext i hi)
  intro o ho x hx
  obtain ⟨g₀,W,hrow⟩ := at_fixed_point ho hx
  obtain ⟨E,hE⟩ := he o x ho hx g₀ W hrow
  exact ⟨W,1,E,hE⟩

end GsqgSingular.TrialChoice
