/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceApply
public import GsqgSingular.StripLimitMain

@[expose] public section

/-! # All-layer geometry with one choice of the trial data -/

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

open TrialUpdate (seedRule stepRule)
open RecoveryEnergy (Margins Plateaus Nested span)
open FiniteHistory (physical recovery)
open StripLimit (finiteChoices)
variable {k β D : ℝ} {R : ℕ → ℝ} {y : ℕ → Stage b}

/-- The bounds recovered on closed physical prefixes give every
rectangle, even for earlier layers of a completed truncation. -/
theorem rectangles (hf : 0 < first) (hf' : first ≤ 1) (hb : 40 ≤ b)
    (h : recovery ha hu b first D (1/2) 3 n B x (lengths y))
    (ht : ∀ S ∈ Ioc 0 (T b), physical ha hu n B x S →
      Margins ha hu B S D m n x y W ∧
        Plateaus ha hu B S n x y ∧ Nested ha hu B S n x y) :
    StripLimit.comparison ha hu b first D (1/2) n B x (lengths y) := by
  intro S hS hphys
  refine ⟨(h _ hS hphys).1,?_⟩
  rintro rfl i hi t htime
  obtain ⟨hmargin,hplateau,_⟩ := ht _ hS hphys
  refine ⟨?_,TrialUpdate.axis y i t,TrialUpdate.axis_unit y i htime,?_⟩
  · intro z hz
    apply hplateau.ball hf hf' hb le_rfl i hi t htime z
    change PV.radius z < 1/2 * span y first t i at hz
    linarith
  exact (hmargin.1 t htime i hi).2.le.trans (by norm_num)

theorem assemble_strong (ha : 1 < α) (hu : α < 2)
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
          StripLimit.comparison ha hu b first D (1/2) n B x (TrialUpdate.rowLengths o x)) :
    finiteChoices ha hu b first c C D (1/2) τ c₀ K d := by
  intro n
  refine ((eventually_gt_atTop (0:ℝ)).mono ?_).frequently
  intro B hB
  obtain ⟨s,r,f,g,hfirst,hs,hnext,he⟩ := chooseModels n B hB
  refine ⟨projectedSeed ha hu.le B n b τ (seed ha hu B n s M d H),
    projectedStep ha hu.le B n τ (moving r A m J),
    initial ha hu B n s ht ht' hf hf' hw hfirst hs,?_,?_⟩
  · intro i hi
    exact TrialChoice.next r ha hu B n hb ht ht' hf hf' hK hcap (hfit i) (hnext i hi)
  intro o ho x hx
  obtain ⟨g₀,W,hrow⟩ := at_fixed_point ho hx
  exact he o x ho hx g₀ W hrow

end GsqgSingular.TrialChoice
