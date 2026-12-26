/- Adapted from Jianuo Xu, TrialChoiceStrong.lean. CC BY 4.0.
   Keep Placed.starts from the fixed point of precisely this row. -/
module

public import GsqgSingular.TrialChoiceStrong
public import GsqgSingular.CausalObservedModels
public import GsqgSingular.StrictPeakChoices
public import GsqgSingular.StrictPeakFit

@[expose] public section

/-! # Retaining the initial supports at the fixed point -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.StrictPeak
open TrialChoice
open Scales FrameChain SmoothStability StripMollify TrialInitial Causal.Observed
open TrialUpdate (Domain Entry box phased agrees)

variable {α b first c C τ c₀ m A M D : ℝ} {d : WaveBounds}
  {K H J R : ℕ → ℝ}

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
  exact ⟨he o x ho hx g₀ W hrow,hrow.placed.starts⟩

/-- `TrialChoice.assembled_models` supplies the last argument. Its
recovery and rectangle tests are at the same fixed point as the supports. -/
theorem choices_of_models (ha : 1 < α) (hu : α < 2)
    (hb : 40 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hf : 0 < first) (hf' : first ≤ 1)
    (hK : ∀ i, 1 ≤ K i) (hw : ∀ i, H i ≤ K i) (hcap : OutputBound b m R J K)
    (hfit : ∀ i, Fit (extent α b i) (blur b m i) (w b i))
    (h : Diagonal.Models ha hu d b first c C D τ c₀ M A m K H J R) :
    finiteChoices ha hu b first c C D (1/2) τ c₀ K d := by
  apply StrictPeak.assemble_strong (M := M) (A := A) ha hu hb ht ht' hf hf' hK hw hcap hfit
  intro n B hB
  obtain ⟨s,r,f,g,hg,h₁,h₂,h₃⟩ := h n B hB
  refine ⟨s,r,f,g,hg,h₁,h₂,?_⟩
  intro o x ho hx g₀ W hrow
  obtain ⟨hrec,hrect⟩ := h₃ o x ho hx g₀ W hrow
  exact TrialChoice.rectangles hf hf' hb hrec hrect

/-- No limit assumption is needed in the finite model interface. -/
theorem from_models (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hf' : first ≤ 1) (hK : ∀ i, 1 ≤ K i)
    (hw : ∀ i, H i ≤ K i) (hcap : OutputBound b m R J K)
    (hm : 0 ≤ m)
    (hD : 0 < D) (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C)
    (hroom : LayerScale.room α b c) (hd : d.good)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    (h : Diagonal.Models ha hu d b first c C D τ c₀ M A m K H J R) :
    ∃ (B : ℕ → ℝ) (x : ℕ → Domain α b first c C K),
      (∀ n, OldFlow.Starts n (x n)) ∧
      Limit α (T b) (fun n => FiniteHistory.datum n (x n))
        (fun n => Clock.transported ha hu.le (B n) (FiniteHistory.datum n (x n))) :=
  from_finite_choices ha hu hb hf hf' hK (by norm_num) hD hc hc' hC hroom hd ht ht' h₀ hl
    (choices_of_models ha hu hb ht.le ht' hf hf' hK hw hcap (fits_at ha hu hb hm) h)

end GsqgSingular.StrictPeak
