/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceLater
public import GsqgSingular.TrialChoiceFirst

@[expose] public section

/-! # The same model paths for all tests at a fixed point -/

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


abbrev Projected (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (s : Domain α b first c C K → ℝ → Path → Prop)
    (r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop)
    (M A m τ c₀ : ℝ) (d : WaveBounds) (H J : ℕ → ℝ) :=
  phased (box b first K)
    (projectedSeed ha hu.le B n b τ (seed ha hu B n s M d H))
    (projectedStep ha hu.le B n τ (moving r A m J)) d α c C τ c₀ n

structure Row (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (s : Domain α b first c C K → ℝ → Path → Prop)
    (r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop)
    (M A m : ℝ) (d : WaveBounds) (H J : ℕ → ℝ)
    (o : ℕ → Entry (Domain α b first c C K) b) (x : Domain α b first c C K)
    (g : Path) (W : ℕ → Path) : Prop where
  state : FirstProfile.State α b first ((o 0).wave x).f (1/16) M d H
    (TrialYoung.initialData ha hu.le B n (1/16) x) g
  initial : (Schauder.profile x 0).val = g 0
  matrix : ((o 0).wave x).A = FirstProfile.matrix α first g
  first_rule : s x ((o 0).wave x).f g
  placed : Placed m J n x W
  bounds : ∀ i < n, Unscaled b A J (W i)
  central_line : ∀ i < n, ((o (i+1)).wave x).A = central α b i (W i)
  next_rule : ∀ i < n, r i x ((o i).y x) ((o (i+1)).wave x).f (W i)

theorem at_fixed_point (p : Projected ha hu B n s r M A m τ c₀ d H J o)
    (h : agrees n o x) : ∃ g W, Row ha hu B n s r M A m d H J o x g W := by
  obtain ⟨h₀,h₁⟩ := projected_properties p x
  obtain ⟨g,hg,he,hA,hg'⟩ := h₀.1
  have hW (i : ℕ) (hi : i < n) :
      ∃ (V : Path) (v : Unscaled b A J V)
        (a : Fit (extent α b i) (blur b m i) (w b i)),
      ((o (i+1)).wave x).A = central α b i V ∧
      (Schauder.profile x (i+1)).val = (pack a v.start).val ∧
      r i x ((o i).y x) ((o (i+1)).wave x).f V := by
    obtain ⟨V,v,a,hmat,haux,hr⟩ := (h₁ i hi).1
    exact ⟨V,v,a,hmat,by rw [(h (i+1) hi).1]; exact haux,hr⟩
  choose! W hw using hW
  refine ⟨g,W,hg,?_,hA,hg',?_,?_,?_,?_⟩
  · rw [(h 0 (Nat.zero_le _)).1]
    exact he
  · intro i hi
    obtain ⟨v,a,_,hv,_⟩ := hw i hi
    exact ⟨a,v.start,hv,v.nine.mono (by decide)⟩
  · intro i hi
    obtain ⟨v,_⟩ := hw i hi
    exact v
  · intro i hi
    obtain ⟨_,_,hmat,_⟩ := hw i hi
    exact hmat
  · intro i hi
    obtain ⟨_,_,_,_,hr⟩ := hw i hi
    exact hr

theorem Row.continuous (p : Row ha hu B n s r M A m d H J o x g W) :
    RecoveryEnergy.ModelContinuous α b n W :=
  fun i hi => (p.bounds i hi).continuous.mono (Set.prod_mono (by exact Set.Subset.rfl)
    (subset_univ _))

theorem Row.observed (p : Row ha hu B n s r M A m d H J o x g W)
    {S : ℝ} (hS : S ≤ T b) :
    ∀ i < n, ∀ t ∈ Icc 0 S, LaterProfile α b A i (((o (i+1)).wave x).A t) (W i t) := by
  intro i hi t ht
  rw [p.central_line i hi]
  exact (p.bounds i hi).observed α i (Icc_subset_Icc_right hS ht)

end GsqgSingular.TrialChoice
