/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedJoint
public import GsqgSingular.TrialChoiceStrong
public import GsqgSingular.CausalObservedModels
public import GsqgSingular.TrialChoicePrefix
public import GsqgSingular.TrialInitialRows

@[expose] public section

/-!
# Recovering a singular tangent from the actual model assignments

The final matrix equality is obtained by the causal projection.
The model tests use the margin, plateau and nesting conditions.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.Causal.Observed.Diagonal

open Scales FrameChain SmoothStability TrialInitial TrialChoice StripMollify
open RecoveryEnergy (Margins Plateaus Nested)
open TrialUpdate (Domain Entry box agrees box_nonempty box_caps phased rowLengths makeUpdate)
open FiniteHistory (datum_bounded threshold recover_full strip)

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {α b first c C τ c₀ D m A P M β : ℝ} {d : WaveBounds}
  {K H J R : ℕ → ℝ}

/-- A common sequence of rows with a fixed height cap, initial support
and all the conclusions of physical recovery. -/
def Selected (α b : ℝ) : Prop :=
  ∃ (first c C : ℝ) (K : ℕ → ℝ) (x : ℕ → Domain α b first c C K),
    (∀ n, OldFlow.Starts n (x n)) ∧ Prepared x

theorem Selected.joint (h : Selected α b) (ha : 1 < α) (hu : α ≤ 2) : Joint α b := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := h
  exact hh.joint ha hu

theorem from_models (ha : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C)
    (ht : 0 < τ) (ht' : τ ≤ Stretch.window d.hi)
    (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1) (hA : 1 ≤ A) (hm : 1 ≤ m)
    (hD : 0 < D) (P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {first M β : ℝ} {K H J R : ℕ → ℝ},
      laws d α b c C τ c₀ → 0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
      (∀ i, 1 ≤ K i) → (∀ i, H i ≤ K i) → OutputBound b m R J K →
      (∀ i, Fit (extent α b i) (blur b m i) (w b i)) →
      M ≤ 2*A → M ≤ Q b 0 ^ β →
      Models ha hu d b first c C D τ c₀ M A m K H J R → Selected α b := by
  obtain ⟨_,_,hobs⟩ := TrialChoice.observe ha hu hm hD.le hA hc d C P c₀
  filter_upwards [eventually_ge_atTop 40,hobs,joint_of_complete ha hu hd hc hC ht ht' h₀ h₀',
    LayerScale.eventual_room (zero_lt_one.trans ha) hc,radial_of_recovered ha hu hm hD.le hA]
    with b hb hobs hjoint hroom hrad first M β K H J R hl hf hf' hfloor hK hw hcap hfit hM hM' h
  obtain ⟨R₀,hR₀,hbound⟩ := hrad
  have hτ : τ ≤ 1 := ht'.trans ((min_le_left _ _).trans (by norm_num))
  have hb' : 0 < b := by linarith
  let W₀ := box b first K
  let X := Domain α b first c C K
  have hrow (n : ℕ) :
      ∃ (B : ℝ) (s : Seed W₀ α b first c C) (r : Step W₀ α b first c C)
        (o : ℕ → Entry X b) (x : X),
        phased W₀ s r d α c C τ c₀ n o ∧ agrees n o x ∧ OldFlow.Starts n x ∧ Complete ha hu B D n o x ∧
        (RecoveryEnergy.Nested ha hu B (T b) n x (fun i => (o i).y x) ∧
         RecoveryEnergy.Plateaus ha hu B (T b) n x (fun i => (o i).y x)) ∧
        RadialOn α b first R₀ n (rowLengths o x) (strip ha hu.le B (T_pos b) n x) ∧
        ∀ i ≤ n, ∀ t ∈ Icc 0 (T b),
          StripLimit.FlatDrop (strip ha hu.le B (T_pos b) n x i t)
            (LayerScale.width b first (rowLengths o x) i t) (1/2) 3 := by
    let lo := LayerScale.lower α b first C
    let hi := LayerScale.upper α b first c
    obtain ⟨B,hB,hdata⟩ := datum_bounded (W := W₀) (lo := lo) (hi := hi) n
      (threshold b first (budget d c₀ C) D lo hi n)
    obtain ⟨s,r,f,g,hfirst,hs,hnext,he⟩ := h n B ((Real.sqrt_nonneg _).trans_lt hB)
    let seed₀ : Seed W₀ α b first c C := projectedSeed ha hu.le B n b τ (TrialChoice.seed ha hu B n s M d H)
    let step₀ : Step W₀ α b first c C := projectedStep ha hu.le B n τ (TrialChoice.moving r A m J)
    have hinit := TrialChoice.initial ha hu B n s ht.le hτ hf hf' hw hfirst hs
    have hsteps (i : ℕ) (hi : i+1 ≤ n) :
        nextChoice (TrialUpdate.stepRule W₀ step₀) d α c C τ c₀ i :=
      TrialChoice.next r ha hu B n hb ht.le hτ hf hf' hK hcap (hfit i) (hnext i hi)
    have hα := zero_lt_one.trans ha
    obtain ⟨o,ho⟩ := exists_chain hd hα ht.le hτ h₀ hl hinit hsteps
    obtain ⟨F,hF,ha',hfix⟩ := makeUpdate hα hb' hC hroom ho
    obtain ⟨x,hx⟩ := Schauder.trial_fixed_point (box_nonempty hf hf' hK b)
      (LayerScale.lower_le_upper hα hc' hC) F hF ha'
    have hx' := hfix x hx
    obtain ⟨g₀,W,hrow⟩ := at_fixed_point (s := s) (r := r) (M := M) (A := A) (m := m)
      (B := B) (H := H) (J := J) ho hx'
    obtain ⟨hrec,hpre⟩ := he o x ho hx' g₀ W hrow
    have hy := ho.growth_at hl x
    obtain ⟨hp,hv,_⟩ := recover_full ha hu hf hD hB (hdata x) hy hrec
    have hT := right_mem_Ioc.mpr (T_pos b)
    obtain ⟨hmarg,hpl,hn⟩ := hpre _ hT hp
    have hbr := RecoveryEnergy.bounds_of_scores
      (z := x) (y := fun i => (o i).y x) (W := W) (n := n)
      (B := B) (D := D) (m := m) (hα := ha) (hu := hu) le_rfl hf (fun j t ht =>
      (hmarg.scores le_rfl hf j t ht).trans (by norm_num))
    have hmeas := hobs B x o hd ht.le hτ h₀ hl hf hf' hfloor ho hx' hrow hM hM'
      le_rfl hp hbr hpl hn
    have hradial := hbound hf hf' hy hbr hpl
      (fun i hi t ht => ⟨_,hrow.observed le_rfl i hi t ht⟩)
    refine ⟨B,seed₀,step₀,o,x,ho,hx',hrow.placed.starts,⟨hp,hv,(hmeas.2 n le_rfl).1⟩,
      ⟨hn,hpl⟩,hradial,?_⟩
    have hh := TrialChoice.rectangles (y := fun i => (o i).y x)
      hf hf' hb hrec hpre
    have hshape := (hh.prefixEstimates hf (by norm_num) hy _ hT hp).2 rfl
    intro i hi t htime
    have hflat := (hshape i hi t htime).flatDrop
      (StripLimit.strip_range ha hu B (T_pos b) n x i htime)
      (lt_min (by norm_num) (by norm_num)) (hy.width hf hi htime)
    simpa only [rowLengths,min_self] using hflat
  choose B s r o x hh using hrow
  refine ⟨first,c,C,K,x,fun n => (hh n).2.2.1,?_⟩
  exact hjoint (B := B) (x := x) (s := s) (r := r) (p := o) hl hf hD (box_caps hf hf' hK)
    (fun n => (hh n).1) (fun n => (hh n).2.1) (fun n => (hh n).2.2.2.1)
    (fun n => (hh n).2.2.2.2.2.2)
    (EndMap.nested_cluster (ha := ha) (hu := hu) (B := B) (x := x)
      (Y := fun n i => (o n i).y (x n)) hf hb
      (fun n => (hh n).1.growth_at hl (x n)) (fun n => (hh n).2.2.2.2.1.1))
    hf' (fun n => (hh n).2.2.2.2.1) ⟨R₀,hR₀,fun n => (hh n).2.2.2.2.2.1⟩

end GsqgSingular.Causal.Observed.Diagonal
