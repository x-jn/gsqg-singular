/- Adapted from Jianuo Xu, StripLimitMain.lean, StripLimitSteps.lean and
   StripLimitOrderedUpdate.lean. CC BY 4.0. The support assertion remains
   attached to the very same fixed point throughout recovery. -/
module

public import GsqgSingular.StrictPeakLimit

@[expose] public section

/-! # Finite choices with the initial supports retained -/

noncomputable section
open Set Filter
namespace GsqgSingular.StrictPeak
open SmoothStability Scales LayerScale FrameChain TrialUpdate
open FiniteHistory (datum datum_bounded strip controlled physical recover_full)
open StripLimit (comparison FlatDrop EndStretch)

variable {α b first c C D r τ c₀ : ℝ} {K : ℕ → ℝ} {d : WaveBounds}
  {ha : 1 < α} {hu : α < 2}

/-- Relative to StripLimit.finiteChoices the single extra assertion is
OldFlow.Starts on the agreed finite row. The moving profile construction
already provides it through TrialInitial.Placed.starts. -/
def finiteChoices (ha : 1 < α) (hu : α < 2) (b first c C D r τ c₀ : ℝ)
    (K : ℕ → ℝ) (d : WaveBounds) : Prop :=
  let W := box b first K
  let X := Domain α b first c C K
  ∀ n : ℕ, ∃ᶠ B : ℝ in atTop,
    ∃ (s : X → Wave → Smooth → Prop) (u : ℕ → X → Stage b → Wave → Smooth → Prop),
      firstChoice (seedRule W s) d b τ ∧
      (∀ i, i+1 ≤ n → nextChoice (stepRule W u) d α c C τ c₀ i) ∧
      ∀ p : ℕ → Entry X b, phased W s u d α c C τ c₀ n p →
        ∀ x, agrees n p x →
          comparison ha hu b first D r n B x (rowLengths p x) ∧ OldFlow.Starts n x

theorem finiteChoices.forget (h : finiteChoices ha hu b first c C D r τ c₀ K d) :
    StripLimit.finiteChoices ha hu b first c C D r τ c₀ K d := by
  intro n
  refine (h n).mono fun B hB => ?_
  obtain ⟨s,u,hs,hn,hp⟩ := hB
  exact ⟨s,u,hs,hn,fun p hph x hx => (hp p hph x hx).1⟩

/-- Choose the clock first. Keep the support information from the fixed
point on which the estimates and physical solution are proved. -/
theorem fixed_row (ha : 1 < α) (hu : α < 2) (hb : 0 < b)
    (hf : 0 < first) (hf' : first ≤ 1) (hK : ∀ m, 1 ≤ K m)
    (hr : 0 < r) (hD : 0 < D) (hc' : c ≤ 1) (hC : 1 ≤ C)
    (hroom : room α b c) (hd : d.good) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    (h : finiteChoices ha hu b first c C D r τ c₀ K d) (n : ℕ) :
    ∃ (B : ℝ) (x : Domain α b first c C K) (g : Lengths),
      let q := strip ha hu.le B (T_pos b) n x
      OldFlow.Starts n x ∧ Growth b c (budget d c₀ C) n g ∧
      (∀ i ≤ n, Schauder.amplitude x i = LayerScale.amplitude α b first g i) ∧
      physical ha hu n B x (T b) ∧
      (∀ t ∈ Icc 0 (T b), controlled b first D n g q t) ∧
      EndStretch b c C τ n g ∧
      ∀ i ≤ n, ∀ t ∈ Icc 0 (T b),
        FlatDrop (q i t) (width b first g i t) (min r (1/2)) 3 := by
  let lo := lower α b first C
  let hi := upper α b first c
  obtain ⟨B₀,hB₀,hinit⟩ := datum_bounded (W := box b first K) (lo := lo) (hi := hi) n
    (FiniteHistory.threshold b first (budget d c₀ C) D lo hi n)
  obtain ⟨B,⟨s,u,hs,hn,hp⟩,hB⟩ := ((h n).and_eventually (eventually_ge_atTop B₀)).exists
  have ha' := zero_lt_one.trans ha
  obtain ⟨p,hph⟩ := exists_chain hd ha' ht ht' h₀ hl hs hn
  obtain ⟨F,hq,hamp,hF⟩ := makeUpdate ha' hb hC hroom hph
  obtain ⟨x,hx⟩ := Schauder.trial_fixed_point (box_nonempty hf hf' hK b)
    (lower_le_upper ha' hc' hC) F hq hamp
  have hagree := hF x hx
  obtain ⟨hcomp,hstart⟩ := hp p hph x hagree
  let g := rowLengths p x
  have hg : Growth b c (budget d c₀ C) n g := hph.growth_at hl x
  have hpref := hcomp.prefixEstimates hf hr hg
  have hgeom (hphys : physical ha hu n B x (T b)) (i : ℕ) (hi : i ≤ n)
      (t : ℝ) (ht : t ∈ Icc 0 (T b)) :
      FlatDrop (strip ha hu.le B (T_pos b) n x i t) (width b first g i t) (min r (1/2)) 3 :=
    ((hpref _ (right_mem_Ioc.mpr (T_pos _)) hphys).2 rfl i hi t ht).flatDrop
      (StripLimit.strip_range ha hu B (T_pos b) n x i ht) (by positivity) (hg.width hf hi ht)
  have hrec : FiniteHistory.recovery ha hu b first D (min r (1/2)) 3 n B x g := by
    intro t ht hphys
    refine ⟨(hpref t ht hphys).1,?_⟩
    rintro rfl
    exact (hgeom hphys n le_rfl _ (right_mem_Icc.mpr (T_pos _).le)).1
  obtain ⟨hphys,hctrl,_⟩ := recover_full ha hu hf hD (hB₀.trans_le hB)
    ((hinit _).trans_le hB) hg hrec
  exact ⟨B,x,g,hstart,hg,fun i hi => (hagree i hi).2,hphys,hctrl,
    StripLimit.endStretch_of_stages (y := fun i => (p i).y x)
      (fun i hi => (hph.2.1 i hi).2 x),hgeom hphys⟩

theorem from_finite_choices (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hf' : first ≤ 1) (hK : ∀ m, 1 ≤ K m)
    (hr : 0 < r) (hD : 0 < D) (hc : 0 < c) (hc' : c ≤ 1)
    (hC : 1 ≤ C) (hroom : room α b c) (hd : d.good)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    (h : finiteChoices ha hu b first c C D r τ c₀ K d) :
    ∃ (B : ℕ → ℝ) (x : ℕ → Domain α b first c C K),
      (∀ n, OldFlow.Starts n (x n)) ∧
      Limit α (T b) (fun n => datum n (x n))
        (fun n => Clock.transported ha hu.le (B n) (datum n (x n))) := by
  have hb' : 0 < b := by linarith
  choose B x g hh using fixed_row ha hu hb' hf hf' hK hr hD hc' hC hroom hd ht.le ht' h₀ hl h
  have hstart : ∀ n, OldFlow.Starts n (x n) := fun n => (hh n).1
  have hg : ∀ n, Growth b c (budget d c₀ C) n (g n) := fun n => (hh n).2.1
  have hbud := budget_pos (d := d) (c₀ := c₀) hC
  obtain ⟨he,hinit,hp,hj⟩ := StripLimit.recovered_estimates ha hu hb' hf hc hbud hD
    (box_caps hf hf' hK) (B := B) (z := x) hg (fun n => (hh n).2.2.1)
    (fun n => (hh n).2.2.2.1) (fun n => (hh n).2.2.2.2.1)
  refine ⟨B,x,hstart,of_singular ha hu.le hb' hf hstart ?_⟩
  exact StripLimit.from_lengths_ordered ha hu hb hc hbud hf
    (show 0 < min r (1/2) by positivity) (show (0:ℝ) < 3 by norm_num) hc
    (zero_lt_one.trans_le hC) ht (f := fun n => datum n (x n))
    (u := fun n => Clock.physicalVelocity ha hu.le (B n) (datum n (x n)))
    (fun n => (hh n).2.2.2.1.2) he hg (fun n => (hh n).2.2.2.2.2.1)
    hinit hp hj (fun n => (hh n).2.2.2.2.2.2)

theorem finite_reduction (ha : 1 < α) (hu : α < 2) (hd : d.good) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < Stretch.window d.hi ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ Stretch.window d.hi →
      ∀ᶠ b : ℝ in atTop, 40 ≤ b ∧ room α b c ∧ laws d α b c C τ (packetRate α c) ∧
        ∀ (first D r : ℝ) (K : ℕ → ℝ), 0 < first → first ≤ 1 → (∀ m, 1 ≤ K m) →
          0 < D → 0 < r → finiteChoices ha hu b first c C D r τ (packetRate α c) K d →
            Singularity α (T b) := by
  obtain ⟨c,C,hc,hc',hC,ht₀,hs⟩ := StripLimit.finite_reduction ha hu hd
  have h₀ := (packetRate_bounds (zero_lt_one.trans ha) hc).1
  refine ⟨c,C,hc,hc',hC,ht₀,fun τ ht ht' => ?_⟩
  have hτ : τ ≤ 1 := ht'.trans ((min_le_left _ _).trans (by norm_num))
  filter_upwards [hs τ ht ht'] with b h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro first D r K hf hf' hK hD hr hchoices
  obtain ⟨_,_,_,hl⟩ := from_finite_choices ha hu h.1 hf hf' hK hr hD hc hc' hC
    h.2.1 hd ht hτ h₀ h.2.2.1 hchoices
  exact hl.singularity

end GsqgSingular.StrictPeak
