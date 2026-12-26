/- Jianuo Xu, 2026. CC BY 4.0.
   The inverse-clock selection follows the local LaterStretch transition,
   adapted from Xu, x-jn/gsqg-blowup, commit
   5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.OldFlowSuccessor
public import GsqgSingular.FrameChain

@[expose] public section

/-!
# Uniform physical comparison inputs along the frame chain

No inverse-clock choice is needed in the statement. The canonical physical
entry is defined from the full clock starting at time zero.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter Real MovingFrame TimeChange StripTimes StretchClock FrameChain
set_option maxRecDepth 4096

variable {a T S H l α τ c₀ c C K : ℝ} {ν : ℝ → ℝ} {d : WaveBounds}

theorem canonical_entry (h : Ready a T S H ν) :
    entry 0 T S ν = entry a T S ν := by
  have he := h.ext.left h.entry_mem
  rw [h.at_entry] at he
  exact he

def StepBounds (d : WaveBounds) (α τ c₀ c C K l : ℝ) : Prop :=
  let L := nextScale l
  let Q := q l
  ∀ f ∈ Icc d.lo d.hi, ∀ T P p : ℝ, 1 ≤ P → Q*P ≤ Q^3 →
    T ≤ L^40 → τ*l^40/P ≤ T → p ∈ Icc 0 2 →
    ∀ {M : ℝ → Mat} (F : Frame T M) (b : ℝ → ℝ), LaterStretch.Member c C τ l P p F b →
    ∀ A R : ℝ → Mat,
      let v := TimeChange.speed α (Q*P) T F.g
      let S := FirstScale.duration c₀ f L
      LaterStretch.Input T Q L S d.shear d.lower d.upper f τ (Q*P) v A R →
      ∀ G : Frame T (EarlyStretch.update F v A R),
        FrameBounds F G (entry 0 T S v) L Q C f K (clock T v) v

set_option maxHeartbeats 600000 in
theorem eventually_step_bounds (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hα : 0 < α) (hα' : α < 2) (hτ : 0 < τ) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hk : 1 ≤ K) (hk' : 1 ≤ K*d.lo) :
    ∀ᶠ l : ℝ in atTop, StepBounds d α τ c₀ c C K l := by
  obtain ⟨hcA,hCA,hlo,hlh,hβ⟩ := hd
  have hhi := hlo.trans_le hlh
  have hw : 0 < Stretch.window d.hi := by unfold Stretch.window; positivity
  obtain ⟨K₀,κ,hu⟩ := Stretch.choose_constants hcA hCA hw
    (show 0 < max 1 (1/d.lo) by positivity) (Real.exp_pos (-1))
  have hsize := StretchClock.sizes_eventually C hβ
  have he := TimeChange.st_t hα hα' hc hC hlo hlh hτ h₀
  have hq := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_q
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 2,hsize,he,hq.eventually (gt_mem_nhds hlo),
    ht.eventually (EarlyStretch.large_scales hu h₀)] with l hl r he hq' hth
  let L := nextScale l
  let Q := q l
  intro f hf T P p hp hq₁ hT hs hprod M F b old A R v S input G
  have hdata := old.data hp hq₁ hT hs (hprod.2.trans hl)
  obtain ⟨a,ha,_,_,_,_,_,hLate⟩ := (he f hf T P F b hdata).joining
  have ha' := (sub_nonneg.mpr hs).trans ha.1.le
  have hH := mul_pos (q_pos l) (zero_lt_one.trans_le hp)
  have hf' := hlo.trans_le hf.1
  have hL : 1 ≤ L := by unfold L; linarith only [r.large]
  have hl' : 0 < l := by linarith only [hl]
  have hS : 0 ≤ S := by unfold S FirstScale.duration FirstScale.growth; positivity
  have hQ : q l ^ (-(1/2):ℝ) ≤ f :=
    le_trans (show q l ^ (-(1/2):ℝ) < d.lo from hq').le hf.1
  have hr := StretchClock.ready F hLate ha' hS hH hα hα' hf' hQ
  have hv : ContinuousOn v (Icc 0 T) :=
    continuousOn_const.mul (((show ContinuousOn F.g (Icc 0 T) from
      fun z hz => (F.dg z hz).continuousWithinAt).div_const _).rpow_const
        (fun _ _ => Or.inr hα.le))
  have hpast (u z) (hu : 0 ≤ u) (huz : u ≤ z) (hz : z ≤ T) : F.g u ≤ 2*F.g z :=
    (old.ratio _ _ hu huz hz).trans
      (mul_le_mul_of_nonneg_right hprod.2 (F.positive _ ⟨hu.trans huz,hz⟩).le)
  have hearly := hr.early input.toStrip r hdata hα hα' hpast old.size
  have hlate := StretchClock.assemble hr input.toStrip r hdata hα hα' hpast old.size
    hu hth h₀' hlo hf rfl G
  have hhalf := (EarlyStretch.transfer F G hearly hr.inv hlate r.large r.scale
    hprod.1 old.ratio).2
  have hd := (LaterStretch.input_cont F old.cont hv input.Acont).add input.Rcont
  have hclock := late_clock hr hv hL h₀' hf' hk
    (hk'.trans (mul_le_mul_of_nonneg_left hf.1 (zero_le_one.trans hk)))
  have hbw : entry 0 T S v = entry a T S v := canonical_entry hr
  rw [hbw]
  refine ⟨hr.entry_mem,hclock,old.cont,hd,hpast,hhalf,previous_height old hprod.2 hl' rfl,?_,
    early_centre G hearly,late_centre G hr hlate,?_,
    old_late_size hr input.toStrip r hp old.size,
    fun z hz => (global_speed F hr.scale hα hα' hpast hz).trans
      (mul_le_mul_of_nonneg_left hq₁ (by norm_num)),
    clock_speed_lower hr (hL.trans r.scale) hp⟩
  · intro z hz
    have hp' := (le_mul_of_one_le_left (zero_le_one.trans hp) (hL.trans r.scale)).trans hq₁
    exact (old.size _ hz).trans (mul_le_mul_of_nonneg_left hp' (zero_le_one.trans hC))
  · intro z hz
    exact hr.ext.pos z (Icc_subset_Icc_left hr.entry_mem.1 hz)

theorem StepBounds.ladder {L₁ : ℝ} {n : ℕ}
    (h : StepBounds d α τ c₀ c C K (Ladder.L L₁ n))
    (h₁ : 1 ≤ L₁) (h₈ : 8 ≤ log L₁)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) {f : ℝ} (hf : f ∈ Icc d.lo d.hi)
    {M : ℝ → Mat} {F : Frame (FirstStretch.time L₁) M} {b : ℝ → ℝ}
    (old : LaterStretch.Member c C τ (Ladder.L L₁ n) (Ladder.H L₁ n)
      (Ladder.p L₁ n) F b)
    (A R : ℝ → Mat) :
    let L := Ladder.L L₁ (n+1)
    let Q := Ladder.Q L₁ (n+1)
    let H := Ladder.H L₁ (n+1)
    let v := TimeChange.speed α H (FirstStretch.time L₁) F.g
    let S := FirstScale.duration c₀ f L
    LaterStretch.Input (FirstStretch.time L₁) Q L S d.shear d.lower d.upper f τ H v A R →
    ∀ G : Frame (FirstStretch.time L₁) (EarlyStretch.update F v A R),
      FrameBounds F G (entry 0 (FirstStretch.time L₁) S v) L Q C f K
        (clock (FirstStretch.time L₁) v) v := by
  have hL := zero_lt_one.trans_le h₁
  obtain ⟨hP,_,hq,hT⟩ := Ladder.interface_bounds h₁ n
  obtain ⟨hw,ht⟩ := Ladder.window_le_final h₈ hL hτ hτ' n
  have hp : Ladder.p L₁ n ∈ Icc (0:ℝ) 2 := by
    refine ⟨?_,Ladder.p_bound h₈ hL n⟩
    unfold Ladder.p
    exact Finset.prod_nonneg (fun i _ => add_nonneg zero_le_one (Ladder.loss_pos hL i).le)
  exact h f hf (FirstStretch.time L₁) (Ladder.H L₁ n) (Ladder.p L₁ n) hP hq hT
    (hw.trans ht) hp F b old A R

open Scales

/-- The frame information concerns the actual first wave and any adjacent
pair of stages. There is no implicit upper limit on the length of a chain. -/
def ChainBounds (d : WaveBounds) (α b c C τ c₀ K : ℝ) : Prop :=
  (∀ w : Wave, w.first d b τ → ∀ G : Frame (Scales.T b) (w.A+w.R),
    FrameBounds (FirstStretch.trivialFrame (Scales.T b)) G 0 (L b 0) (Q b 0) C w.f K
      (fun r => r-Scales.T b) (fun _ => 1)) ∧
  (∀ i : ℕ, ∀ y : Stage b, y.admissible c C τ i → ∀ w : Wave, w.next d α τ c₀ i y →
    ∀ G : Frame (Scales.T b) (w.coeff α i y),
      let S := FirstScale.duration c₀ w.f (L b (i+1))
      FrameBounds y.F G (entry 0 (Scales.T b) S (y.speed α i))
        (L b (i+1)) (Q b (i+1)) C w.f K (clock (Scales.T b) (y.speed α i)) (y.speed α i))

theorem eventually_chain_bounds (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hα : 0 < α) (hα' : α < 2) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1) (hk : 1 ≤ K) (hk' : 1 ≤ K*d.lo) :
    ∀ᶠ b : ℝ in atTop, ChainBounds d α b c C τ c₀ K := by
  have hstep := eventually_step_bounds hd hc hC hα hα' hτ h₀ h₀' hk hk'
  have hf := first_bounds_eventually hd.1 hd.2.1 hd.2.2.1
    (hd.2.2.1.trans_le hd.2.2.2.1) hk hk' (zero_le_one.trans hC)
  filter_upwards [eventually_all_L hstep,eventually_all_L hf,eventually_ge_atTop 8]
    with b hs hf hb
  have hpos : 0 < b := by linarith only [hb]
  have h₁ := (one_lt_L hpos 0).le
  have h₈ : 8 ≤ log (L b 0) := hb.trans (log_L_ge_base hpos _)
  constructor
  · intro w hw G
    exact hf 0 _ _ _ (one_le_Q _ _) hw.1 _ _ hw.2 G
  · intro i y hy w hw G
    have ho : LaterStretch.Member c C τ (Ladder.L (L b 0) i) (Ladder.H (L b 0) i)
        (Ladder.p (L b 0) i) y.F y.ref := by
      rw [(FrameChain.ladder b i).1,(FrameChain.ladder b i).2.2]
      exact hy
    have hi : StepBounds d α τ c₀ c C K (Ladder.L (L b 0) i) := by
      rw [(FrameChain.ladder b i).1]
      exact hs i
    have h := hi.ladder h₁ h₈ hτ.le hτ' hw.1 ho w.A w.R
    dsimp only at h
    rw [(FrameChain.ladder b (i+1)).1,(FrameChain.ladder b (i+1)).2.1,
      (FrameChain.ladder b (i+1)).2.2] at h
    exact h hw.2 G

end GsqgSingular.OldFlow
end
