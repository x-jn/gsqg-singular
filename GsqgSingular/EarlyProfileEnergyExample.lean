/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileMotion
public import GsqgSingular.EarlyProfileNonlocal
public import GsqgSingular.EarlyEnergyResult

@[expose] public section

/-!
# A nonempty example of the full early estimate

The constants controlling the energy are allowed to depend on the
requested order. The time, trace, kernel and solution have already been
selected. The conclusion concerns a localized equation on the plane
and is independent of the later strips.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology

namespace GsqgSingular.EarlyProfile.Example
open EarlyEnergy (FrameData Stream Tuning localCb cutBound cutBound_nonneg
  oldRate_pos traceRate_pos coord localSobolev sobolev StripBound)
open GlobalEnergy (jet SupBound)
open StripTimes (q nextScale)
open PacketBudget (radius boxSize)
open PV.Convolution (taper_mem)

variable {α c C l S : ℝ} {W : Path}

def params (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (hC : 1 ≤ C) (i : ℕ) : Tuning where
  α := α
  c := c
  C := C
  B := 1
  V := 1
  m := i+6
  D := (layer_bound base_smooth base_compact (i+6+1)).choose
  G := (((i+6:ℕ):ℝ)+1)*(frequencyExponent 1 1 1+1)
  L := cutBound (i+6)
  lower := ha
  upper := hb
  decay := hc
  mass := hC
  growth := by unfold frequencyExponent; positivity
  slow := (layer_bound base_smooth base_compact (i+6+1)).choose_spec.1
  cut := cutBound_nonneg _
  order := by omega

theorem no_field (m : ℕ) {B : ℝ} (hB : 0 ≤ B) (j : Bool) :
    SupBound 1 m (coord 0 j) B := by
  have he : coord 0 j = 0 := by cases j <;> rfl
  rw [he]
  intro w hw x
  clear hw
  have hz : jet 1 w 0 = 0 := by
    induction w with
    | nil => rfl
    | cons k w ih =>
      rw [jet,ih]
      funext y
      simp [GlobalEnergy.step]
  rw [hz,Pi.zero_apply,abs_zero]
  exact hB

theorem exterior_zero {p : Tuning} (d : FrameData p 1 1 1 l) (i : ℕ) :
    (d.stream slow 0 0).Exterior p l d.S 0 0 i := by
  refine ⟨?_,fun _ _ _ _ => rfl⟩
  intro t _ x _ _ j
  change EarlyEnergy.AtPoint i x (coord (0-0) j) _
  rw [sub_zero]
  exact ⟨by have he : coord 0 j = 0 := by cases j <;> rfl
            rw [he]
            exact contDiffAt_const,
    (exp_pos _).le,fun w hw => no_field i (exp_pos _).le j w hw x⟩

theorem physical_data (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (hC : 1 ≤ C) (i : ℕ) :
    let p := params ha hb hc hC i
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData p 1 1 1 l,
      (d.stream slow 0 0).Physical p l d.S (terminal (amplitude c l)) := by
  let p := params ha hb hc hC i
  filter_upwards [eventually_gt_atTop (0:ℝ),trace_budget hc p.m,
    PacketBudget.radius_large (zero_lt_one.trans ha) hb (by norm_num : (1:ℝ) ≤ 40)
      zero_lt_one 0] with l hl hu hR d
  have hA := amplitude_mem hc hl
  rw [Real.rpow_zero,one_mul] at hR
  have hSlow : Admissible d.S slow :=
    ⟨(spatial_iff.mp (layer_spatial base_smooth d.S 1)).continuous,fun _ _ _ => taper_mem _⟩
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨layer_spatial base_smooth _ _,hSlow,?_,fun _ _ => base_even,
      fun _ _ _ h => base_one (by linarith),fun _ _ _ h => base_zero (by linarith),
      layer_transport ha hb (PacketBudget.radius_pos _ _ _) (base_smooth.of_le (by simp))
        _ _ _ _⟩
    exact fun _ _ => (layer_bound base_smooth base_compact (i+6+1)).choose_spec.2
  · exact ⟨zero_speed _ _,fun _ _ => no_field _ (oldRate_pos _ _ _).le,by simp [FrameData.stream]⟩
  · exact ⟨zero_speed _ _,fun _ _ => no_field _ (traceRate_pos _ _ _).le,
      by simp [FrameData.stream],fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  refine ⟨(terminal_smooth _).of_le (by simp),terminal_mem (Ioc_subset_Icc_self hA),
    terminal_even _,fun _ h => terminal_one _ h,fun _ h => terminal_zero _ h,
    fun _ h => terminal_match _ (hR.trans h.le),?_⟩
  change SupBound 1 p.m (terminal (amplitude c l)-layer base)
    (q l ^ (1:ℝ) * exp (-c*nextScale l))
  rw [Real.rpow_one]
  exact hu.2

/-- Quantitative statements in the coordinates of this example. -/
def Estimate (α c C l S : ℝ) (W : Path) (i : ℕ) : Prop :=
  ∀ t ∈ Icc 0 S, Margins (W t) ∧
    tsupport ((W-slow) t) ⊆
      {x : Point | |x.1| ≤ radius α 60 l/2 ∧ 85/100 ≤ |x.2| ∧ |x.2| ≤ 115/100} ∧
    sobolev i ((W-slow) t) ≤ exp (-(c/2)*nextScale l) ∧
    StripBound i (boxSize α l) (exp (-49000*PacketBudget.mass C l)) (defect α C l W t) ∧
    localCb i (boxSize α l) (defect α C l W t) +
      localSobolev i (boxSize α l) (defect α C l W t) ≤ exp (-250*PacketBudget.mass C l)

theorem realized_estimate (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (hC : 1 ≤ C) (i : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ S W, Realized α c C l S W → SmallSlope S W ∧ Estimate α c C l S W i := by
  let p := params ha hb hc hC i
  have hi : i+3 ≤ p.m := by change i+3 ≤ i+6; omega
  filter_upwards [eventually_ge_atTop (1:ℝ),physical_data ha hb hc hC i,
    FrameData.estimate (p := p) (hi := 1) (i := i) zero_lt_one le_rfl le_rfl
      rfl le_rfl hi] with l hl hp he S W h
  obtain ⟨hS,ht,had,hg,_,hr,hv,htr,hf,hcpt,hreg⟩ := h
  let d : FrameData p 1 1 1 l :=
    ⟨l^40,1,1,1,S,1,fun _ => mat l,frame l,fun _ => 1,frame_data hl,by simp,
      Ioo_subset_Icc_self hS,ht,continuousOn_const,fun _ _ => box hl⟩
  let s := d.stream slow 0 0
  obtain ⟨_,hW,hd,hu,_,hsrc⟩ := hreg p.m
  have hsol : s.Solution p l d.S (terminal (amplitude c l)) W :=
    ⟨⟨hu,hsrc,hcpt,htr,hf⟩,had,hg,fun _ h => (hr _ h).2,hv,hW,hd⟩
  have hR := he d slow 0 0 _ W 0 0 (hp d) hsol (exterior_zero d i)
  have hdef : s.residual p l W 0 0 = defect α C l W := by
    funext t x
    simp only [Stream.residual,EarlyEnergy.Input.residual,Pi.zero_apply,add_zero]
    rfl
  refine ⟨fun _ hr j y => hR.control.step hr j y,?_⟩
  intro t ht'
  refine ⟨hR.margins t ht',hR.support t ht',hR.control.small t ht' i (by omega),?_⟩
  rw [← hdef]
  have e := hR.accurate.error t ht'
  exact ⟨e,(add_le_add e.cb_le le_rfl).trans (hR.accurate.total t ht')⟩

/-- Every fixed-order bound is for the same selected solution. The
motion is nonstationary, and a trajectory carries a strictly positive
perturbation throughout the interval. -/
theorem early_example (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ y ∈ Ioo (86/100:ℝ) 1, ∃ (S : ℝ → ℝ) (W : ℝ → Path),
      (∀ᶠ l in atTop, Realized α c C l (S l) (W l) ∧
        PulsePath α c C l (S l) (W l) ∧ Motion c l (S l) (W l) ∧
        NonlocalMotion α C l (S l) y (W l) ∧
        (∀ᶠ t in 𝓝[<] (S l), 0 < ((W l)-slow) t (2,y)) ∧
        ∀ t ∈ Icc 0 (S l), ((W l)-slow) t ≠ 0 ∧
          ∃ z : Point, 1 < z.2 ∧ GlobalEnergy.step 1 true (((W l)-slow) t) z = -10 * amplitude c l) ∧
      ∀ i : ℕ, ∀ᶠ l in atTop, Estimate α c C l (S l) (W l) i := by
  obtain ⟨S,W,h⟩ := selection ha hb hc C
  obtain ⟨y,hy,hy'⟩ := nonlocal_level ha hb
  refine ⟨y,hy,S,W,?_,fun i => ?_⟩
  · filter_upwards [h,hy',eventually_gt_atTop (0:ℝ),realized_estimate ha hb hc hC 0,
      near_shear (c := c) (C := C) ha hb] with l hr hdy hl he hn
    have hv := hn _ _ hr (he _ _ hr).1
    have hp := hr.pulse_path hv
    have hmove := hdy _ _ _ _ hr
    exact ⟨hr,hp,hr.motion hl hv,hmove,hmove.spread,fun t ht =>
      ⟨hp.nonzero ht,hp.vertical_drop hr ht ((he _ _ hr).2 t ht).1⟩⟩
  filter_upwards [h,realized_estimate ha hb hc hC i] with l hl he
  exact (he _ _ hl).2

end GsqgSingular.EarlyProfile.Example
