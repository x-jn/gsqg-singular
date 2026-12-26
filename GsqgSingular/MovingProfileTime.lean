/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileFrames
public import GsqgSingular.MovingProfileStage

@[expose] public section

/-!
# The late physical time window

The normalized sampling maps are continuous even if the joining
time varies. The frequency decreases on the entire late interval.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters FrameData)
open TimeChange (longitudinal freq freq_derivative)
open StripTimes (q exponent)
open OldFlow (Crossing)

variable {b τ a α lo hi f c C C₀ : ℝ} {i m : ℕ} {p : Stage b}

theorem phase_range (hb : 8 ≤ b) (hl : 1 ≤ L b i)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hc : 0 < c) (hC : 1 ≤ C)
    (hp : p.admissible c C τ i) (hf : f ∈ Icc lo hi) (hlo : 0 < lo)
    (hjoin : Crossing α τ f i p a) :
    let I := Icc a (T b)
    let lam := TimeChange.freq f (T b) p.F.g
    let χ := longitudinal p.F
    ContDiffOn ℝ 1 lam I ∧ ContinuousOn χ I ∧
      (∀ t ∈ I, HasDerivWithinAt lam (-2 * χ t * lam t) I t) ∧
      ∀ t ∈ I, lam t ∈ Icc lo (q (L b i)^exponent α) := by
  intro I lam χ
  have hdata := PreparedYoung.stage_data hb ht ht' hp
  have ha₀ := (sub_nonneg.mpr hdata.window).trans hjoin.1.1.le
  have hi' : I ⊆ Icc 0 (T b) := Icc_subset_Icc_left ha₀
  have hm : Continuous (fun t : Icc (0:ℝ) (T b) => p.M t) :=
    continuousOn_iff_continuous_domRestrict.mp hp.cont
  have he : Continuous (fun t : Icc (0:ℝ) (T b) => p.F.e t) :=
    continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn p.F.e (Icc 0 (T b))
      from fun t h => (p.F.de t h).continuousWithinAt)
  have hχ : ContinuousOn χ (Icc 0 (T b)) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (FrameExistence.dot_continuous he (hm.clm_apply he))
  have hd (t : ℝ) (h : t ∈ I) : HasDerivWithinAt lam (-2*χ t*lam t) I t :=
    (freq_derivative (χ := χ) f (T b) (p.F.positive _ (hi' h)) (p.F.dg _ (hi' h))).mono hi'
  have hf' := hlo.trans_le hf.1
  have hT := p.F.positive _ (right_mem_Icc.mpr (T_pos b).le)
  have hmono : AntitoneOn lam I := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -2*χ t*lam t)
      (convex_Icc a (T b)) (fun t h => (hd t h).continuousWithinAt)
      (fun t h => (hd t (interior_subset h)).mono interior_subset) ?_
    intro t h
    have hx : t ∈ I := interior_subset h
    have hpos : 0 < χ t := (hdata.h2.strain_range hl hc hC hdata.scale
      (Icc_subset_Icc_left hjoin.1.1.le hx)).1
    have hlp : 0 < lam t := by
      have := p.F.positive _ (hi' hx)
      unfold lam TimeChange.freq
      positivity
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hpos.le) hlp.le
  refine ⟨stage_frequency hp ha₀ f,hχ.mono hi',hd,?_⟩
  intro t h
  have h₁ := hmono h (right_mem_Icc.mpr hjoin.1.2.le) h.2
  have h₂ := hmono (left_mem_Icc.mpr hjoin.1.2.le) h h.1
  have hfinal : lam (T b) = f := TimeChange.freq_final f hT
  have hfirst : lam a = q (L b i) ^ exponent α := by
    rw [PacketBudget.q_scales]
    exact hjoin.2
  exact ⟨hf.1.trans (hfinal.symm.le.trans h₁),h₂.trans_eq hfirst⟩

variable {X : Type} [TopologicalSpace X] {A : Parameters}
  {Y : X → Stage b} {θ : X → Path}
  {P : C(X × Icc 0 (T b), PreparedOld.Input A.α C₀ (L b i))} {Z : RowFamily A b i X}

def sampleTime (Z : RowFamily A b i X) (z : X × Icc (0:ℝ) 1) : ℝ :=
  Z.S z.1 + (T b-Z.S z.1)*z.2

theorem sampleTime_cont (Z : RowFamily A b i X) : Continuous (sampleTime Z) :=
  (Z.duration.comp continuous_fst).add
    ((continuous_const.sub (Z.duration.comp continuous_fst)).mul continuous_snd.subtypeVal)

theorem sampleTime_mem (Z : RowFamily A b i X) (z : X × Icc (0:ℝ) 1) :
    sampleTime Z z ∈ Icc (Z.S z.1) (T b) := by
  have hp := sub_nonneg.mpr (Z.endTime z.1).2
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp z.2.property.1),
    (add_le_add le_rfl (mul_le_of_le_one_right hp z.2.property.2)).trans_eq (by ring)⟩

theorem sample_frequency (Z : RowFamily A b i X) :
    Continuous (fun z : X × Icc (0:ℝ) 1 => (Z.frame z.1).lam (sampleTime Z z)) := by
  have hmem (z : X × Icc (0:ℝ) 1) : sampleTime Z z ∈ Icc 0 (T b) :=
    Icc_subset_Icc_left (Z.endTime z.1).1 (sampleTime_mem Z z)
  exact (ClockContinuity.fields (F := Z.F) (α := A.α) (H := q (L b i)*H b i)
    (f := Z.f) Z.time Z.continuous).frequency.comp
      (continuous_fst.prodMk ((sampleTime_cont Z).subtype_mk hmem))

theorem Timed.sample_frequency (h : Timed A C₀ c τ b m i Y θ P Z) :
    Continuous (fun z : X × Icc (0:ℝ) 1 =>
      TimeChange.freq Z.f (T b) (Y z.1).F.g (sampleTime Z z)) := by
  have hZ := MovingProfile.sample_frequency Z
  simpa only [h.frequency] using hZ

end GsqgSingular.MovingProfile
end
