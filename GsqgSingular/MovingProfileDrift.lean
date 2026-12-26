/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileContinuous
public import GsqgSingular.MovingProfileBase
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

/-!
# Vertical velocity on the central band

The supremum runs over the entire horizontal line. No truncation or
spatial periodicity is needed for its measurability in time.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV OldField EarlyKernel

variable {α d e C E T t : ℝ} {f : Field} {φ v : ℝ → ℝ} {W : ℝ → Field}

abbrev Inner := {z : Point // |z.2| ≤ 13/20}

local instance : Nonempty Inner := ⟨⟨0,by norm_num⟩⟩

def drift (α d : ℝ) (v : ℝ → ℝ) (W : ℝ → Field) (t : ℝ) :=
  ⨆ z : Inner, |v t * (Kd α d (W t) z.val).2|

theorem vertical_control (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d e A E : ℝ} {f : Field} {φ : ℝ → ℝ} {x : Point},
      small ≤ d → Band.Bump e φ → e ≤ 1/10 → Uniform A f → Core f →
      |x.2| ≤ 13/20 → 0 ≤ E →
      (∀ y : Point, |x.1-y.1| ≤ d → |f y - strip φ y| ≤ E) →
      |(Kd α d f x).2| ≤ C*E := by
  obtain ⟨C,hC,h⟩ := local_estimates ha hu
  refine ⟨C,hC,?_⟩
  intro d e A E f φ x hd hp he hf hc hx hE hdiff
  have hj := (h hd hf (strip_shear hp he).toUniform hc (strip_core hp he) hx hE).1
    (fun y hy => hdiff y ((norm_fst_le (x-y)).trans hy))
  have hs := (norm_snd_le _).trans hj
  rw [Prod.snd_sub,strip_vertical ha hu (small_pos.trans_le hd) hp,sub_zero,
    Real.norm_eq_abs] at hs
  exact hs

/-- An everywhere upper bound for each profile is also a bound for
its supremum. The lower inequality explicitly records boundedness. -/
theorem drift_bound (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d e A E : ℝ} {W : ℝ → Field} {φ v : ℝ → ℝ} {t : ℝ},
      small ≤ d → Band.Bump e φ → e ≤ 1/10 → Uniform A (W t) → Core (W t) →
      0 ≤ E → (∀ y, |W t y - strip φ y| ≤ E) →
      (∀ z : Inner, |v t * (Kd α d (W t) z.val).2| ≤ drift α d v W t) ∧
      0 ≤ drift α d v W t ∧ drift α d v W t ≤ C*(|v t| * E) := by
  obtain ⟨C,hC,h⟩ := vertical_control ha hu
  refine ⟨C,hC,?_⟩
  intro d e A E W φ v t hd hp he hf hc hE hdiff
  let F := fun z : Inner => |v t * (Kd α d (W t) z.val).2|
  have hh (z : Inner) : F z ≤ C*(|v t| * E) := by
    rw [show F z = |v t * (Kd α d (W t) z.val).2| from rfl,abs_mul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left
      (h hd hp he hf hc z.property hE (fun y _ => hdiff y)) (abs_nonneg _)
  have hb : BddAbove (range F) := ⟨_,forall_mem_range.mpr hh⟩
  exact ⟨le_ciSup hb,(abs_nonneg _).trans (le_ciSup hb ⟨0,by norm_num⟩),ciSup_le hh⟩

theorem scalar_coarse (hp : Band.Bump e φ) (he : e ≤ 1/10) (hf : Uniform 1 f) (z : Point) :
    |f z - strip φ z| ≤ 2 := (abs_sub _ _).trans
  (by linarith only [hf.bound z,(strip_shear hp he).bound z])

theorem drift_integrable (ha : 1 < α) (hu : α < 2) (hd : small ≤ d) (hT : 0 ≤ T)
    (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (hw : ∀ t ∈ Icc 0 T, Uniform 1 (W t)) (hc : ∀ t ∈ Icc 0 T, Core (W t))
    (hW : Continuous fun z : Icc (0:ℝ) T × Point => W z.1.val z.2)
    (hv : ContinuousOn v (Icc 0 T)) :
    IntervalIntegrable (drift α d v W) volume 0 T := by
  obtain ⟨C,hC,h⟩ := drift_bound ha hu
  have hh (t) (ht : t ∈ Icc 0 T) := h (v := v) hd hp he (hw t ht) (hc t ht) zero_le_two
    (scalar_coarse hp he (hw t ht))
  have hs : LowerSemicontinuous fun t : Icc (0:ℝ) T => drift α d v W t := by
    let F := fun (z : Inner) (t : Icc (0:ℝ) T) => |v t * (Kd α d (W t) z.val).2|
    apply lowerSemicontinuous_ciSup (f := F)
    · intro t
      exact ⟨_,forall_mem_range.mpr (hh t t.property).1⟩
    intro z
    have hm := (local_continuity (W := fun t : Icc (0:ℝ) T => W t)
      ha hu hd (fun t => hw t t.property) (fun t => hc t t.property)
      hW z.property).1
    exact ((continuousOn_iff_continuous_domRestrict.mp hv).mul hm.snd).abs.lowerSemicontinuous
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hi : IntegrableOn (fun t => C*(|v t| * 2)) (Icc 0 T) :=
    (continuousOn_const.mul (hv.abs.mul continuousOn_const)).integrableOn_Icc
  refine hi.mono' (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    hs.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (hh t ht).2.1]
  exact (hh t ht).2.2

end GsqgSingular.MovingProfile
end
