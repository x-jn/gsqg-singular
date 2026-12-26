/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowSelection
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Chord averages on merely measurable paths

A measurable weight may switch between the two observed velocities,
with no bound on the number of switches. The two points need not be
trajectories. Pointwise inclusion is only needed almost everywhere.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set MeasureTheory Filter MovingFrame TorusFlow

variable {S : ℝ} {U V : Velocity} {X Y : ℝ → Point} {η : ℝ → ℝ}
    {P : ℝ → Set Point}

theorem meanPath_measurable (h : Regular S U) (hx : Measurable X) (hy : Measurable Y) :
    AEStronglyMeasurable (meanPath U X Y) (volume.restrict (Icc 0 S)) := by
  let p := projIcc 0 S h.positive.le
  let L := fun z : ℝ × Point => fderiv ℝ (U (p z.1)) z.2
  have hp : Continuous (fun t : ℝ => (p t).val) :=
    continuous_subtypeVal.comp continuous_projIcc
  have hL : Continuous L := h.derivative.comp_continuous
    ((hp.comp continuous_fst).prodMk continuous_snd) (fun z => ⟨(p z.1).property,trivial⟩)
  let q := fun z : ℝ × ℝ => (z.1,AffineMap.lineMap (Y z.1) (X z.1) z.2)
  have hq : Measurable q := by
    simp only [q,AffineMap.lineMap_apply_module']
    exact measurable_fst.prodMk (measurable_snd.smul
      ((hx.comp measurable_fst).sub (hy.comp measurable_fst)) |>.add (hy.comp measurable_fst))
  have hm := (hL.stronglyMeasurable.comp_measurable hq).integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) 1))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change average (U (p t)) (X t) (Y t) = average (U t) (X t) (Y t)
  rw [show (p t).val = t from congrArg Subtype.val (projIcc_of_mem h.positive.le ht)]

def mixedMean (U V : Velocity) (X Y : ℝ → Point) (η : ℝ → ℝ) (t : ℝ) : Mat :=
  η t • meanPath U X Y t + (1-η t) • meanPath V X Y t

theorem mixedMean_measurable (hu : Regular S U) (hv : Regular S V)
    (hx : Measurable X) (hy : Measurable Y) (hη : Measurable η) :
    AEStronglyMeasurable (mixedMean U V X Y η) (volume.restrict (Icc 0 S)) :=
  (hη.aestronglyMeasurable.smul (meanPath_measurable hu hx hy)).add
    ((measurable_const.sub hη).aestronglyMeasurable.smul (meanPath_measurable hv hx hy))

theorem mixedMean_selected (hP : ∀ t ∈ Icc 0 S, Convex ℝ (P t))
    (hu : ∀ t ∈ Icc 0 S, ContinuousOn (fderiv ℝ (U t)) (P t))
    (hv : ∀ t ∈ Icc 0 S, ContinuousOn (fderiv ℝ (V t)) (P t))
    (h : ∀ᵐ t, t ∈ Icc 0 S → X t ∈ P t ∧ Y t ∈ P t ∧ η t ∈ Icc 0 1) :
    Selected (samples U V P) 0 S (mixedMean U V X Y η) := by
  filter_upwards [h] with t ht htime
  obtain ⟨hx,hy,hη⟩ := ht htime
  have h₁ : meanPath U X Y t ∈ hull (samples U V P t) :=
    average_mem (hP _ htime) hx hy (hu _ htime) (fun _ hz => Or.inl (mem_image_of_mem _ hz))
  have h₂ : meanPath V X Y t ∈ hull (samples U V P t) :=
    average_mem (hP _ htime) hx hy (hv _ htime) (fun _ hz => Or.inr (mem_image_of_mem _ hz))
  exact (convex_convexHull ℝ (samples U V P t)).closure h₁ h₂ hη.1
    (sub_nonneg.mpr hη.2) (by ring)

open Scales FrameChain LayerScale
open TrialUpdate (Trials)
open TrialWidths (TailBound)
open Causal.Observed (speed speed_solenoidal speed_regular)
open OldField (rowVelocity)

variable {α b first B c C c' C' : ℝ} {ha : 1 < α} {hu : α < 2}
    {i n : ℕ} {W : ℕ → Schauder.Window} {z : Trials W α b first c C}
    {y : ℕ → Stage b}

theorem trial_mixed (hp : FiniteHistory.physical ha hu n B z S) (hs : S ≤ T b)
    (hf : 0 < first) (hg : LayerScale.Growth b c' C' n (lengths y)) (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n) (hU : Regular S (rowVelocity ha hu B n z y i))
    (h : CommonGrowth (samples (rowVelocity ha hu B n z y i)
      (speed ha hu.le B (T_pos b) n z i) P) (y i).F.g 0 S (Q b (i+1)^5))
    (hP : ∀ t ∈ Icc 0 S, Convex ℝ (P t))
    (hx : Measurable X) (hy : Measurable Y) (hη : Measurable η)
    (hxy : ∀ᵐ t, t ∈ Icc 0 S → X t ∈ P t ∧ Y t ∈ P t ∧ η t ∈ Icc 0 1) :
    let A := mixedMean (rowVelocity ha hu B n z y i)
      (speed ha hu.le B (T_pos b) n z i) X Y η
    ∃ Φ, Fundamental A 0 S Φ ∧ ∀ u ∈ Icc 0 S, ∀ v ∈ Icc u S,
      opE (Φ u v) = opE (Φ v u) ∧ opE (Φ u v) ≤ Q b (i+1)^5 * ((y i).F.g v / (y i).F.g u) := by
  intro A
  have hV := speed_regular hp hs i
  refine trial_propagator hp hs hf hg hm he hi h (mixedMean_measurable hU hV hx hy hη)
    (mixedMean_selected hP ?_ ?_ hxy)
  · exact fun t ht => ((row_solenoidal ha hu B hf hg hm he hi
      (Icc_subset_Icc_right hs ht)).smooth.continuous_fderiv (by simp)).continuousOn
  · exact fun t ht => ((speed_solenoidal ha hu B (T_pos b) n z i
      (Icc_subset_Icc_right hs ht)).smooth.continuous_fderiv (by simp)).continuousOn

end GsqgSingular.OldFlow
end
