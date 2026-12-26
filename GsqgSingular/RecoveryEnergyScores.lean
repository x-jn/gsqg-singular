/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyInitial

@[expose] public section

/-!
# Continuous scores on the full, clocked trial history

Spatial scores measure each scaled word in the cell supremum norm. The
model score measures the error on the entire growing square.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b first c C B m D S : ℝ} {n : ℕ} {Ω : ℕ → Window}
    {z : Trials Ω α b first c C} {y : ℕ → Stage b} {W : ℕ → Path}
    {hα : 1 < α} {hu : α < 2}

def sample (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (j : ℕ) (t : ℝ) : Smooth :=
  if h : t ∈ Icc 0 (T b) then history hα hu.le B (T_pos b) n j z ⟨t,h⟩
  else Schauder.profile z j

theorem sample_eq (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    (sample hα hu B n z j t).val = strip hα hu.le B (T_pos b) n z j t := by
  rw [sample, dite_eq_left ht]
  rfl

theorem sample_continuous (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (j : ℕ) :
    ContinuousOn (sample hα hu B n z j) (Icc 0 (T b)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (history hα hu.le B (T_pos b) n j z).continuous.congr ?_
  intro t
  change _ = sample hα hu B n z j t
  rw [sample, dite_eq_left t.property]

theorem span_continuous (y : ℕ → Stage b) (first : ℝ) (j : ℕ) :
    ContinuousOn (fun t => span y first t j) (Icc 0 (T b)) := by
  cases j with
  | zero => exact continuousOn_const
  | succ i => exact fun _ ht => ((y i).F.dδ (w b i) ht).continuousWithinAt

theorem axis_continuous (y : ℕ → Stage b) (j : ℕ) :
    ContinuousOn (axis y j) (Icc 0 (T b)) := by
  cases j with
  | zero => exact continuousOn_const
  | succ i => exact fun t ht => ((y i).F.de t ht).continuousWithinAt

def jetScore (hα : 1 < α) (hu : α < 2) (B D : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (j : ℕ) (v : List Bool) (t : ℝ) : ℝ :=
  ‖(span y first t j ^ v.length) • SmoothStability.jet v (sample hα hu B n z j t)‖ /
    Q b j ^ D

theorem jetScore_continuous (hα : 1 < α) (hu : α < 2) (B D : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (j : ℕ) (v : List Bool) :
    ContinuousOn (jetScore hα hu B D n z y j v) (Icc 0 (T b)) :=
  (((span_continuous y first j).pow v.length).smul
    ((continuous_jet v).comp_continuousOn (sample_continuous hα hu B n z j))).norm.div_const _

theorem jetScore_le {j : ℕ} {t : ℝ} {v : List Bool}
    (ht : t ∈ Icc 0 (T b)) (hδ : 0 < span y first t j)
    (h : JetMargin (span y first t j) (strip hα hu.le B (T_pos b) n z j t) (Q b j ^ D))
    (hv : v.length ≤ 4) :
    jetScore hα hu B D n z y j v t ≤ 1/2 := by
  have hQ := Real.rpow_pos_of_pos (Q_pos b j) D
  rw [jetScore,div_le_iff₀ hQ,one_div,inv_mul_eq_div]
  refine (ContinuousMap.norm_le _ (half_pos hQ).le).mpr ?_
  intro x
  rw [smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (pow_nonneg hδ.le _),jet_eq,sample_eq hα hu B n z j ht]
  exact (h v hv x).le

theorem jetScore_bound {j : ℕ} {t : ℝ} {v : List Bool}
    (ht : t ∈ Icc 0 (T b)) (hδ : 0 < span y first t j)
    (h : jetScore hα hu B D n z y j v t ≤ 1) (x : Point) :
    |GlobalEnergy.jet (span y first t j) v.reverse (strip hα hu.le B (T_pos b) n z j t) x| ≤
      Q b j ^ D := by
  have hq := strip_regular hα hu.le B (T_pos b) n z j ht
  have hQ := Real.rpow_pos_of_pos (Q_pos b j) D
  rw [jetScore,div_le_iff₀ hQ,one_mul] at h
  obtain ⟨x,hx,k,rfl⟩ := Quotient.exists_cell x
  have hm := (ContinuousMap.norm_le _ hQ.le).mp h ⟨x,hx⟩
  rw [smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (pow_nonneg hδ.le _),jet_eq,sample_eq hα hu B n z j ht] at hm
  rw [(GlobalEnergy.jet_reg hq _ _).2 x k, scaled_differential hq hδ]
  exact hm


theorem integral_continuous {A : Set Point} (hA : IsCompact A) {f : Path}
    (hf : ContinuousOn f.uncurry (Icc 0 S ×ˢ A)) :
    ContinuousOn (fun t => ∫ x in A, f t x) (Icc 0 S) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod hA).exists_bound_of_continuousOn hf
  refine continuousOn_of_dominated (bound := fun _ => K) ?_ ?_
    (integrableOn_const hA.measure_lt_top.ne) ?_
  · intro t ht
    exact (ContinuousOn.uncurry_left t ht hf).aestronglyMeasurable hA.measurableSet
  · intro t ht
    filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
    exact hK (t,x) ⟨ht,hx⟩
  · filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
    exact hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,hx⟩)

def boxScore (hα : 1 < α) (hu : α < 2) (B m : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path) (i : ℕ) (t : ℝ) : ℝ :=
  discrepancy (span y first t (i+1)) (axis y (i+1) t)
    (strip hα hu.le B (T_pos b) n z (i+1) t) (W i t) (GlobalEnergy.testRadius α b i) /
      Real.exp (-(Q b (i+1) ^ m))

def ModelContinuous (α b : ℝ) (n : ℕ) (W : ℕ → Path) : Prop :=
  ∀ i, i+1 ≤ n → ContinuousOn (W i).uncurry
    (Icc 0 (T b) ×ˢ GlobalEnergy.box (GlobalEnergy.testRadius α b i))

theorem boxScore_continuous (hα : 1 < α) (hu : α < 2) (B m : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (hW : ModelContinuous α b n W)
    {i : ℕ} (hi : i+1 ≤ n) :
    ContinuousOn (boxScore hα hu B m n z y W i) (Icc 0 (T b)) := by
  let A := GlobalEnergy.box (GlobalEnergy.testRadius α b i)
  let I := Icc 0 (T b)
  let F : ℝ → MovingFrame.Mat := fun t =>
    TrialGap.axes (axis y (i+1) t) (span y first t (i+1))
  let q := strip hα hu.le B (T_pos b) n z (i+1)
  have hc : ContinuousOn F I := (span_continuous y first _).smul
    (MovingFrame.rotation.continuous.comp_continuousOn (axis_continuous y _))
  have hfst : MapsTo (Prod.fst : ℝ × Point → ℝ) (I ×ˢ A) I := fun _ h => h.1
  have hh : ContinuousOn (fun v : ℝ × Point => q v.1 (F v.1 v.2)) (I ×ˢ A) := by
    have ht := (sample_continuous hα hu B n z (i+1)).comp continuousOn_fst hfst
    have hx := (hc.comp continuousOn_fst hfst).clm_apply continuousOn_snd
    apply (TrialYoung.field_evaluation.comp_continuousOn (ht.prodMk hx)).congr
    intro v hv
    exact congrFun (sample_eq hα hu B n z (i+1) hv.1).symm (F v.1 v.2)
  have hi' := integral_continuous (S := T b) (show IsCompact A from isCompact_Icc)
    (f := fun t x => (q t (F t x) - W i t x)^2)
    (((hh.sub (hW i hi)).pow 2).congr (fun v _ => by simp [Function.uncurry]))
  exact hi'.sqrt.div_const _

end GsqgSingular.RecoveryEnergy
