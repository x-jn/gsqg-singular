/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Indefinite.lean,
   Gsqg/Forced.lean and Gsqg/GraphExistence.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   Extract the Banach-space initial and terminal value problems of ev:equation. -/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Solutions on a compact time interval

A finite chain of Picard steps works for any globally Lipschitz field with
a common constant on the interval. In the linear case the primitive of an
integrable source reduces the problem to this continuous case. Thus the
equation holds almost everywhere and the path is absolutely continuous.
All identifications are local to the prescribed interval.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open scoped NNReal

variable {a b : ℝ}

section IVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E → E} {K : ℝ≥0} {s : ℝ}

open Metric

/-- Classical time evolution, with derivatives from inside the closed interval. -/
def Curve (f : ℝ → E → E) (a b : ℝ) (X : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt X (f t (X t)) (Icc a b) t

private theorem glue {X Y : ℝ → E} (hs : s ∈ Icc a b)
    (hx : Curve f a s X) (hy : Curve f s b Y) (he : X s = Y s) :
    ∃ Z, Curve f a b Z ∧ EqOn Z X (Icc a s) ∧ EqOn Z Y (Icc s b) := by
  let Z t := if t ≤ s then X t else Y t
  have hleft : EqOn Z X (Icc a s) := fun t ht => ite_eq_left ht.2
  have hright : EqOn Z Y (Icc s b) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, show Z s = X s from ite_eq_left le_rfl, he]
    · exact ite_eq_right h.not_ge
  have dl : Curve f a s Z := by
    intro t ht
    rw [hleft ht]
    exact (hx _ ht).congr_of_mem (fun _ => @hleft _) ht
  have dr : Curve f s b Z := by
    intro t ht
    rw [hright ht]
    exact (hy _ ht).congr_of_mem (fun _ => @hright _) ht
  refine ⟨Z, ?_, hleft, hright⟩
  intro t ht
  rcases lt_trichotomy t s with h | h | h
  · refine (dl _ ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds h))) (fun _ hu => ⟨hu.1.1, le_of_lt hu.2⟩)
  · subst t
    rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
    exact (dl _ ⟨hs.1, le_rfl⟩).union (dr _ ⟨le_rfl, hs.2⟩)
  · refine (dr _ ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds h))) (fun _ hu => ⟨le_of_lt hu.2, hu.1.2⟩)

/-- Equality on the whole interval follows from equality at any one time. -/
theorem curve_unique {X Y : ℝ → E} (hf : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hx : Curve f a b X) (hy : Curve f a b Y)
    (hs : s ∈ Icc a b) (he : X s = Y s) : EqOn X Y (Icc a b) := by
  have cx : ContinuousOn X (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  have cy : ContinuousOn Y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hl : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hr : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
  apply EqOn.union
  · have hsub : Ioc a s ⊆ Ioc a b := Ioc_subset_Ioc_right hs.2
    apply ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
      (fun t ht => (hf t (Ioc_subset_Icc_self (hsub ht))).lipschitzOnWith)
      (cx.mono hl) _ (fun _ _ => mem_univ _) (cy.mono hl) _ (fun _ _ => mem_univ _) he
    · exact fun t ht => (hx t (Ioc_subset_Icc_self (hsub ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem (hsub ht))
    · exact fun t ht => (hy t (Ioc_subset_Icc_self (hsub ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem (hsub ht))
  · have hsub : Ico s b ⊆ Ico a b := Ico_subset_Ico_left hs.1
    apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun t ht => (hf t (Ico_subset_Icc_self (hsub ht))).lipschitzOnWith)
      (cx.mono hr) _ (fun _ _ => mem_univ _) (cy.mono hr) _ (fun _ _ => mem_univ _) he
    · exact fun t ht => (hx t (Ico_subset_Icc_self (hsub ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (hsub ht))
    · exact fun t ht => (hy t (Ico_subset_Icc_self (hsub ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (hsub ht))

variable [CompleteSpace E]

/-- A local time step independent of the size of the initial state. -/
private theorem local_ivp (hf : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hshort : (2 * (K : ℝ) + 1) * (b - a) ≤ 1)
    (hs : s ∈ Icc a b) (x : E) : ∃ X, Curve f a b X ∧ X s = x := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc 0)
  let R : ℝ≥0 := max ‖x‖₊ M.toNNReal
  have hMR : M ≤ (R : ℝ) := (Real.le_coe_toNNReal M).trans
    (NNReal.coe_le_coe.mpr (le_max_right _ _))
  have hXR : x ∈ closedBall (0 : E) R := by
    rw [mem_closedBall, dist_zero_right]
    exact NNReal.coe_le_coe.mpr (le_max_left ‖x‖₊ M.toNNReal)
  have hpl : IsPicardLindelof f (⟨s, hs⟩ : Icc a b) 0 (2 * R) R
      ((2 * K + 1) * R) K := by
    refine ⟨fun t ht => (hf t ht).lipschitzOnWith, fun y _ => hc y, ?_, ?_⟩
    · intro t ht y hy
      rw [mem_closedBall, dist_zero_right] at hy
      have hdist := (hf t ht).dist_le_mul_of_le (show dist y 0 ≤ ↑(2 * R) by
        rwa [dist_zero_right])
      have htri := dist_triangle (f t y) (f t 0) 0
      rw [dist_zero_right, dist_zero_right] at htri
      push_cast at hdist ⊢
      linarith [hM t ht]
    · push_cast
      have hlen : max (b - s) (s - a) ≤ b - a := max_le
        (sub_le_sub_left hs.1 b) (sub_le_sub_right hs.2 a)
      have hstep := (mul_le_mul_of_nonneg_left hlen
        (show 0 ≤ 2 * (K : ℝ) + 1 by positivity)).trans hshort
      linarith [mul_le_mul_of_nonneg_right hstep R.coe_nonneg]
  obtain ⟨X, he, hX⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hXR
  exact ⟨X, hX, he⟩

/-- Global initial or terminal value problem on an arbitrary compact interval.
No smallness condition on the operator, length, or data is imposed. -/
theorem curve_exists (hf : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hs : s ∈ Icc a b) (x : E) : ∃ X, Curve f a b X ∧ X s = x := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (K : ℝ) + 1) * (b - a))
  have h := hn.le
  clear hn
  induction n generalizing a b s x with
  | zero =>
    apply local_ivp hf hc _ hs x
    simpa using h.trans (show ((0 : ℕ) : ℝ) ≤ 1 by norm_num)
  | succ n ih =>
    by_cases hshort : (2 * (K : ℝ) + 1) * (b - a) ≤ 1
    · exact local_ivp hf hc hshort hs x
    let r := 2 * (K : ℝ) + 1
    have hr : 0 < r := by unfold r; positivity
    let m := b - 1 / r
    have hright : r * (b - m) = 1 := by
      unfold m
      rw [sub_sub_cancel, mul_one_div_cancel hr.ne']
    have hm : m ∈ Icc a b := by
      constructor
      · apply (mul_le_mul_iff_right₀ hr).mp
        change ¬ r * (b - a) ≤ 1 at hshort
        linarith
      · exact sub_le_self _ (by positivity)
    have hleft : (2 * (K : ℝ) + 1) * (m - a) ≤ n := by
      rw [Nat.cast_succ] at h
      unfold r at hright
      linarith
    have hl : Icc a m ⊆ Icc a b := Icc_subset_Icc_right hm.2
    have hu : Icc m b ⊆ Icc a b := Icc_subset_Icc_left hm.1
    have left := fun {t : ℝ} (ht : t ∈ Icc a m) (z : E) =>
      ih (fun u h => hf u (hl h)) (fun y => (hc y).mono hl) ht z hleft
    have right := fun {t : ℝ} (ht : t ∈ Icc m b) (z : E) =>
      local_ivp (fun u h => hf u (hu h)) (fun y => (hc y).mono hu) hright.le ht z
    rcases le_total s m with hsm | hms
    · obtain ⟨X, hx, ex⟩ := left ⟨hs.1, hsm⟩ x
      obtain ⟨Y, hy, ey⟩ := right ⟨le_rfl, hm.2⟩ (X m)
      obtain ⟨Z, hz, el, _⟩ := glue hm hx hy ey.symm
      exact ⟨Z, hz, (el ⟨hs.1, hsm⟩).trans ex⟩
    · obtain ⟨Y, hy, ey⟩ := right ⟨hms, hs.2⟩ x
      obtain ⟨X, hx, ex⟩ := left ⟨hm.1, le_rfl⟩ (Y m)
      obtain ⟨Z, hz, _, er⟩ := glue hm hx hy ex
      exact ⟨Z, hz, (er ⟨hms, hs.2⟩).trans ey⟩

/-- Integral form with L¹ source, in either time direction. -/
def Mild (A : ℝ → E →L[ℝ] E) (F : ℝ → E) (a b s : ℝ) (x : E) (X : ℝ → E) : Prop :=
  ContinuousOn X (Icc a b) ∧
    ∀ t ∈ Icc a b, X t = x + ∫ u in s..t, A u (X u) + F u

/-- Existence for (ev:eq), allowing any Banach space and integrable forcing.
Subtracting the primitive of F leaves a continuous vector field, so the
classical result applies even at discontinuities of F. -/
theorem mild_exists_unique {A : ℝ → E →L[ℝ] E} {F : ℝ → E}
    (hA : ContinuousOn A (Icc a b)) (hF : IntervalIntegrable F volume a b)
    (hs : s ∈ Icc a b) (x : E) :
    ∃ X, Mild A F a b s x X ∧ ∀ Y, Mild A F a b s x Y → EqOn X Y (Icc a b) := by
  let G t := ∫ u in s..t, F u
  have hG : ContinuousOn G (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hF (Icc_subset_uIcc hs)
    rwa [uIcc_of_le (hs.1.trans hs.2)] at h
  let v t y := A t (y + G t)
  obtain ⟨M, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hv (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith M.toNNReal (v t) := by
    apply LipschitzWith.of_dist_le_mul
    intro u w
    unfold v
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, add_sub_add_right_eq_sub]
    exact (A t).le_of_opNorm_le ((hm t ht).trans (Real.le_coe_toNNReal _)) _
  have hc (y) : ContinuousOn (fun t => v t y) (Icc a b) :=
    hA.clm_apply (continuousOn_const.add hG)
  obtain ⟨Z, hZ, hZs⟩ := curve_exists hv hc hs x
  have cz : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have cvel : ContinuousOn (fun t => v t (Z t)) (Icc a b) :=
    hA.clm_apply (cz.add hG)
  have hFi (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable F volume s t :=
    hF.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht))
  refine ⟨fun t => Z t + G t, ⟨cz.add hG, ?_⟩, ?_⟩
  · intro t ht
    have hsub := uIcc_subset_Icc hs ht
    have hi := (cvel.mono hsub).intervalIntegrable (μ := volume)
    have hInt : (∫ u in s..t, v u (Z u)) = Z t - Z s := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (cz.mono hsub) _ hi
      intro u hu
      have hu' : u ∈ uIcc s t := Ioo_subset_Icc_self hu
      exact ((hZ u (hsub hu')).mono hsub).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2) |>.hasDerivWithinAt
    change Z t + G t = x + ∫ u in s..t, v u (Z u) + F u
    rw [intervalIntegral.integral_add hi (hFi t ht), hInt, hZs, ← add_assoc,
      add_sub_cancel]
  · intro Y hY
    have cA := hA.clm_apply hY.1
    have hcurve : Curve v a b (fun t => Y t - G t) := by
      intro t ht
      change HasDerivWithinAt _ (A t (Y t - G t + G t)) _ _
      rw [sub_add_cancel]
      have : Fact (t ∈ Icc a b) := ⟨ht⟩
      have hint := (cA.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ := volume)
      have der : HasDerivWithinAt (fun w => x + ∫ u in s..w, A u (Y u))
          (A t (Y t)) (Icc a b) t := by
        apply HasDerivWithinAt.const_add
        exact intervalIntegral.integral_hasDerivWithinAt_right hint
          (cA.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (cA t ht)
      refine der.congr_of_mem (fun w hw => ?_) ht
      rw [hY.2 w hw, intervalIntegral.integral_add
        ((cA.mono (uIcc_subset_Icc hs hw)).intervalIntegrable (μ := volume)) (hFi w hw)]
      simp only [G, ← add_assoc, add_sub_cancel_right]
    have he : Z s = Y s - G s := by simp [G, hZs, hY.2 s hs]
    intro t ht
    exact eq_sub_iff_add_eq.mp (curve_unique hv hZ hcurve hs he ht)

end IVP

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Absolute continuity of a Banach-valued primitive by domination by the
primitive of the norm. -/
theorem primitive_ac {g : ℝ → E} {s : ℝ} (hg : IntervalIntegrable g volume a b)
    (hs : s ∈ uIcc a b) (x : E) :
    AbsolutelyContinuousOnInterval (fun t => x + ∫ u in s..t, g u) a b := by
  have h := hg.norm.absolutelyContinuousOnInterval_intervalIntegral hs
  refine squeeze_zero' ?_ ?_ h
  · exact .of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with A hA
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hu, hv⟩ := hA.1 i hi
  have hiu := hg.mono_set (uIcc_subset_uIcc hs hu)
  have hiv := hg.mono_set (uIcc_subset_uIcc hs hv)
  rw [dist_add_left, dist_eq_norm, intervalIntegral.integral_interval_sub_left hiu hiv,
    Real.dist_eq, intervalIntegral.integral_interval_sub_left hiu.norm hiv.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- Recover the a.e. differential equation and absolute continuity from
the L¹ integral equation, including moving initial points. -/
theorem mild_regularity [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {g Z : ℝ → E}
    {s : ℝ} {x : E} (hA : ContinuousOn A (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (hs : s ∈ Icc a b) (hZ : Mild A g a b s x Z) :
    AbsolutelyContinuousOnInterval Z a b ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt Z (A t (Z t) + g t) t := by
  let v := fun t => A t (Z t) + g t
  have hab := hs.1.trans hs.2
  have hv : IntervalIntegrable v volume a b :=
    ((hA.clm_apply hZ.1).intervalIntegrable_of_Icc hab).add hg
  have he : EqOn (fun t => x + ∫ u in s..t, v u) Z (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hZ.2 |> fun h t ht => (h t ht).symm
  refine ⟨(primitive_ac hv (Icc_subset_uIcc hs) x).congr he, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae
    hv.ae_hasDerivAt_integral] with t ht h
  have hm := Icc_subset_uIcc (Ioo_subset_Icc_self ht)
  have d := (h hm s (Icc_subset_uIcc hs)).const_add x
  exact d.congr_of_eventuallyEq (he.symm.eventuallyEq_of_mem
    (mem_of_superset (Icc_mem_nhds ht.1 ht.2) Icc_subset_uIcc))

end Regularity

section Evolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {a b s : ℝ}

/-- The strong initial-value problem on the whole closed time interval.
The initial time can lie anywhere in the interval. -/
def Solves (A : ℝ → X →L[ℝ] X) (g : ℝ → X) (a b s : ℝ) (x : X) (u : ℝ → X) : Prop :=
  AbsolutelyContinuousOnInterval u a b ∧ u s = x ∧
  ∀ᵐ t, t ∈ Icc a b → HasDerivAt u (A t (u t) + g t) t

/-- Identify absolutely continuous solutions with integral solutions, including
the endpoint data. This supplies uniqueness for strong solutions, without
assuming differentiability at every time. -/
theorem solves_iff_mild {A : ℝ → X →L[ℝ] X} {g u : ℝ → X} {x : X}
    (hA : ContinuousOn A (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (hs : s ∈ Icc a b) :
    Solves A g a b s x u ↔ Mild A g a b s x u := by
  have hab := hs.1.trans hs.2
  constructor
  · rintro ⟨hu, hu₀, hdu⟩
    have huc := hu.continuousOn
    rw [uIcc_of_le hab] at huc
    refine ⟨huc, ?_⟩
    let v t := A t (u t) + g t
    have hv : IntervalIntegrable v volume a b :=
      ((hA.clm_apply huc).intervalIntegrable_of_Icc hab).add hg
    have hZ := hu.sub (primitive_ac hv (Icc_subset_uIcc hs) x)
    have hd : ∀ᵐ t, t ∈ uIcc a b →
        HasDerivAt (fun t => u t - (x + ∫ r in s..t, v r)) 0 t := by
      filter_upwards [hdu, hv.ae_hasDerivAt_integral] with t ht hv' h
      have H : HasDerivAt u (v t) t := ht (by rwa [uIcc_of_le hab] at h)
      have hz := H.sub ((hv' h s (Icc_subset_uIcc hs)).const_add x)
      rw [sub_self] at hz
      exact hz
    obtain ⟨c, hc⟩ := hZ.const_of_ae_hasDerivAt_zero hd
    have hz : c = 0 := by simpa [hu₀] using (hc s (Icc_subset_uIcc hs)).symm
    intro t ht
    exact sub_eq_zero.mp ((hc t (Icc_subset_uIcc ht)).trans hz)
  · intro h
    obtain ⟨hu, hd⟩ := mild_regularity hA hg hs h
    refine ⟨hu, by simpa using h.2 s hs, ?_⟩
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hd
    exact (ae_restrict_iff' measurableSet_Icc).mp hd

theorem strong_exists_unique {A : ℝ → X →L[ℝ] X} {g : ℝ → X}
    (hA : ContinuousOn A (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (hs : s ∈ Icc a b) (x : X) :
    ∃ u, Solves A g a b s x u ∧ ∀ w, Solves A g a b s x w → EqOn u w (Icc a b) := by
  obtain ⟨u, hu, huniq⟩ := mild_exists_unique hA hg hs x
  exact ⟨u, (solves_iff_mild hA hg hs).mpr hu, fun w hw =>
    huniq w ((solves_iff_mild hA hg hs).mp hw)⟩

omit [CompleteSpace X] in
/-- The equation commutes with a continuous linear embedding into the
energy space if it intertwines the generators. Equality is local in time. -/
theorem intertwine {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ℝ → X →L[ℝ] X} {B : ℝ → Y →L[ℝ] Y} {g u : ℝ → X} {x : X}
    (ι : X →L[ℝ] Y) (hcomm : ∀ t ∈ Icc a b, ∀ z, ι (A t z) = B t (ι z))
    (hu : Solves A g a b s x u) :
    Solves B (fun t => ι (g t)) a b s (ι x) (fun t => ι (u t)) := by
  refine ⟨ι.lipschitzWith.comp_absolutelyContinuousOnInterval hu.1, congrArg ι hu.2.1, ?_⟩
  filter_upwards [hu.2.2] with t h ht
  have he := ι.hasFDerivAt.comp_hasDerivAt t (h ht)
  rw [map_add, hcomm t ht] at he
  exact he

end Evolution

end GsqgSingular.Propagator
