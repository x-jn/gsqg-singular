/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileResult

@[expose] public section

/-!
# Transport of the plateau and horizontal support

The vertical comparison is local to a terminal subinterval, as required
in a backward energy bootstrap. The later horizontal estimate removes
the dependence of the preliminary compact set on the regularization.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open TorusFlow (Trajectory)

variable {S a t r η : ℝ} {X : ℝ → Point} {v : Velocity} {K : ℝ≥0}

theorem vertical_displacement (hX : Trajectory S v X)
    (ht : t ∈ Icc 0 S) (hr : r ∈ Icc t S) (hη : 0 ≤ η)
    (hv : ∀ s ∈ Icc t S, ∀ x, |(v s x).2| ≤ η) :
    |(X r).2 - (X t).2| ≤ η*S := by
  have hsub : Icc t S ⊆ Icc 0 S := Icc_subset_Icc_left ht.1
  have hd (s : ℝ) (hs : s ∈ Icc t S) : HasDerivWithinAt (fun b => (X b).2)
      (v s (X s)).2 (Icc t S) s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      ((hX s (hsub hs)).mono hsub)
  have h := (convex_Icc t S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => (X s).2) (f' := fun s => (v s (X s)).2)
    hd (C := η) (fun s hs => by rw [Real.norm_eq_abs]; exact hv s hs _)
    (left_mem_Icc.mpr ht.2) hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1)] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((sub_le_self r ht.1).trans hr.2) hη)

def Margins (f : Field) : Prop :=
  (∀ x, |x.2| ≤ 85/100 → f x = 1) ∧ (∀ x, 115/100 ≤ |x.2| → f x = 0)

theorem Drift.pull_margins (h : Drift S K v) (hS : 0 ≤ S) {g : Field}
    (hg1 : ∀ x, |x.2| ≤ 86/100 → g x = 1)
    (hg0 : ∀ x, 114/100 ≤ |x.2| → g x = 0)
    (ht : t ∈ Icc 0 S) (hη : 0 ≤ η) (he : η*S ≤ 1/100)
    (hv : ∀ s ∈ Icc t S, ∀ x, |(v s x).2| ≤ η) :
    Margins (h.pull hS g t) := by
  let p : Icc 0 S := ⟨t,ht⟩
  have hy (x : Point) : abs (|(h.path p x S).2| - |x.2|) ≤ 1/100 := by
    have hd := vertical_displacement (h.path_solves p x) ht (right_mem_Icc.mpr ht.2) hη hv
    rw [show h.path p x t = x from h.path_start p x] at hd
    exact (abs_abs_sub_abs_le _ _).trans (hd.trans he)
  constructor
  · intro x hx
    rw [h.pull_apply hS g ht]
    exact hg1 _ (by linarith only [hx,(abs_le.mp (hy x)).2])
  · intro x hx
    rw [h.pull_apply hS g ht]
    exact hg0 _ (by linarith only [hx,(abs_le.mp (hy x)).1])

theorem Bounds.profile_margins {N J G : ℝ≥0} {ξ : ℝ → ℝ} {k : Point → Point} {d : Input}
    (h : Bounds S K N J G ξ k d) (ht : t ∈ Icc 0 S) (hη : 0 ≤ η) (he : η*S ≤ 1/100)
    (hg1 : ∀ x, |x.2| ≤ 86/100 → d.g x = 1)
    (hg0 : ∀ x, 114/100 ≤ |x.2| → d.g x = 0)
    (hv : ∀ s ∈ Icc t S, ∀ x, |(velocity d.V d.ν ξ k d.Wb h.profile s x).2| ≤ η) :
    Margins (h.profile t) := by
  rw [h.characteristic ht]
  exact (h.velocity_drift h.admissible).pull_margins h.time hg1 hg0 ht hη he hv

variable {w χ : ℝ → ℝ} {L B R : ℝ}

theorem horizontal_displacement (hX : Trajectory S v X)
    (ht : t ∈ Icc 0 S) (hr : r ∈ Icc t S)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hR : |(X r).1| ≤ R)
    (hw : ∀ s ∈ Icc 0 S, 0 < w s)
    (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt w (-(2 * χ s) * w s) (Icc 0 S) s)
    (hratio : ∀ s ∈ Icc t S, w s ≤ w t * L)
    (hv : ∀ s ∈ Icc t S, |(v s (X s)).1 - 2 * χ s * (X s).1| ≤ B) :
    |(X t).1| ≤ L * (R + S * B) := by
  have hsub : Icc t S ⊆ Icc 0 S := Icc_subset_Icc_left ht.1
  let A (s : ℝ) := w s * ((v s (X s)).1 - 2 * χ s * (X s).1)
  have ha (s) (hs : s ∈ Icc t S) :
      HasDerivWithinAt (fun b => w b * (X b).1) (A s) (Icc t S) s := by
    have hf : HasDerivWithinAt (fun b => (X b).1) (v s (X s)).1 (Icc t S) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        ((hX s (hsub hs)).mono hsub)
    convert! ((hd s (hsub hs)).mono hsub).mul hf using 1
    unfold A
    ring
  have hwt := hw t ht
  have hc (s : ℝ) (hs : s ∈ Icc t S) : ‖A s‖ ≤ w t * L * B := by
    unfold A
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw _ (hsub hs))]
    exact mul_le_mul (hratio s hs) (hv s hs) (abs_nonneg _) (by positivity)
  have he := (convex_Icc t S).norm_image_sub_le_of_norm_hasDerivWithin_le
    ha hc hr (left_mem_Icc.mpr ht.2)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t r,
    abs_of_nonneg (sub_nonneg.mpr hr.1)] at he
  apply le_of_mul_le_mul_left _ hwt
  calc
    w t * |(X t).1| = |w t * (X t).1| := by rw [abs_mul,abs_of_pos hwt]
    _ ≤ |w t * (X t).1 - w r * (X r).1| + |w r * (X r).1| :=
      by simpa only [sub_add_cancel] using abs_add_le (w t * (X t).1 - w r * (X r).1) (w r * (X r).1)
    _ ≤ w t * L * B * S + w t * L * R := by
      rw [abs_mul (w r),abs_of_pos (hw r (hsub hr))]
      exact add_le_add
        (he.trans (mul_le_mul_of_nonneg_left ((sub_le_self r ht.1).trans hr.2) (by positivity)))
        (mul_le_mul (hratio _ hr) hR (abs_nonneg _) (by positivity))
    _ = w t * (L * (R + S * B)) := by ring

/-- The cutoff in X enters only through the young part and the nonlinear
convolution; the affine and old drifts have no horizontal support restriction. -/
theorem Difference.horizontal_support {n : ℕ} {u Wb : Path} {Y : Velocity}
    {ν ξ : ℝ → ℝ} {k : Point → Point}
    (h : Difference S v (forcing Y ν ξ k u) Wb u)
    (hu : Spatial S (n+1) u) (hv : Drift S K v)
    (ht : t ∈ Icc 0 S) (hη : 0 ≤ η) (he : η*S ≤ 1/100)
    (hver : ∀ s ∈ Icc t S, ∀ x, |(v s x).2| ≤ η)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hw : ∀ s ∈ Icc 0 S, 0 < w s)
    (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt w (-(2 * χ s) * w s) (Icc 0 S) s)
    (hratio : ∀ s ∈ Icc t S, w s ≤ w t * L)
    (hb : ∀ s ∈ Icc t S, ∀ x, |x.2| ≤ 12/10 → |(v s x).1 - 2 * χ s * x.1| ≤ B)
    (hterm : ∀ x, R < |x.1| → u S x = 0)
    (hY : ∀ s ∈ Icc 0 S, ∀ x, R < |x.1| → Y s x = 0)
    (hξ : ∀ x, R < |x| → ξ x = 0)
    {x : Point} (hx : u t x ≠ 0) (hy : |x.2| ≤ 115/100) :
    |x.1| ≤ L * (R + S * B) := by
  let p : Icc 0 S := ⟨t,ht⟩
  let X := hv.path p x
  have hX : Trajectory S v X := hv.path_solves p x
  have hi : X t = x := hv.path_start p x
  have hn : u t (X t) ≠ 0 := by rw [hi]; exact hx
  have hx' : ∃ r ∈ Icc t S, |(X r).1| ≤ R := by
    rcases h.reaches hu hX ht hn with hs|⟨r,hr,hs⟩
    · exact ⟨S,right_mem_Icc.mpr ht.2,le_of_not_gt fun hh => hs (hterm _ hh)⟩
    · refine ⟨r,hr,le_of_not_gt fun hh => hs ?_⟩
      simp [forcing,hY r ⟨ht.1.trans hr.1,hr.2⟩ _ hh, hξ _ hh]
  obtain ⟨r,hr,hr'⟩ := hx'
  rw [← hi]
  refine horizontal_displacement hX ht hr hL hB hr' hw hd hratio ?_
  intro s hs
  apply hb s hs
  have hdisp := (vertical_displacement hX ht hs hη hver).trans he
  rw [hi] at hdisp
  linarith only [hy, (abs_le.mp ((abs_abs_sub_abs_le _ _).trans hdisp)).2]

theorem vertical_support {f b : Field} (hf : Margins f) (hb : Margins b) :
    tsupport (f-b) ⊆ {x : Point | 85/100 ≤ |x.2| ∧ |x.2| ≤ 115/100} := by
  refine closure_minimal ?_ ((isClosed_le continuous_const continuous_snd.abs).inter
    (isClosed_le continuous_snd.abs continuous_const))
  intro x hx
  change (f-b) x ≠ 0 at hx
  exact ⟨le_of_not_gt fun hh => hx (by rw [Pi.sub_apply,hf.1 x hh.le,hb.1 x hh.le,sub_self]),
    le_of_not_gt fun hh => hx (by rw [Pi.sub_apply,hf.2 x hh.le,hb.2 x hh.le,sub_self])⟩

/-- Endpoints are included by closure, after proving all estimates on the
ordinary nonzero set. -/
theorem support_of_margins {f b : Field} (hf : Margins f) (hb : Margins b)
    (horiz : ∀ x, (f - b) x ≠ 0 → |x.2| ≤ 115/100 → |x.1| ≤ R) :
    tsupport (f - b) ⊆ {x : Point | |x.1| ≤ R ∧ 85/100 ≤ |x.2| ∧ |x.2| ≤ 115/100} := by
  refine closure_minimal ?_ ((isClosed_le continuous_fst.abs continuous_const).inter
    ((isClosed_le continuous_const continuous_snd.abs).inter
      (isClosed_le continuous_snd.abs continuous_const)))
  intro x hx
  change (f - b) x ≠ 0 at hx
  have he : |x.2| ≤ 115/100 :=
    le_of_not_gt fun hh => hx (by rw [Pi.sub_apply, hf.2 x hh.le, hb.2 x hh.le,sub_self])
  exact ⟨horiz x hx he,le_of_not_gt fun hh => hx (by
    rw [Pi.sub_apply,hf.1 x hh.le,hb.1 x hh.le,sub_self]),he⟩

end GsqgSingular.EarlyProfile

