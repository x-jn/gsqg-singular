/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingFrame
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Backwards bounds in the moving frame

The horizontal derivative is estimated after dividing by the square
of the stretch. No lower bound on the absolute scale of the stretch
enters the comparison.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.BareTangent
open MovingFrame (Frame Mat shear chi)

variable {T S a t C B D η r w : ℝ} {M : ℝ → Mat} {U : Velocity} {X : ℝ → Point}

theorem weighted_change {f f' : ℝ → ℝ} (hat : a ≤ t) (hw : 0 ≤ w)
    (hc : ContinuousOn f (Icc a t))
    (hd : ∀ s ∈ Ioo a t, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Ioo a t, w * |f' s| ≤ C) :
    w * |f a| ≤ w * |f t| + C*(t-a) := by
  rcases hat.eq_or_lt with h|h
  · simp [h]
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f f' h hc hd
  have hh := hb s hs
  rw [he, abs_div,abs_of_pos (sub_pos.mpr h),← mul_div_assoc,
    div_le_iff₀ (sub_pos.mpr h)] at hh
  have hh' : |f a| ≤ |f t| + |f t-f a| := by
    simpa [sub_sub_cancel] using abs_sub (f t) (f t-f a)
  linarith only [hh,mul_le_mul_of_nonneg_left hh' hw]

theorem ratio_sq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u ≤ 2*v) : u^2/v^2 ≤ 4 := by
  rw [div_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ hu.le h 2).trans_eq (by ring)

def StripPath (F : Frame S M) (U : Velocity) (w T : ℝ) (X : ℝ → Point) : Prop :=
  ∀ s ∈ Icc 0 T, HasDerivWithinAt X
    (F.drift s (X s) + F.residual w U s (X s)) (Icc 0 T) s

theorem StripPath.vertical {F : Frame S M} (h : StripPath F U w T X)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T)
    (he : ∀ s ∈ Ioo a t, ‖F.residual w U s (X s)‖ ≤ η) :
    |(X a).2| ≤ |(X t).2| + η*(t-a) := by
  have sub := Icc_subset_Icc ha ht
  have hc : ContinuousOn X (Icc 0 T) := fun s hs => (h _ hs).continuousWithinAt
  have hd (s) (hs : s ∈ Ioo a t) : HasDerivAt (fun r => (X r).2)
      (F.residual w U s (X s)).2 s := by
    have h' := (h _ (sub (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds (ha.trans_lt hs.1) (hs.2.trans_le ht))
    simpa [Frame.drift] using h'.hasFDerivAt.snd.hasDerivAt
  simpa using weighted_change hat zero_le_one (hc.snd.mono sub) hd
    (fun s hs => by rw [one_mul]; exact (norm_snd_le _).trans (he _ hs))

def forcing (F : Frame S M) (U : Velocity) (w : ℝ) (X : ℝ → Point) (s : ℝ) :=
  shear (M s) (F.e s)*(X s).2 + (F.residual w U s (X s)).1

theorem StripPath.normalized {F : Frame S M} (h : StripPath F U w T X)
    (hT : T ≤ S) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun v => (X v).1/(F.g v)^2)
      (forcing F U w X s/(F.g s)^2) s := by
  have hs' : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans_le hT⟩
  have hg := (F.dg s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
  have hx := ((h s (Ioo_subset_Icc_self hs)).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)).hasFDerivAt.fst.hasDerivAt
  have hx' : HasDerivAt (fun v => (X v).1)
      (2 * chi (M s) (F.e s) * (X s).1 + shear (M s) (F.e s)*(X s).2 +
        (F.residual w U s (X s)).1) s := by simpa [Frame.drift] using hx
  have hp := F.positive s (Ioo_subset_Icc_self hs')
  refine (hx'.fun_div (hg.pow 2) (pow_ne_zero _ hp.ne')).congr_deriv ?_
  unfold forcing
  norm_num
  field_simp
  ring

theorem StripPath.horizontal {F : Frame S M} (h : StripPath F U w T X)
    (hT : T ≤ S) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T)
    (hg : ∀ s ∈ Icc a t, F.g a ≤ 2*F.g s)
    (he : ∀ s ∈ Ioo a t, |forcing F U w X s| ≤ C) :
    |(X a).1| ≤ 4*|(X t).1| + 4*C*(t-a) := by
  have sub := Icc_subset_Icc ha ht
  have sub' := Icc_subset_Icc ha (ht.trans hT)
  have hc : ContinuousOn X (Icc 0 T) := fun s hs => (h _ hs).continuousWithinAt
  have hc' : ContinuousOn F.g (Icc 0 S) := fun s hs => (F.dg s hs).continuousWithinAt
  have hp (s) (hs : s ∈ Icc a t) := F.positive _ (sub' hs)
  have h₀ := hp a (left_mem_Icc.mpr hat)
  have hratio (s) (hs : s ∈ Icc a t) : F.g a^2 / F.g s^2 ≤ 4 :=
    ratio_sq h₀ (hp s hs) (hg s hs)
  have hv : ContinuousOn (fun s => (X s).1/(F.g s)^2) (Icc a t) :=
    (hc.fst.mono sub).div ((hc'.mono sub').pow 2) (fun s hs => (pow_pos (hp s hs) _).ne')
  have hnorm (x y : ℝ) : F.g a^2 * |x/y^2| = (F.g a^2/y^2)*|x| := by
    rw [abs_div,abs_of_nonneg (sq_nonneg y)]
    ring
  have hb (s) (hs : s ∈ Ioo a t) :
      F.g a^2 * |forcing F U w X s / F.g s^2| ≤ 4*C := by
    rw [hnorm]
    exact mul_le_mul (hratio s (Ioo_subset_Icc_self hs)) (he _ hs)
      (abs_nonneg _) (by norm_num)
  have h₁ := weighted_change hat (sq_nonneg (F.g a)) hv
    (fun _ hs => h.normalized hT ⟨ha.trans_lt hs.1,hs.2.trans_le ht⟩) hb
  rw [hnorm, div_self (pow_pos h₀ 2).ne', one_mul, hnorm] at h₁
  exact h₁.trans (add_le_add
    (mul_le_mul_of_nonneg_right (hratio t (right_mem_Icc.mpr hat)) (abs_nonneg _)) le_rfl)

theorem StripPath.bounds {F : Frame S M} (h : StripPath F U w T X)
    (hT : T ≤ S) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T)
    (hg : ∀ s ∈ Icc a t, F.g a ≤ 2*F.g s)
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hsmall : η*T ≤ 1/10)
    (hshear : ∀ s ∈ Ioo a t, |shear (M s) (F.e s)| ≤ B)
    (he : ∀ s ∈ Ioo a t, ‖F.residual w U s (X s)‖ ≤ η)
    (hx : |(X t).1| ≤ 4*D) (hy : |(X t).2| ≤ 1/2) :
    |(X a).1| ≤ 16*D + 4*(B+η)*T ∧ |(X a).2| ≤ 3/5 := by
  have h₂ (s) (hs : s ∈ Icc a t) : |(X s).2| ≤ 3/5 := by
    have hh := h.vertical (ha.trans hs.1) hs.2 ht
      (fun _ hr => he _ ⟨hs.1.trans_lt hr.1,hr.2⟩)
    linarith only [hh,hy,hsmall,mul_le_mul_of_nonneg_left
      (sub_le_self t (ha.trans hs.1) |>.trans ht) hη]
  have h₁ (s) (hs : s ∈ Ioo a t) : |forcing F U w X s| ≤ B+η := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((h₂ s (Ioo_subset_Icc_self hs)).trans (by norm_num))).trans (hshear s hs)
    · exact (norm_fst_le _).trans (he s hs)
  refine ⟨(h.horizontal hT ha hat ht hg h₁).trans ?_, h₂ a (left_mem_Icc.mpr hat)⟩
  exact add_le_add ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring)) (mul_le_mul_of_nonneg_left ((sub_le_self t ha).trans ht) (by positivity))

/-- The last possible exit is ruled out using only the open interval
after that exit. Nothing is assumed at a hypothetical contact point. -/
theorem StripPath.stay {F : Frame S M} (h : StripPath F U w T X)
    (hT : T ≤ S) (ht : t ∈ Icc 0 T) (hr : 1 ≤ r)
    (hg : ∀ a ∈ Icc 0 t, ∀ s ∈ Icc a t, F.g a ≤ 2*F.g s)
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hsmall : η*T ≤ 1/10)
    (hroom : 16*D + 4*(B+η)*T ≤ r/2)
    (hshear : ∀ s ∈ Icc 0 T, |shear (M s) (F.e s)| ≤ B)
    (he : ∀ s ∈ Icc 0 T, ∀ z, ‖z‖ ≤ r → ‖F.residual w U s z‖ ≤ η)
    (hx : |(X t).1| ≤ 4*D) (hy : |(X t).2| ≤ 1/2) :
    ∀ a ∈ Icc 0 t, |(X a).1| ≤ r/2 ∧ |(X a).2| ≤ 3/5 := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hgood (a) (ha : a ∈ Icc 0 t) (hh : ∀ s ∈ Ioo a t, ‖X s‖ < r) :
      |(X a).1| ≤ r/2 ∧ |(X a).2| ≤ 3/5 := by
    have hsub : Ioo a t ⊆ Icc 0 T := fun _ hs =>
      ⟨ha.1.trans hs.1.le,hs.2.le.trans ht.2⟩
    have h₁ := h.bounds hT ha.1 ha.2 ht.2 (hg _ ha) hB hη hsmall
      (fun _ hs => hshear _ (hsub hs)) (fun _ hs => he _ (hsub hs) _ (hh _ hs).le) hx hy
    exact ⟨h₁.1.trans hroom,h₁.2⟩
  have hc : ContinuousOn X (Icc 0 T) := fun s hs => (h _ hs).continuousWithinAt
  let E := {s | s ∈ Icc 0 t ∧ r ≤ ‖X s‖}
  have hE : IsClosed E := isClosed_Icc.isClosed_le continuousOn_const (hc.norm.mono sub)
  have hK : IsCompact E := isCompact_Icc.of_isClosed_subset hE (fun _ hs => hs.1)
  have hne : ¬ E.Nonempty := by
    intro hn
    obtain ⟨a,ha,hmax⟩ := hK.exists_isMaxOn hn (continuousOn_id (s := E))
    have he' (s) (hs : s ∈ Ioo a t) : ‖X s‖ < r := by
      by_contra! he'
      have hs' : s ∈ E := ⟨⟨ha.1.1.trans hs.1.le,hs.2.le⟩,he'⟩
      exact (not_le_of_gt hs.1) (hmax hs')
    have hg' := hgood a ha.1 he'
    have hu : ‖X a‖ < r := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
      exact ⟨by linarith [hg'.1],by linarith [hg'.2]⟩
    exact (not_le_of_gt hu) ha.2
  intro a ha
  refine hgood a ha fun s hs => lt_of_not_ge fun hu => ?_
  exact hne ⟨s,⟨ha.1.trans hs.1.le,hs.2.le⟩,hu⟩

end GsqgSingular.BareTangent
