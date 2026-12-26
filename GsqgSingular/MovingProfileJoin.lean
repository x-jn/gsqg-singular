/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileResult

@[expose] public section

/-!
# Gluing along a moving time

The two profiles need only be continuous after affine normalization
of their own time intervals. The glued profile is jointly continuous
in the trial, physical time and spatial point.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

variable {T a t : ℝ} {U V W : Path} {P : Type*} [TopologicalSpace P]

def splice (a : ℝ) (U V : Path) : Path := fun t => if t ≤ a then U t else V t

theorem splice_left (a : ℝ) (U V : Path) : EqOn (splice a U V) U (Icc 0 a) :=
  fun _ ht => ite_eq_left ht.2

theorem splice_right (h : U a = V a) (T : ℝ) : EqOn (splice a U V) V (Icc a T) := by
  intro t ht
  rcases ht.1.eq_or_lt with he|he
  · subst t
    simpa [splice] using h
  exact ite_eq_right he.not_ge

theorem splice_prop {Q : ℝ → Field → Prop}
    (h₁ : ∀ t ∈ Icc 0 a, Q t (U t)) (h₂ : ∀ t ∈ Icc a T, Q t (V t)) :
    ∀ t ∈ Icc 0 T, Q t (splice a U V t) := by
  intro t ht
  unfold splice
  split
  · exact h₁ _ ⟨ht.1,by assumption⟩
  · exact h₂ _ ⟨le_of_not_ge (by assumption),ht.2⟩

def Joint (T : ℝ) (W : P → Path) : Prop :=
  Continuous fun z : (P × Icc (0:ℝ) T) × Point => W z.1.1 z.1.2.val z.2

theorem Joint.section_time {W : P → Path} (h : Joint T W) (p : P) :
    Continuous fun z : Icc (0:ℝ) T × Point => W p z.1.val z.2 :=
  Continuous.comp h ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

theorem Joint.start {W : P → Path} (h : Joint T W) (hT : 0 ≤ T) :
    Continuous fun z : P × Point => W z.1 0 z.2 :=
  Continuous.comp h ((continuous_fst.prodMk
    (continuous_const (y := (⟨0,left_mem_Icc.mpr hT⟩ : Icc (0:ℝ) T)))).prodMk continuous_snd)

theorem uncurry_of_section
    (h : Continuous fun z : Icc (0:ℝ) T × Point => W z.1.val z.2) :
    ContinuousOn W.uncurry (Icc 0 T ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F : (Icc (0:ℝ) T ×ˢ (univ : Set Point)) → Icc (0:ℝ) T × Point :=
    fun y => (⟨y.val.1,y.property.1⟩,y.val.2)
  have hF : Continuous F :=
    (continuous_subtypeVal.fst.subtype_mk _).prodMk continuous_subtypeVal.snd
  exact h.comp hF

theorem section_of_uncurry
    (h : ContinuousOn W.uncurry (Icc 0 T ×ˢ univ)) :
    Continuous fun z : Icc (0:ℝ) T × Point => W z.1.val z.2 :=
  h.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
    (fun x => ⟨x.1.property,trivial⟩)

def clipUnit (r : ℝ) : Icc (0:ℝ) 1 :=
  ⟨max 0 (min r 1),le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem clipUnit_continuous : Continuous clipUnit :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem clipUnit_eq {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : (clipUnit s).val = s := by
  simp [clipUnit,min_eq_left hs.2,max_eq_right hs.1]

theorem clipUnit_left (ha : 0 < a) (ht : t ∈ Icc 0 a) :
    (clipUnit (t/a)).val * a = t := by
  rw [clipUnit_eq ⟨div_nonneg ht.1 ha.le,(div_le_one ha).mpr ht.2⟩,
    div_mul_cancel₀ _ ha.ne']

theorem clipUnit_right (ha : a < T) (ht : t ∈ Icc a T) :
    a + (clipUnit ((t-a)/(T-a))).val * (T-a) = t := by
  have hp := sub_pos.mpr ha
  rw [clipUnit_eq ⟨div_nonneg (sub_nonneg.mpr ht.1) hp.le,
      (div_le_one hp).mpr (sub_le_sub ht.2 le_rfl)⟩,
    div_mul_cancel₀ _ hp.ne']
  ring

theorem joint_join {a : P → ℝ} {U V : P → Path}
    (ha : Continuous a) (hI : ∀ p, a p ∈ Ioo 0 T) (he : ∀ p, U p (a p) = V p (a p))
    (h₁ : Joint 1 (fun p t => U p (t*a p)))
    (h₂ : Joint 1 (fun p t => V p (a p+t*(T-a p)))) :
    Joint T (fun p => splice (a p) (U p) (V p)) := by
  let X := (P × Icc (0:ℝ) T) × Point
  let s : X → ℝ := fun x => x.1.2.val
  let b : X → ℝ := fun x => a x.1.1
  have hs : Continuous s := continuous_subtypeVal.comp continuous_fst.snd
  have hb : Continuous b := ha.comp continuous_fst.fst
  have ht (x : X) : b x ∈ Ioo 0 T := hI _
  let l := fun x : X => clipUnit (s x / b x)
  let r := fun x : X => clipUnit ((s x-b x)/(T-b x))
  have hl : Continuous l := clipUnit_continuous.comp (hs.div hb fun x => (ht x).1.ne')
  have hr : Continuous r := clipUnit_continuous.comp
    ((hs.sub hb).div (continuous_const.sub hb) fun x => (sub_pos.mpr (ht x).2).ne')
  have hU : Continuous (fun x : X => U x.1.1 ((l x).val*b x) x.2) :=
    Continuous.comp h₁ ((continuous_fst.fst.prodMk hl).prodMk continuous_snd)
  have hV : Continuous (fun x : X => V x.1.1 (b x+(r x).val*(T-b x)) x.2) :=
    Continuous.comp h₂ ((continuous_fst.fst.prodMk hr).prodMk continuous_snd)
  have hle (x : X) (h : s x ≤ b x) : (l x).val*b x = s x :=
    clipUnit_left (ht x).1 ⟨x.1.2.property.1,h⟩
  have hge (x : X) (h : b x ≤ s x) : b x+(r x).val*(T-b x) = s x :=
    clipUnit_right (ht x).2 ⟨h,x.1.2.property.2⟩
  have hj := hU.if_le hV hs hb (fun x hx => by
    rw [hle x hx.le,hge x hx.ge,hx]
    exact congrFun (he _) _)
  apply hj.congr
  intro x
  change (if s x ≤ b x then U x.1.1 ((l x).val*b x) x.2 else
      V x.1.1 (b x+(r x).val*(T-b x)) x.2) =
    (if s x ≤ b x then U x.1.1 (s x) else V x.1.1 (s x)) x.2
  by_cases hx : s x ≤ b x
  · rw [ite_eq_left hx,ite_eq_left hx,hle x hx]
  · rw [ite_eq_right hx,ite_eq_right hx,hge x (le_of_not_ge hx)]

end GsqgSingular.MovingProfile
end
