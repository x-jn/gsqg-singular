/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileTaylor
public import GsqgSingular.FirstProfileShape
public import GsqgSingular.FirstProfilePlateau

@[expose] public section

/-!
# Pointwise expansion of the periodized profile

The estimates are independent of the aspect ratio, the horizontal
frequency and the size of the physical torus in strip coordinates.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel FirstScale
open scoped Real ContDiff

variable {P T e f δ B D K η t u r σ : ℝ} {p : ℝ → ℝ} {Z Z' : Event → ℝ}
  {M : Point → ℝ}

def flat (hP : 0 < P) (δ : ℝ) (p : ℝ → ℝ) : Field :=
  fun z => profile p id (GraphLevel.center hP (δ⁻¹ * z.2))

def leading (hP : 0 < P) (f δ : ℝ) (p : ℝ → ℝ) (M : Point → ℝ) : Field :=
  fun z => let Y := GraphLevel.center hP (δ⁻¹ * z.2)
           p Y * M (f * (δ⁻¹ * z.1), Y)

theorem flat_axis (hP : 0 < P) (δ : ℝ) (p : ℝ → ℝ) : Axis (flat hP δ p) := by
  intro x y h
  simp only [flat,h]

theorem scalar_column (hP : 0 < P) (T f δ : ℝ) (p : ℝ → ℝ) (Z : Event → ℝ)
    (t : ℝ) (z : Point) :
    scalar hP T f δ p Z t z =
      column p (fun y => Z ((t-T,f * (δ⁻¹ * z.1)),y)) (GraphLevel.center hP (δ⁻¹ * z.2)) :=
  W_eq_profile _ (fun _ => f) Z (t-T) _ _

theorem flat_scalar (hP : 0 < P) (T f δ : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    scalar hP T f δ p 0 t = flat hP δ p := by
  funext z
  rw [scalar_column]
  simp only [column,Pi.zero_apply,add_zero,flat]
  rfl

theorem zero_admissible {I : Set ℝ} (A : Admissible e I p Z) :
    Admissible e I p 0 := by
  refine ⟨A.positive,A.narrow,A.density,A.odd,A.support,contDiffOn_const,?_,?_⟩
  · intro w _
    norm_num
  · intro w _
    norm_num [Pi.zero_def]

theorem flat_regular (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ * P = 2*π)
    (hT : 0 < T) (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    (hp : ContDiff ℝ ∞ p) : SmoothPeriodic (flat hP δ p) := by
  have h := first_regular hP hw hδ hs hT (zero_admissible A) hn hp contDiffOn_const
    (f := 1) (fun _ _ _ _ _ => rfl) 1
  rw [scalar_eq] at h
  rw [← flat_scalar hP T 1 δ p 0]
  exact h.slice ⟨le_rfl,hT.le⟩

theorem flat_shape (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ * P = 2*π)
    (hT : 0 < T) (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    (x : Point) (hx : |x.2| ≤ 17/20*δ) : flat hP δ p x = 1 := by
  rw [← flat_scalar hP T 1 δ p 0]
  exact (scalar_shape hP hw hδ hs hT (zero_admissible A) hn ⟨le_rfl,hT.le⟩
    (fun _ _ _ => by norm_num) 1 x).1 hx

theorem supported {I : Set ℝ} (A : Admissible e I p Z) {y : ℝ} (hy : p y ≠ 0) :
    y ∈ bands e := of_not_not fun hn => hy (A.support_bands hn)

theorem scalar_small (hP : 0 < P) (A : Admissible e (Icc (-T) 0) p Z)
    (ht : t ∈ Icc 0 T) (hB : 0 ≤ B) (hη : 0 ≤ η) (hb : ∀ y, |p y| ≤ B)
    (hz : ∀ x, ∀ y ∈ bands e, |Z ((t-T,x),y)| ≤ η) (f δ : ℝ) (z : Point) :
    |scalar hP T f δ p Z t z - flat hP δ p z| ≤ 2*B*η := by
  rw [scalar_column]
  exact column_small A.integrable hB hη hb (fun y hy => hz _ y (supported A hy))
    (A.integrable_levels (first_mem ht) _ _)

theorem scalar_compare (hP : 0 < P)
    (A : Admissible e (Icc (-T) 0) p Z) (A' : Admissible e (Icc (-T) 0) p Z')
    (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hb : ∀ y, |p y| ≤ B)
    (hl : ∀ x, ∀ y ∈ bands e, ∀ w ∈ bands e, |Z ((t-T,x),y) - Z ((t-T,x),w)| ≤ 1/2 * |y-w|)
    (hd : ∀ x, ∀ y ∈ bands e, |Z ((t-T,x),y) - Z' ((u-T,x),y)| ≤ η)
    (f δ : ℝ) (z : Point) :
    |scalar hP T f δ p Z t z - scalar hP T f δ p Z' u z| ≤ 8*B*η := by
  rw [scalar_column,scalar_column]
  exact column_compare hB hη hb (fun y w hy hw =>
      hl _ y (supported A hy) w (supported A hw))
    (fun y hy => hd _ y (supported A hy))
    (A.integrable_levels (first_mem ht) _ _) (A'.integrable_levels (first_mem hu) _ _)

theorem scalar_taylor (hP : 0 < P) (A : Admissible e (Icc (-T) 0) p Z)
    (ht : t ∈ Icc 0 T) (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hσ : 0 ≤ σ) (hb : ∀ y, |p y| ≤ B) (hd : ∀ y w, |p y - p w| ≤ D * |y-w|)
    (hz : ∀ x, ∀ y ∈ bands e, |Z ((t-T,x),y)| ≤ η)
    (hl : ∀ x, ∀ y ∈ bands e, ∀ w ∈ bands e, |Z ((t-T,x),y) - Z ((t-T,x),w)| ≤ K * |y-w|)
    (hm : ∀ x, ∀ y ∈ bands e, |Z ((t-T,x),y) - r * M (x,y)| ≤ σ)
    (f δ : ℝ) (z : Point) :
    |scalar hP T f δ p Z t z - flat hP δ p z - r * leading hP f δ p M z| ≤
      2*B*K*η + 2*D*η^2 + B*σ := by
  let X := f * (δ⁻¹ * z.1)
  let Y := GraphLevel.center hP (δ⁻¹ * z.2)
  have h₁ := column_taylor (u := fun y => Z ((t-T,X),y)) (Y := Y) A.integrable hB hD hK hη
    hb (fun y => hd y Y) (fun y hy => hz X y (supported A hy))
    (fun y hy hw => hl X y (supported A hy) Y (supported A hw))
    (A.integrable_levels (first_mem ht) X Y)
  have h₂ : |p Y * (Z ((t-T,X),Y) - r * M (X,Y))| ≤ B*σ := by
    by_cases hy : p Y = 0
    · rw [hy,zero_mul,abs_zero]
      positivity
    rw [abs_mul]
    exact mul_le_mul (hb Y) (hm X Y (supported A hy)) (abs_nonneg _) hB
  rw [scalar_column]
  change |column p (fun y => Z ((t-T,X),y)) Y - profile p id Y - r * (p Y * M (X,Y))| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem leading_plateau (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ)
    {I : Set ℝ} (A : Admissible e I p Z)
    (M : Point → ℝ) (f : ℝ) (z : Point) (hz : |z.2| ≤ 17/20 * δ) :
    leading hP f δ p M z = 0 := by
  have hy : |δ⁻¹ * z.2| ≤ 17/20 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ,mul_comm]
    exact hz
  have hc : GraphLevel.center hP (δ⁻¹ * z.2) = δ⁻¹ * z.2 := by
    by_contra h
    have hg := (center_gap hP h).trans (abs_sub _ _)
    linarith [abs_center hP (δ⁻¹ * z.2)]
  have h : p (δ⁻¹ * z.2) = 0 := by
    by_contra hn
    rcases supported A hn with h | h
    · linarith [(abs_le.mp hy).2,show 1-e ≤ δ⁻¹*z.2 from h.1,A.narrow]
    · linarith [(abs_le.mp hy).1,show δ⁻¹*z.2 ≤ -1+e from h.2,A.narrow]
  simp only [leading,hc,h,zero_mul]

end GsqgSingular.FirstProfile
