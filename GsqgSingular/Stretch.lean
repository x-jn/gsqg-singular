/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Stretch.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.MovingFrame
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scalar stretching estimates for Lemma 6.8

We use the rescaled time s in the closed interval [a,b]. In the application b = 0,
a = -S (or -T for the first strip). Write (x,y) for the components of v in
`ou:v`. We compare y with multiples of x *before* dividing by x. This makes
the positivity argument independent of any prior global existence for a
Riccati equation. Right derivatives suffice in the comparison principles.
-/

noncomputable section
open Set Real
namespace GsqgSingular.Stretch

/-- Entries of the two by two matrix in `ou:cC` after division by ν. -/
structure Entries where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- The matrix entries of a real linear map in the coordinate basis. -/
def entries (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : Entries :=
  ⟨(M (1,0)).1, (M (0,1)).1, (M (1,0)).2, (M (0,1)).2⟩

/-- The expression on the right of `ou:z`. -/
def ric (A : Entries) (z : ℝ) := A.c + (A.d-A.a)*z - A.b*z^2

/-- Entrywise hypothesis `ou:cC`, where ε is L⁻⁴⁰⁰. -/
structure Bounds (A : Entries) (c C r ε : ℝ) : Prop where
  b_lo : c/2 ≤ A.b
  b_hi : A.b ≤ 2*C
  diag : |A.a| + |A.d| ≤ 2*C*r + 4*ε
  c_lo : c*r - 2*ε ≤ A.c
  c_hi : A.c ≤ C*r + 2*ε

/-- The system in the rescaled time variable. -/
structure System (a b : ℝ) (A : ℝ → Entries) (x y : ℝ → ℝ) : Prop where
  dx : ∀ s ∈ Icc a b, HasDerivWithinAt x ((A s).a*x s + (A s).b*y s) (Icc a b) s
  dy : ∀ s ∈ Icc a b, HasDerivWithinAt y ((A s).c*x s + (A s).d*y s) (Icc a b) s

variable {a b c C ε r₀ : ℝ} {A : ℝ → Entries} {x y r : ℝ → ℝ}

namespace System

theorem subinterval (h : System a b A x y) {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) :
    System u v A x y :=
  let sub := Icc_subset_Icc hu hv
  ⟨fun s hs => (h.dx s (sub hs)).mono sub, fun s hs => (h.dy s (sub hs)).mono sub⟩

theorem continuous_x (h : System a b A x y) : ContinuousOn x (Icc a b) :=
  fun s hs => (h.dx s hs).continuousWithinAt

theorem continuous_y (h : System a b A x y) : ContinuousOn y (Icc a b) :=
  fun s hs => (h.dy s hs).continuousWithinAt

theorem riccati (h : System a b A x y) {s : ℝ} (hs : s ∈ Icc a b) (hx : x s ≠ 0) :
    HasDerivWithinAt (fun t => y t / x t) (ric (A s) (y s / x s)) (Icc a b) s := by
  convert (h.dy s hs).div (h.dx s hs) hx using 1
  unfold ric
  field_simp
  ring

theorem log_deriv (h : System a b A x y) {s : ℝ} (hs : s ∈ Icc a b) (hx : x s ≠ 0) :
    HasDerivWithinAt (fun t => log (x t)) ((A s).a + (A s).b * (y s / x s)) (Icc a b) s := by
  convert (h.dx s hs).log hx using 1
  field_simp

/-- A moving lower barrier tested against the linear system. -/
theorem lower_fence (h : System a b A x y) (hx : ∀ s ∈ Ico a b, 0 < x s)
    {z z' : ℝ → ℝ} (hz : ∀ s, HasDerivAt z (z' s) s)
    (hi : z a * x a ≤ y a) (ht : ∀ s ∈ Ico a b, z' s < ric (A s) (z s)) :
    ∀ s ∈ Icc a b, z s * x s ≤ y s := by
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun s => (hz s).continuousAt
  have hdx := fun s (hs : s ∈ Ico a b) =>
    ((hz s).hasDerivWithinAt (s := Ici s)).mul
      ((h.dx s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
  have hdy := fun s (hs : s ∈ Ico a b) =>
    (h.dy s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  apply image_le_of_deriv_right_lt_deriv_boundary' (hzc.continuousOn.mul h.continuous_x)
    hdx hi h.continuous_y hdy
  intro s hs he
  change z s * x s = y s at he
  rw [← he]
  have hlt := mul_lt_mul_of_pos_right (ht s hs) (hx s hs)
  unfold ric at hlt
  linarith only [hlt]

/-- A constant upper barrier. One can choose it using the terminal value of
the nondecreasing wave amplitude on any subinterval. -/
theorem upper_fence (h : System a b A x y) (hx : ∀ s ∈ Ico a b, 0 < x s)
    {Z : ℝ} (hi : y a ≤ Z*x a) (ht : ∀ s ∈ Ico a b, ric (A s) Z < 0) :
    ∀ s ∈ Icc a b, y s ≤ Z*x s := by
  have hdx := fun s (hs : s ∈ Ico a b) =>
    ((h.dx s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)).const_mul Z
  have hdy := fun s (hs : s ∈ Ico a b) =>
    (h.dy s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  apply image_le_of_deriv_right_lt_deriv_boundary' h.continuous_y hdy hi
    (continuousOn_const.mul h.continuous_x) hdx
  intro s hs he
  change y s = Z*x s at he
  rw [he]
  have hlt := mul_lt_mul_of_pos_right (ht s hs) (hx s hs)
  unfold ric at hlt
  linarith only [hlt]

/-- An exponential minorant survives up to the endpoint, even if positivity
of x is only known up to that endpoint. -/
theorem positive_end (h : System a b A x y) (hab : a ≤ b) (h0 : 0 < x a)
    (hx : ∀ s ∈ Ico a b, 0 < x s) {D : ℝ}
    (hD : ∀ s ∈ Ico a b, -D*x s ≤ (A s).a*x s + (A s).b*y s) : 0 < x b := by
  let f (s : ℝ) := x a * exp ((-D-1)*(s-a))
  have hf (s : ℝ) : HasDerivAt f ((-D-1)*f s) s := by
    convert ((((hasDerivAt_id' s).sub_const a).const_mul (-D-1)).exp.const_mul (x a)) using 1
    unfold f
    ring
  have hdx := fun s (hs : s ∈ Ico a b) =>
    (h.dx s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hf' := fun s (_ : s ∈ Ico a b) => (hf s).hasDerivWithinAt (s := Ici s)
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hstart : f a ≤ x a := by simp [f]
  have hb := image_le_of_deriv_right_lt_deriv_boundary' hcont.continuousOn hf'
    hstart h.continuous_x hdx (fun s hs he => by rw [he]; linarith [hx s hs, hD s hs])
    (right_mem_Icc.mpr hab)
  exact (mul_pos h0 (exp_pos _)).trans_le hb

/-- No first zero of x can occur if every interval of positivity admits
a lower differential estimate with a uniform finite constant. -/
theorem positive (h : System a b A x y) (h0 : 0 < x a) {D : ℝ}
    (hD : ∀ t ∈ Icc a b, (∀ s ∈ Ico a t, 0 < x s) →
      ∀ s ∈ Ico a t, -D*x s ≤ (A s).a*x s + (A s).b*y s) :
    ∀ t ∈ Icc a b, 0 < x t := by
  intro t ht
  by_contra! hn
  have hc : IsClosed (Icc a b ∩ x ⁻¹' Iic 0) :=
    h.continuous_x.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact := isCompact_Icc.of_isClosed_subset hc inter_subset_left
  obtain ⟨u, ⟨hu, hxu⟩, hm⟩ := hcompact.exists_isLeast ⟨t, ht, hn⟩
  have hx : ∀ s ∈ Ico a u, 0 < x s := by
    intro s hs
    by_contra! hneg
    exact hs.2.not_ge (hm ⟨⟨hs.1, hs.2.le.trans hu.2⟩, hneg⟩)
  exact (h.subinterval le_rfl hu.2).positive_end hu.1 h0 hx (hD u hu hx) |>.not_ge hxu

end System

/-- The right-hand side of the rescaled equation of Step 4.
The two strips differ only in the endpoint and in their lower amplitude on
the final subinterval. -/
structure Strip (a b c C ε r₀ : ℝ) (A : ℝ → Entries) (r x y : ℝ → ℝ) : Prop where
  sys : System a b A x y
  entry : ∀ s ∈ Icc a b, Bounds (A s) c C (r s) ε
  amp : ∀ s ∈ Icc a b, 0 ≤ r s ∧ r s ≤ r₀
  mono : MonotoneOn r (Icc a b)
  start : 0 < x a
  cpos : 0 < c
  Cpos : 0 < C
  εpos : 0 < ε

/-- A sufficiently small interval of possible negative slopes. The last
condition is evaluated at the full duration. The lower barrier is affine. -/
structure Lower (a b c C ε d D : ℝ) : Prop where
  init : 0 ≤ d
  pos : 0 ≤ D
  small : D ≤ 1
  linear : 2*C*D ≤ c
  quad : D^2 ≤ ε
  duration : d + ((7+2*C)*ε)*(b-a) ≤ D

def floorSlope (a C ε d s : ℝ) := -d - ((7+2*C)*ε)*(s-a)

namespace Bounds

variable {M : Entries} {u z : ℝ}

theorem diagonal (h : Bounds M c C u ε) : |M.d-M.a| ≤ 2*C*u + 4*ε :=
  (abs_sub _ _).trans (by linarith only [h.diag])

theorem lower (h : Bounds M c C u ε) (hC : 0 < C) (hu : 0 ≤ u) (he : 0 < ε)
    {D : ℝ} (hsmall : D ≤ 1) (hlin : 2*C*D ≤ c) (hquad : D^2 ≤ ε) (hz : |z| ≤ D) :
    -((7+2*C)*ε) < ric M z := by
  have h1 : -(2*C*u + 4*ε)*D ≤ (M.d-M.a)*z := by
    rw [neg_mul]
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_mul h.diagonal hz (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul h.b_hi ((sq_le_sq.mpr ((hz.trans (le_abs_self _)))).trans hquad)
    (sq_nonneg z) (by positivity)
  unfold ric
  linarith only [h.c_lo, h1, h2, mul_le_mul_of_nonneg_right hlin hu,
    mul_le_mul_of_nonneg_left hsmall he.le, he]

theorem upper (h : Bounds M c C u ε)
    (hz : |z| ≤ 1) (hsize : 3*C*u + 6*ε < c/2 * z^2) : ric M z < 0 := by
  have h1 : |(M.d-M.a)*z| ≤ 2*C*u + 4*ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans h.diagonal
  unfold ric
  linarith only [h.c_hi, hsize, (abs_le.mp h1).2,
    mul_le_mul_of_nonneg_right h.b_lo (sq_nonneg z)]

/-- Positive speed at all contacts with the terminal lower barrier. -/
theorem push (h : Bounds M c C u ε) (hc : 0 < c) (hC : 0 < C)
    {m R δ v : ℝ} (hmin : m ≤ u) (hmax : u ≤ R) (hz : |z| ≤ δ)
    (hgain : v < c*m - 2*ε - (2*C*R+4*ε)*δ - 2*C*δ^2) : v < ric M z := by
  have hm := h.diagonal.trans (show 2*C*u+4*ε ≤ 2*C*R+4*ε by
    linarith only [mul_le_mul_of_nonneg_left hmax hC.le])
  have h1 : |(M.d-M.a)*z| ≤ (2*C*R+4*ε)*δ := by
    rw [abs_mul]
    exact mul_le_mul hm hz (abs_nonneg _) ((abs_nonneg _).trans hm)
  have h2 := mul_le_mul h.b_hi (sq_le_sq.mpr (hz.trans (le_abs_self _)))
    (sq_nonneg z) (by positivity)
  unfold ric
  linarith only [h.c_lo, mul_le_mul_of_nonneg_left hmin hc.le,
    (abs_le.mp h1).1, h2, hgain]

end Bounds

namespace Strip
variable {d D : ℝ} (h : Strip a b c C ε r₀ A r x y)
include h

theorem lower_before {t : ℝ} (ht : t ∈ Icc a b) (hx : ∀ s ∈ Ico a t, 0 < x s)
    (hl : Lower a b c C ε d D) (hi : -d*x a ≤ y a) :
    ∀ s ∈ Icc a t, -D*x s ≤ y s ∨ x s < 0 := by
  have hc := h.Cpos
  have he := h.εpos
  have hm := mul_pos (show 0 < 7 + 2 * C by positivity) he
  have hder (s : ℝ) : HasDerivAt (floorSlope a C ε d) (-((7+2*C)*ε)) s := by
    unfold floorSlope
    convert ((((hasDerivAt_id' s).sub_const a).const_mul ((7+2*C)*ε)).const_sub (-d)) using 1
    ring
  have hfloor (s : ℝ) (hs : s ∈ Icc a t) : |floorSlope a C ε d s| ≤ D := by
    unfold floorSlope
    apply abs_le.mpr
    have hsub := mul_nonneg hm.le (sub_nonneg.mpr hs.1)
    have hweek := mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hm.le
    constructor <;> linarith only [hl.init, hl.pos, hsub, hweek, hl.duration]
  have fence := (h.sys.subinterval le_rfl ht.2).lower_fence hx
    (z' := fun _ => -((7+2*C)*ε)) hder (by simpa [floorSlope] using hi)
    (fun s hs => by
      have hk : s ∈ Icc a b := ⟨hs.1, hs.2.le.trans ht.2⟩
      exact (h.entry s hk).lower hc (h.amp s hk).1 he hl.small hl.linear hl.quad
        (hfloor s (Ico_subset_Icc_self hs)))
  intro s hs
  rcases lt_or_ge (x s) 0 with hn | hn
  · exact Or.inr hn
  · exact Or.inl ((mul_le_mul_of_nonneg_right (abs_le.mp (hfloor s hs)).1 hn).trans (fence s hs))

theorem positive (hl : Lower a b c C ε d D) (hi : -d*x a ≤ y a) :
    ∀ t ∈ Icc a b, 0 < x t := by
  apply h.sys.positive h.start (D := 2*C*r₀ + 4*ε + 2*C*D)
  intro t ht hx s hs
  have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.le.trans ht.2⟩
  have hy := (h.lower_before ht hx hl hi s (Ico_subset_Icc_self hs)).resolve_right
    (not_lt.mpr (hx s hs).le)
  have hM := h.entry s hs'
  have ha : -(2*C*r₀+4*ε) ≤ (A s).a := by
    linarith only [hM.diag, abs_nonneg (A s).d, neg_le_abs (A s).a,
      mul_le_mul_of_nonneg_left (h.amp s hs').2 h.Cpos.le]
  have hb : 0 ≤ (A s).b := le_trans (by have := h.cpos; positivity) hM.b_lo
  have hp := (hx s hs).le
  have hd := mul_nonneg hl.pos hp
  linarith only [mul_le_mul_of_nonneg_right ha hp, mul_le_mul_of_nonneg_left hy hb,
    mul_le_mul_of_nonneg_right hM.b_hi hd]

/-- Step 4, lower bound and absence of a vertical crossing, uniformly on J. -/
theorem lower (hl : Lower a b c C ε d D) (hi : -d*x a ≤ y a) {t : ℝ} (ht : t ∈ Icc a b) :
    0 < x t ∧ -D ≤ y t / x t := by
  have hx := h.positive hl hi
  have hy := h.lower_before ht (fun s hs => hx s ⟨hs.1,hs.2.le.trans ht.2⟩)
    hl hi t (right_mem_Icc.mpr ht.1)
  exact ⟨hx t ht, (le_div_iff₀ (hx t ht)).mpr (hy.resolve_right (hx t ht).not_gt)⟩

/-- Step 4, amplitude-dependent upper bound, using a different constant
barrier on each prefix of J. This needs no derivative of the amplitude. -/
theorem upper (hx : ∀ s ∈ Icc a b, 0 < x s) {K η : ℝ} (hk : 0 < K) (hη : 0 ≤ η)
    (hε : ε ≤ η^2) (hK : 6*C + 12 < c*K^2) (hi : y a ≤ K*η*x a)
    (hsmall : K*(√r₀+η) ≤ 1) {t : ℝ} (ht : t ∈ Icc a b) :
    y t / x t ≤ K*(√(r t)+η) := by
  let Z := K*(√(r t)+η)
  have hrt := h.amp t ht
  have hZ : |Z| ≤ 1 := by
    have hp : 0 ≤ Z := by unfold Z; positivity
    rw [abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left (sqrt_le_sqrt hrt.2) η) hk.le).trans hsmall
  have hinit : y a ≤ Z*x a := hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg _)) hk.le) h.start.le)
  have hbd (s : ℝ) (hs : s ∈ Ico a t) : ric (A s) Z < 0 := by
    have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hr := (h.amp s hs').1
    have hsq : r s + ε ≤ (√(r t)+η)^2 := by
      nlinarith only [h.mono hs' ht hs.2.le, hε, Real.sq_sqrt hrt.1,
        mul_nonneg (Real.sqrt_nonneg (r t)) hη]
    apply (h.entry s hs').upper hZ
    have hc := h.cpos
    unfold Z
    rw [mul_pow]
    linarith only [mul_lt_mul_of_pos_right hK (add_pos_of_nonneg_of_pos hr h.εpos),
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hc.le (sq_nonneg K)), hr,
      mul_pos h.Cpos h.εpos]
  exact (div_le_iff₀ (hx t ht)).mpr ((h.sys.subinterval le_rfl ht.2).upper_fence
    (fun s hs => hx s ⟨hs.1, hs.2.le.trans ht.2⟩) hinit hbd t (right_mem_Icc.mpr ht.1))

/-- On a terminal interval with wave amplitude bounded below by m, run a
linear lower barrier for duration τ before each observation. It reaches δ
from −δ. This also treats the first strip by changing m and τ. -/
theorem terminal (hl : Lower a b c C ε d D) (hi : -d*x a ≤ y a)
    {τ m δ t : ℝ} (hτ : 0 < τ) (hδ : D ≤ δ)
    (ht : t ∈ Icc (a+τ) b) (hm : m ≤ r (t-τ))
    (hgain : 2*δ/τ < c*m - 2*ε - (2*C*r₀+4*ε)*δ - 2*C*δ^2) :
    δ ≤ y t / x t := by
  let v := 2*δ/τ
  let z := fun s => -δ + v*(s-(t-τ))
  have hp := h.positive hl hi
  have ht0 : t-τ ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht1 : t ∈ Icc a b := ⟨by linarith [ht.1], ht.2⟩
  have hd := hl.pos.trans hδ
  have hv : 0 ≤ v := by unfold v; positivity
  have hterm : z t = δ := by
    unfold z v
    field_simp
    ring
  have hder (s : ℝ) : HasDerivAt z v s := by
    convert ((((hasDerivAt_id' s).sub_const (t-τ)).const_mul v).const_add (-δ)) using 1
    simp
  have hsub {s : ℝ} (hs : s ∈ Ico (t-τ) t) : s ∈ Icc a b :=
    ⟨ht0.1.trans hs.1, hs.2.le.trans ht.2⟩
  have hpush (s : ℝ) (hs : s ∈ Ico (t-τ) t) : v < ric (A s) (z s) := by
    have hz : |z s| ≤ δ := by
      apply abs_le.mpr
      unfold z at *
      constructor
      · linarith only [mul_nonneg hv (sub_nonneg.mpr hs.1)]
      · linarith only [hterm, mul_le_mul_of_nonneg_left hs.2.le hv]
    exact (h.entry s (hsub hs)).push h.cpos h.Cpos
      (hm.trans (h.mono ht0 (hsub hs) hs.1)) (h.amp s (hsub hs)).2 hz hgain
  have hinit : z (t-τ)*x (t-τ) ≤ y (t-τ) := by
    apply (le_div_iff₀ (hp _ ht0)).mp
    refine le_trans ?_ (h.lower hl hi ht0).2
    simpa [z] using neg_le_neg hδ
  have he := (h.sys.subinterval ht0.1 ht.2).lower_fence
    (fun s hs => hp s (hsub hs)) (z' := fun _ => v) hder hinit hpush t
    (right_mem_Icc.mpr (by linarith))
  rw [hterm] at he
  exact (le_div_iff₀ (hp t ht1)).mpr he

end Strip


/-! ## Logarithmic length and the endpoint bounds -/

def length (x y : ℝ) := √(x^2+y^2)

theorem length_pos {X : ℝ} (h : 0 < X) (Y : ℝ) : 0 < length X Y :=
  Real.sqrt_pos_of_pos (by positivity)

theorem log_length {X : ℝ} (h : 0 < X) (Y : ℝ) :
    log (length X Y) = log X + log (1+(Y/X)^2)/2 := by
  have haux : X^2 + Y^2 = X^2 * (1+(Y/X)^2) := by field_simp
  rw [length, Real.log_sqrt (by positivity), haux, Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  push_cast
  ring

theorem log_length_bounds {X Y Z : ℝ} (h : 0 < X) (hz : |Y/X| ≤ Z) :
    log X ≤ log (length X Y) ∧ log (length X Y) ≤ log X + Z^2/2 := by
  rw [log_length h]
  have hnn := Real.log_nonneg (show 1 ≤ 1 + (Y/X)^2 by linarith [sq_nonneg (Y/X)])
  have hu := Real.log_one_add_le_self (show -1 < (Y/X)^2 by linarith [sq_nonneg (Y/X)])
  constructor <;> linarith [sq_le_sq.mpr (hz.trans (le_abs_self _))]

theorem ratio_of_log {X Y E : ℝ} (hx : 0 < X) (hy : 0 < Y) (he : 0 ≤ E) (he' : E ≤ 1)
    (hd : log X - log Y ≤ E / 2) : X ≤ (1+E)*Y := by
  apply (div_le_iff₀ hy).mp
  calc
    _ ≤ exp (E/2) := (Real.log_le_iff_le_exp (div_pos hx hy)).mp (by
      rw [Real.log_div hx.ne' hy.ne']; exact hd)
    _ ≤ 1/(1-E/2) := Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)
    _ ≤ _ := (div_le_iff₀ (by linarith : 0 < 1-E/2)).mpr (by nlinarith)

/-- Primitive comparison, avoiding any loss from a uniform bound on a long interval. -/
theorem compare_primitive {f g f' g' : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s)
    (hm : ∀ s ∈ Icc a b, f' s ≤ g' s) :
    f b - f a ≤ g b - g a := by
  let G s := g s + (f a - g a)
  have hc : ContinuousOn f (Icc a b) := fun s hs => (hf s hs).continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt G (g' s) (Icc a b) s := (hg s hs).add_const _
  have hcg : ContinuousOn G (Icc a b) := fun s hs => (hd s hs).continuousWithinAt
  have he := image_le_of_deriv_right_le_deriv_boundary hc
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) (by unfold G; linarith : f a ≤ G a) hcg
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (fun s hs => hm s (Ico_subset_Icc_self hs)) (right_mem_Icc.mpr hab)
  unfold G at he
  linarith

namespace Strip

variable (h : Strip a b c C ε r₀ A r x y)
include h

theorem log_floor {u t : ℝ} (hu : a ≤ u) (hut : u ≤ t) (ht : t ≤ b)
    (hx : ∀ s ∈ Icc a b, 0 < x s) (F : ℝ)
    (hf : ∀ s ∈ Icc u t, F ≤ (A s).a + (A s).b * (y s / x s)) :
    F * (t-u) ≤ log (x t) - log (x u) := by
  have he := compare_primitive hut (f := fun s => F*s) (f' := fun _ => F)
    (g := fun s => log (x s)) (g' := fun s => (A s).a + (A s).b * (y s / x s))
    (fun s _ => by simpa using ((hasDerivWithinAt_id s (Icc u t)).const_mul F))
    (fun s hs => (h.sys.subinterval hu ht).log_deriv hs
      (hx s (Icc_subset_Icc hu ht hs)).ne') hf
  linarith

theorem neg_cost {D : ℝ} (hD : 0 ≤ D) {s : ℝ} (hs : s ∈ Icc a b)
    (hz : -D ≤ y s / x s) :
    -(2*C*r₀ + 4*ε + 2*C*D) ≤ (A s).a + (A s).b * (y s / x s) := by
  have hm := h.entry s hs
  have hb := (show 0 ≤ c/2 by have := h.cpos; positivity).trans hm.b_lo
  linarith only [hm.diag, neg_le_abs (A s).a, abs_nonneg (A s).d,
    mul_le_mul_of_nonneg_left (h.amp s hs).2 h.Cpos.le,
    mul_le_mul_of_nonneg_right hm.b_hi hD, mul_le_mul_of_nonneg_left hz hb]

/-- The small negative part of z costs O(L⁻³⁷) on a time interval of
length O(L⁴¹), even with r replaced by its terminal value throughout. -/
theorem ratio {D E Z : ℝ} (hD : 0 ≤ D)
    (hx : ∀ s ∈ Icc a b, 0 < x s) (hz : ∀ s ∈ Icc a b, -D ≤ y s/x s ∧ |y s/x s| ≤ Z)
    (hE : 0 ≤ E) (hE' : E ≤ 1)
    (hbudget : (2*C*r₀ + 4*ε + 2*C*D)*(b-a) + Z^2/2 ≤ E/2)
    {u t : ℝ} (hu : a ≤ u) (hut : u ≤ t) (ht : t ≤ b) :
    length (x u) (y u) ≤ (1+E) * length (x t) (y t) := by
  have hu' : u ∈ Icc a b := ⟨hu, hut.trans ht⟩
  have ht' : t ∈ Icc a b := ⟨hu.trans hut, ht⟩
  have hl := h.log_floor hu hut ht hx _ (fun s hs =>
    h.neg_cost hD (Icc_subset_Icc hu ht hs) (hz s (Icc_subset_Icc hu ht hs)).1)
  have hr₀ := (h.amp u hu').1.trans (h.amp u hu').2
  have hm : 0 ≤ 2*C*r₀ + 4*ε + 2*C*D := by have := h.εpos; have := h.Cpos; positivity
  apply ratio_of_log (length_pos (hx u hu') _) (length_pos (hx t ht') _) hE hE'
  linarith only [hl, (log_length_bounds (hx u hu') (hz u hu').2).2,
    (log_length_bounds (hx t ht') (hz t ht').2).1, hbudget,
    mul_le_mul_of_nonneg_left (show t-u ≤ b-a by linarith) hm]

/-- Lower exponential growth from the terminal interval of positive slope. -/
theorem terminal_length {D δ u : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hu : u ∈ Icc a b)
    (hx : ∀ s ∈ Icc a b, 0 < x s) (hz : ∀ s ∈ Icc a b, -D ≤ y s / x s)
    (hδz : ∀ s ∈ Icc u b, δ ≤ y s / x s) :
    log (x a) - (2*C*r₀ + 4*ε + 2*C*D)*(u-a) +
      (c/2*δ - (2*C*r₀ + 4*ε))*(b-u) ≤ log (length (x b) (y b)) := by
  have hleft := h.log_floor le_rfl hu.1 hu.2 hx _ (fun s hs =>
    h.neg_cost hD (Icc_subset_Icc_right hu.2 hs) (hz s (Icc_subset_Icc_right hu.2 hs)))
  have hright := h.log_floor hu.1 hu.2 le_rfl hx (c/2*δ - (2*C*r₀ + 4*ε)) (by
    intro s hs
    have hs' : s ∈ Icc a b := Icc_subset_Icc_left hu.1 hs
    have hm := h.entry s hs'
    have hb := (show 0 ≤ c/2 by have := h.cpos; positivity).trans hm.b_lo
    linarith only [hm.diag, neg_le_abs (A s).a, abs_nonneg (A s).d,
      mul_le_mul_of_nonneg_left (h.amp s hs').2 h.Cpos.le,
      mul_le_mul hm.b_lo (hδz s hs) hδ hb])
  have hlog := (log_length_bounds (hx b (right_mem_Icc.mpr (hu.1.trans hu.2)))
    (Y := y b) le_rfl).1
  linarith

/-- Upper bound by an exponential primitive of √r, which avoids replacing
√r by a constant over the whole interval J. Here k = h/2. -/
theorem length_upper {K η k Z : ℝ} (hab : a ≤ b)
    (hK : 0 < K) (hη : 0 ≤ η) (hk : 0 < k)
    (hx : ∀ s ∈ Icc a b, 0 < x s) (hr₀ : r₀ ≤ 1)
    (hp : ∀ s ∈ Icc a b, HasDerivWithinAt (fun t => √(r t)) (k*√(r s)) (Icc a b) s)
    (hz : ∀ s ∈ Icc a b, y s / x s ≤ K*(√(r s)+η)) (hend : |y b / x b| ≤ Z) :
    log (length (x b) (y b)) ≤ log (x a) + 2*C*(1+K)/k*√r₀ +
      (4*ε+2*C*K*η)*(b-a) + Z^2/2 := by
  let B := 2*C*(1+K)/k
  let E := 4*ε + 2*C*K*η
  have hC := h.Cpos
  have hl := compare_primitive hab
    (f := fun t => log (x t)) (f' := fun t => (A t).a + (A t).b * (y t/x t))
    (g := fun t => B * √(r t) + E*t) (g' := fun t => 2*C*(1+K)*√(r t)+E)
    (fun s hs => h.sys.log_deriv hs (hx s hs).ne')
    (fun s hs => by
      convert ((hp s hs).const_mul B).add ((hasDerivWithinAt_id s (Icc a b)).const_mul E)
        using 1
      · rfl
      · unfold B; field_simp)
    (fun s hs => by
      have hm := h.entry s hs
      have hr := h.amp s hs
      have hbr := (show 0 ≤ c/2 by have := h.cpos; positivity).trans hm.b_lo
      have h1 : r s ≤ √(r s) := by
        have hrt : √(r s) ≤ 1 := Real.sqrt_le_one.mpr (hr.2.trans hr₀)
        nlinarith only [hr.1, hrt, Real.sqrt_nonneg (r s), Real.sq_sqrt hr.1]
      have h2 := mul_le_mul_of_nonneg_left (hz s hs) hbr
      have h3 := mul_le_mul_of_nonneg_right hm.b_hi (show 0 ≤ K*(√(r s)+η) by positivity)
      unfold E
      linarith only [hm.diag, le_abs_self (A s).a, abs_nonneg (A s).d, h2, h3,
        mul_le_mul_of_nonneg_left h1 hC.le])
  have hlast := right_mem_Icc.mpr hab
  have hB : 0 ≤ B := by unfold B; positivity
  have hup := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (h.amp b hlast).2) hB
  have hdown := mul_nonneg hB (sqrt_nonneg (r a))
  have hlog := (log_length_bounds (hx b hlast) hend).2
  unfold B E at *
  linarith

end Strip


/-! ## Last-interval estimates -/

/-- Rate of change of log|v| in rescaled time. -/
def rate (M : Entries) (z : ℝ) :=
  (M.a + (M.b+M.c)*z + M.d*z^2) / (1+z^2)

/-- The shear in the new direction, using z = tan θ and no inverse trigonometry. -/
def shear (M : Entries) (z : ℝ) :=
  ((M.b+M.c)*(1-z^2) + 2*(M.d-M.a)*z) / (1+z^2)

theorem rate_eq (M : Entries) (z : ℝ) :
    rate M z = M.a + M.b*z + z*ric M z / (1+z^2) := by
  have := show 0 < 1+z^2 by positivity
  unfold rate ric
  field_simp
  ring

theorem System.length_deriv (h : System a b A x y)
    (hx : ∀ s ∈ Icc a b, 0 < x s) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => log (length (x s) (y s)))
      (rate (A t) (y t / x t)) (Icc a b) t := by
  have hx0 := (hx t ht).ne'
  have hr := h.riccati ht hx0
  have hl := h.log_deriv ht hx0
  have hsq := (hr.mul hr).const_add 1
  have hpos : 0 < 1 + y t / x t * (y t / x t) := by rw [← sq]; positivity
  have he := hl.add ((hsq.log hpos.ne').div_const 2)
  have hg : HasDerivWithinAt
      (fun s => log (x s) + log (1 + y s / x s * (y s / x s))/2)
      (rate (A t) (y t / x t)) (Icc a b) t := by
    convert he using 1
    · rw [rate_eq]
      simp only [Pi.mul_apply, ← sq]
      ring
  refine hg.congr (fun s hs => ?_) ?_
  · rw [log_length (hx s hs), sq]
  · rw [log_length (hx t ht), sq]

namespace Bounds
variable {M : Entries} {u z δ Z : ℝ}

theorem entry_c (h : Bounds M c C u ε) (hc : 0 < c) (hC : 0 < C)
    (hu : 0 ≤ u) (_he : 0 < ε) : |M.c| ≤ 2*C*u + 4*ε := by
  apply abs_le.mpr
  constructor <;> linarith only [h.c_lo, h.c_hi, mul_nonneg hc.le hu, mul_nonneg hC.le hu]

/-- Direct control of the logarithmic growth and the shear. This uses the
symmetric part of the matrix and therefore avoids controlling its skew part. -/
theorem rates (h : Bounds M c C u ε) (hc : 0 < c) (hC : 0 < C)
    (hu : 0 ≤ u) (he : 0 < ε) (hδ : 0 < δ)
    (hz : δ ≤ z) (hz' : z ≤ Z) (hZ : Z ≤ 1/2)
    (hsmall : 2*C*u+4*ε ≤ c*δ/16) :
    c*δ/4 ≤ rate M z ∧ rate M z ≤ 2*(2*C*u+4*ε) + 2*C*Z ∧
    c/8 ≤ shear M z ∧ shear M z ≤ 2*C + 2*(2*C*u+4*ε) := by
  let E := 2*C*u+4*ε
  have hE : 0 ≤ E := by unfold E; positivity
  have hzc : 0 ≤ z := (hδ.trans_le hz).le
  have hzone : z ≤ 1/2 := hz'.trans hZ
  have hz2 : z^2 ≤ 1/4 := by nlinarith
  have hec : E ≤ c/16 := by
    unfold E
    linarith only [hsmall, mul_le_mul_of_nonneg_left (show δ ≤ 1 by linarith) hc.le]
  have hside : c/2 - E ≤ M.b + M.c ∧ M.b + M.c ≤ 2*C + E := by
    have hce : |M.c| ≤ E := h.entry_c hc hC hu he
    constructor <;> linarith only [h.b_lo,h.b_hi,(abs_le.mp hce).1,(abs_le.mp hce).2]
  have hdiag : |M.a + M.d*z^2| ≤ E := by
    apply le_trans (abs_add_le _ _) _
    rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
    exact (add_le_add_right (mul_le_of_le_one_right (abs_nonneg M.d) (by linarith : z^2 ≤ 1))
      _).trans h.diag
  have hdiag' : |2*(M.d-M.a)*z| ≤ E := by
    rw [mul_comm (2:ℝ), mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*z)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith : 2*z ≤ 1)).trans h.diagonal
  have hpos : 0 < 1 + z^2 := by positivity
  have hs : E ≤ c*δ/16 := hsmall
  have hnonneg := (show 0 ≤ c/2-E by linarith)
  have hbnn := hnonneg.trans hside.1
  unfold rate shear
  refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_,
    (le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
  · linarith only [(abs_le.mp hdiag).1, mul_le_mul hside.1 hz hδ.le hbnn, hs,
      mul_le_mul_of_nonneg_left (show δ ≤ 1 by linarith) hE,
      mul_le_mul_of_nonneg_left hz2 (mul_pos hc hδ).le, mul_pos hc hδ]
  · change _ ≤ (2*E+2*C*Z)*(1+z^2)
    have hZ0 := hzc.trans hz'
    linarith only [(abs_le.mp hdiag).2, mul_le_mul_of_nonneg_right hside.2 hzc,
      mul_le_mul_of_nonneg_left hz' hC.le, mul_le_mul_of_nonneg_left (show z ≤ 1 by linarith) hE,
      mul_nonneg (show 0 ≤ 2*E+2*C*Z by positivity) (sq_nonneg z)]
  · have h3 : (3:ℝ)/4 ≤ 1-z^2 := by linarith
    linarith only [mul_le_mul hside.1 h3 (by norm_num) hbnn, (abs_le.mp hdiag').1,
      mul_le_mul_of_nonneg_left hz2 hc.le, hec, hc]
  · change _ ≤ (2*C+2*E)*(1+z^2)
    linarith only [mul_le_of_le_one_right hbnn (show 1-z^2 ≤ 1 by linarith [sq_nonneg z]),
      hside.2, (abs_le.mp hdiag').2, mul_nonneg (show 0 ≤ 2*C+2*E by positivity) (sq_nonneg z)]

/-- (M2) in physical time, covering both the first strip (old rate zero)
and all later strips. The lower bound for the shear also controls (M3). -/
theorem physical_rates (h : Bounds M c C u ε) (hc : 0 < c) (hC : 0 < C)
    (hu : 0 ≤ u) (he : 0 < ε) (hδ : 0 < δ)
    (hz : δ ≤ z) (hz' : z ≤ Z) (hZ : Z ≤ 1/2)
    (hsmall : 2*C*u+4*ε ≤ c*δ/16)
    {H ν χ : ℝ} (hH : 0 < H) (hν : H/2 ≤ ν) (hν' : ν ≤ H)
    (hχ : 0 ≤ χ) (hχ' : χ ≤ H*(2*C*u+4*ε)) :
    c*δ*H/8 ≤ χ + ν*rate M z ∧ χ + ν*rate M z ≤ H*(3*(2*C*u+4*ε)+2*C*Z) ∧
    c*H/16 ≤ ν*shear M z ∧ ν*shear M z ≤ H*(2*C + 2*(2*C*u+4*ε)) := by
  obtain ⟨l₁,u₁,l₂,u₂⟩ := h.rates hc hC hu he hδ hz hz' hZ hsmall
  have hp := (show 0 ≤ H/2 by positivity).trans hν
  have hr := (show 0 ≤ c*δ/4 by positivity).trans l₁
  have hs := (show 0 ≤ c/8 by positivity).trans l₂
  refine ⟨?_, ?_, ?_, mul_le_mul hν' u₂ hs hH.le⟩
  · linarith only [mul_le_mul hν l₁ (by positivity) hp, hχ]
  · linarith only [mul_le_mul hν' u₁ hr hH.le, hχ']
  · linarith only [mul_le_mul hν l₂ (by positivity) hp]

end Bounds



/-! ## Coupling to the physical frames -/

open GsqgSingular.MovingFrame

theorem system_of_linear {M : ℝ → Mat} {v : ℝ → ℝ × ℝ}
    (hv : ∀ s ∈ Icc a b, HasDerivWithinAt v (M s (v s)) (Icc a b) s) :
    System a b (fun t => entries (M t)) (fun t => (v t).1) (fun t => (v t).2) := by
  constructor
  · intro t ht
    apply (hv t ht).hasFDerivWithinAt.fst.hasDerivWithinAt.congr_deriv
    rw [FlowJacobian.vector_components]
    simp [entries]
    ring
  · intro t ht
    apply (hv t ht).hasFDerivWithinAt.snd.hasDerivWithinAt.congr_deriv
    rw [FlowJacobian.vector_components]
    simp [entries]
    ring

theorem transpose_J (e x : ℝ × ℝ) : transpose (J e) x = -(J (transpose e x)) := by
  ext <;> simp [transpose_apply, dot, J_apply]
  ring

theorem transpose_dot {e : ℝ × ℝ} (he : dot e e = 1) (x y : ℝ × ℝ) :
    dot (transpose e x) (transpose e y) = dot x y := by
  rw [transpose_apply, transpose_apply]
  simp only [dot, J_apply] at *
  linarith only [congrArg (fun z => z*(x.1*y.1+x.2*y.2)) he]

private theorem sub_apply (A B : Mat) (x : ℝ × ℝ) : (A-B) x = A x - B x := rfl

private theorem smul_apply (c : ℝ) (A : Mat) (x : ℝ × ℝ) : (c • A) x = c • A x := rfl

section Relative
variable {T : ℝ} {M N : ℝ → Mat} (F : Frame T M) (G : Frame T N)

/-- The normalized first column g⁻¹ Oᵀ Fⱼ e₁ in Step 1 of Lemma 6.8. -/
def relative (t : ℝ) : ℝ × ℝ :=
  (F.g t)⁻¹ • transpose (F.e t) (G.g t • G.e t)

/-- The coefficient of the normalized system in physical time. -/
def relativeMatrix (t : ℝ) : Mat :=
  (transpose (F.e t)).comp ((N t).comp (rotation (F.e t))) -
    chi (M t) (F.e t) • ContinuousLinearMap.id ℝ (ℝ × ℝ) - omega (M t) (F.e t) • J

theorem relative_start : relative F G 0 = (1,0) := by
  simp [relative,F.g_zero,G.g_zero,F.e_zero,G.e_zero,transpose_apply,dot,J_apply]

theorem relative_length {t : ℝ} (ht : t ∈ Icc 0 T) :
    G.g t = F.g t * length (relative F G t).1 (relative F G t).2 := by
  have hf := F.positive t ht
  have hg := G.positive t ht
  have he : dot (relative F G t) (relative F G t) = ((F.g t)⁻¹ * G.g t)^2 := by
    rw [relative, map_smul, ← mul_smul]
    rw [show ∀ (q : ℝ) (p : ℝ × ℝ), dot (q • p) (q • p) = q^2 * dot p p by
      intro q p; simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring]
    rw [transpose_dot (F.unit t ht), G.unit t ht, mul_one]
  change _ = F.g t * √(_^2+_^2)
  rw [sq, sq]
  change _ = F.g t * √(dot (relative F G t) (relative F G t))
  rw [he, Real.sqrt_sq (by positivity)]
  field_simp

theorem relative_deriv {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (relative F G) (relativeMatrix F (N := N) t (relative F G t))
      (Icc 0 T) t := by
  have hf := (F.positive t ht).ne'
  have htrans := transpose.hasFDerivAt.comp_hasDerivWithinAt t (F.de _ ht)
  have hc := htrans.clm_apply (G.first_column ht)
  apply (((F.dg t ht).inv hf).fun_smul hc).congr_deriv
  let w := G.g t • G.e t
  let q := F.g t
  change q⁻¹ • (transpose (omega (M t) (F.e t) • J (F.e t)) w +
      transpose (F.e t) (N t w)) +
    (-(chi (M t) (F.e t) * q) / q ^ 2) • transpose (F.e t) w = _
  unfold w q
  simp only [relativeMatrix, relative, sub_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, transpose_J, rotation_transpose (F.unit t ht)]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> field_simp <;> ring

/-- Passing from physical time to strip time by an inverse clock, including
the endpoints. No derivative of the time-dependent matrix is used. -/
theorem relative_system {clock ν : ℝ → ℝ}
    (hm : MapsTo clock (Icc a b) (Icc 0 T))
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt clock ((ν (clock s))⁻¹) (Icc a b) s) :
    System a b (fun s => entries ((ν (clock s))⁻¹ • relativeMatrix F (N := N) (clock s)))
      (fun s => (relative F G (clock s)).1) (fun s => (relative F G (clock s)).2) := by
  apply system_of_linear (v := relative F G ∘ clock)
  exact fun s hs => (relative_deriv F G (hm hs)).scomp s (hd s hs) hm

end Relative

/-! ## Rate identities without trigonometric branches -/

theorem transposed_J (e x : ℝ × ℝ) : transpose e (J x) = J (transpose e x) := by
  ext <;> simp [transpose_apply, dot, J_apply]; ring

theorem rate_in_axes (M : Mat) (u : ℝ × ℝ) (hu : dot u u = 1)
    (hu₁ : u.1 ≠ 0) :
    chi M u = rate (entries M) (u.2 / u.1) ∧
    MovingFrame.shear M u = shear (entries M) (u.2 / u.1) := by
  have hd : 1 + (u.2/u.1)^2 = 1 / u.1^2 := by
    unfold dot at hu
    field_simp
    linarith
  unfold chi MovingFrame.shear omega rate shear
  rw [hd, FlowJacobian.vector_components M u, FlowJacobian.vector_components M (J u)]
  simp only [entries,dot,J_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor <;> field_simp <;> ring

theorem scaled_entries (B : Mat) (χ ω ν : ℝ) (hn : ν ≠ 0) (z : ℝ) :
    let V := entries (ν⁻¹ • (B - χ • ContinuousLinearMap.id ℝ (ℝ × ℝ) - ω • J))
    rate (entries B) z = χ + ν * rate V z ∧
    shear (entries B) z = ν * shear V z := by
  have hp : 0 < 1+z^2 := by positivity
  simp only [rate, shear, entries, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    J_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> field_simp <;> ring

/-- The physical quantities χⱼ and b*,ⱼ are exactly the two combinations
estimated in `Bounds.physical_rates` for C = ν⁻¹ relativeMatrix. -/
theorem frame_rates {T : ℝ} {M N : ℝ → Mat} (F : Frame T M) (G : Frame T N)
    {t ν : ℝ} (ht : t ∈ Icc 0 T) (hn : ν ≠ 0) (hx : 0 < (relative F G t).1) :
    let z := (relative F G t).2 / (relative F G t).1
    let V := entries (ν⁻¹ • relativeMatrix F (N := N) t)
    chi (N t) (G.e t) = chi (M t) (F.e t) + ν * rate V z ∧
    MovingFrame.shear (N t) (G.e t) = ν * shear V z := by
  let e := F.e t
  let u := transpose e (G.e t)
  let B := (transpose e).comp ((N t).comp (rotation e))
  let w := (F.g t)⁻¹ * G.g t
  have hw : 0 < w := mul_pos (inv_pos.mpr (F.positive _ ht)) (G.positive _ ht)
  have he : dot e e = 1 := F.unit t ht
  have hu : dot u u = 1 := (transpose_dot he _ _).trans (G.unit t ht)
  have hv : relative F G t = w • u := by rw [relative, map_smul, ← mul_smul]
  rw [hv] at hx
  change 0 < w * u.1 at hx
  have hx₁ := (pos_of_mul_pos_right hx hw.le).ne'
  have hz : (relative F G t).2 / (relative F G t).1 = u.2 / u.1 := by
    rw [hv]
    change w * u.2 / (w * u.1) = _
    rw [mul_div_mul_left _ _ hw.ne']
  have hmap (p : ℝ × ℝ) : B (transpose e p) = transpose e (N t p) := by
    simp only [B, ContinuousLinearMap.comp_apply, rotation_transpose he]
  have hχ : chi (N t) (G.e t) = chi B u := by
    rw [chi,chi]
    unfold u
    rw [hmap,transpose_dot he]
  have hs : MovingFrame.shear (N t) (G.e t) = MovingFrame.shear B u := by
    unfold MovingFrame.shear omega u
    rw [← transposed_J, hmap, hmap, transpose_dot he, transpose_dot he]
  obtain ⟨h₁,h₂⟩ := rate_in_axes B u hu hx₁
  rw [hz, hχ, hs, h₁, h₂]
  exact scaled_entries B _ _ ν hn _


/-! ## Substitution of the strip exponents -/

open Filter
open scoped Topology

/-- Parameters independent of L. We write t = L⁻¹. The interval J has length at
most U/t⁴¹. On its final 2u/t⁴⁰ units of rescaled time the wave has amplitude
at least βt⁷⁸. The desired slope there is κt³⁹ after an initial u/t⁴⁰ units. -/
structure Constants (c C K κ u U β : ℝ) : Prop where
  cpos : 0 < c
  Cpos : 0 < C
  Klarge : 1 ≤ K
  Kbound : 6*C+12 < c*K^2
  κpos : 0 < κ
  κle : κ ≤ 1
  upos : 0 < u
  Upos : 0 < U
  βpos : 0 < β
  gain : 2*C*κ^2 < c*β

theorem choose_constants {u U β : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hu : 0 < u) (hU : 0 < U) (hβ : 0 < β) :
    ∃ K κ : ℝ, Constants c C K κ u U β := by
  let K := 1 + √((6*C+12)/c)
  let κ := min 1 (√(c*β/(4*C)))
  have hkp : 0 < κ := by unfold κ; positivity
  have h1 : κ^2 ≤ c*β/(4*C) := by
    have hl : |κ| ≤ |√(c*β/(4*C))| := by
      rw [abs_of_pos hkp, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact min_le_right _ _
    exact (sq_le_sq.mpr hl).trans (Real.sq_sqrt (by positivity)).le
  have h2 : (6*C+12)/c < K^2 := by
    unfold K
    nlinarith only [Real.sq_sqrt (show 0 ≤ (6*C+12)/c by positivity),
      Real.sqrt_nonneg ((6*C+12)/c)]
  refine ⟨K,κ,hc,hC,le_add_of_nonneg_right (Real.sqrt_nonneg _),(div_lt_iff₀' hc).mp h2,
    hkp,min_le_left _ _,hu,hU,hβ,?_⟩
  linarith only [(le_div_iff₀ (by positivity : 0 < 4*C)).mp h1, mul_pos hc hβ]

set_option maxRecDepth 4096

/-- Explicit smallness conditions after cancelling common powers. All powers
below have positive exponents. The largest-time power is paid for before
sending the scale to infinity. -/
structure Small (c C K κ u U β t : ℝ) : Prop where
  pos : 0 < t
  one : t ≤ 1
  low : 2*C*t^350 ≤ c
  duration : t^50 + (7+2*C)*U*t^9 ≤ 1
  slope : t^311 ≤ κ
  upper : 2*K*t^39 ≤ 1/2
  gain : 2*κ*t/u < c*β - 2*t^322 - (2*C*t^39+4*t^361)*κ - 2*C*κ^2
  diag : 2*C*t^39+4*t^361 ≤ c*κ/16
  ratio : (2*C*t^27+4*t^349+2*C*t^299)*U + 2*K^2*t^68 ≤ 1/2
  grow : 2*t ≤ c*κ*u/4
  old : (4*t^359+2*C*K*t^109)*U ≤ 1

variable {K κ u U β t : ℝ}

private theorem continuous_event_lt {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : f 0 < g 0) : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), f t < g t :=
  hf.continuousAt.eventually_lt hg.continuousAt h

set_option maxHeartbeats 1000000 in
/-- One threshold suffices for the entire late-time argument, independent
of the strip index and of the coefficient paths. -/
theorem small_eventually (h : Constants c C K κ u U β) :
    ∀ᶠ L : ℝ in atTop, Small c C K κ u U β L⁻¹ := by
  have hc := h.cpos
  have hκ := h.κpos
  have hu := h.upos
  have small : ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      t < 1 ∧ 2*C*t^350 < c ∧ t^50 + (7+2*C)*U*t^9 < 1 ∧ t^311 < κ ∧
      2*K*t^39 < 1/2 ∧
      2*κ*t/u < c*β - 2*t^322 - (2*C*t^39+4*t^361)*κ - 2*C*κ^2 ∧
      2*C*t^39+4*t^361 < c*κ/16 ∧
      (2*C*t^27+4*t^349+2*C*t^299)*U + 2*K^2*t^68 < 1/2 ∧
      2*t < c*κ*u/4 ∧ (4*t^359+2*C*K*t^109)*U < 1 := by
    refine Filter.Eventually.and ?_ <|
      Filter.Eventually.and ?_ <|
      Filter.Eventually.and ?_ <|
      Filter.Eventually.and ?_ <|
      Filter.Eventually.and ?_ <|
      Filter.Eventually.and ?_ <|
      Filter.Eventually.and ?_ <|
      Filter.Eventually.and ?_ <|
      Filter.Eventually.and ?_ <|
      ?_
    · exact continuous_event_lt continuous_id continuous_const zero_lt_one
    · exact continuous_event_lt (continuous_const.mul (continuous_id.pow 350)) continuous_const
        (by simp [hc])
    · exact continuous_event_lt ((continuous_id.pow 50).add
        (continuous_const.mul (continuous_id.pow 9))) continuous_const (by simp)
    · exact continuous_event_lt (continuous_id.pow 311) continuous_const (by simp [hκ])
    · exact continuous_event_lt (continuous_const.mul (continuous_id.pow 39))
        continuous_const (by norm_num)
    · refine continuous_event_lt ((continuous_const.mul continuous_id).div_const _)
        (((continuous_const.sub (continuous_const.mul (continuous_id.pow 322))).sub
          (((continuous_const.mul (continuous_id.pow 39)).add
            (continuous_const.mul (continuous_id.pow 361))).mul continuous_const)).sub
              continuous_const) ?_
      simp
      linarith only [h.gain]
    · exact continuous_event_lt ((continuous_const.mul (continuous_id.pow 39)).add
        (continuous_const.mul (continuous_id.pow 361))) continuous_const
          (by simp; positivity)
    · exact continuous_event_lt (((((continuous_const.mul (continuous_id.pow 27)).add
        (continuous_const.mul (continuous_id.pow 349))).add
          (continuous_const.mul (continuous_id.pow 299))).mul continuous_const).add
            (continuous_const.mul (continuous_id.pow 68))) continuous_const (by norm_num)
    · exact continuous_event_lt (continuous_const.mul continuous_id) continuous_const
        (by simp; positivity)
    · exact continuous_event_lt (((continuous_const.mul (continuous_id.pow 359)).add
        (continuous_const.mul (continuous_id.pow 109))).mul continuous_const) continuous_const
          (by simp)
  filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually small] with L hp hL
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hL
  exact ⟨inv_pos.mpr hp,h₁.le,h₂.le,h₃.le,h₄.le,h₅.le,h₆,h₇.le,h₈.le,h₉.le,h₁₀.le⟩

namespace Small
variable (s : Small c C K κ u U β t) (h : Constants c C K κ u U β)
include s h

theorem lower (hdur : b-a ≤ U/t^41) :
    Lower a b c C (t^400) (t^400) (t^350) := by
  have ht := s.pos
  have hC := h.Cpos
  refine ⟨by positivity, by positivity, pow_le_one₀ ht.le s.one, s.low, ?_, ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_of_le_one ht.le s.one (by norm_num)
  · calc
      _ ≤ t^400 + (7+2*C)*t^400*(U/t^41) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hdur (by positivity)) _
      _ = (t^50 + (7+2*C)*U*t^9)*t^350 := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) s.duration

theorem terminal_gain :
    2 * (κ*t^39) / (u/t^40) < c * (β*t^78) - 2*t^400 -
      (2*C*t^78+4*t^400)*(κ*t^39) - 2*C*(κ*t^39)^2 := by
  have ht := s.pos
  have hu := h.upos
  calc
    _ = 2*κ*t/u * t^78 := by field_simp
    _ < _ := mul_lt_mul_of_pos_right s.gain (show 0 < t^78 by positivity)
    _ = _ := by ring

theorem ratio_cost (hdur : b-a ≤ U/t^41) :
    (2*C*t^78 + 4*t^400 + 2*C*t^350)*(b-a) + (2*K*t^39)^2/2 ≤ t^10/2 := by
  have ht := s.pos
  have hC := h.Cpos
  calc
    _ ≤ (2*C*t^78 + 4*t^400 + 2*C*t^350)*(U/t^41) + (2*K*t^39)^2/2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hdur (by positivity)) _
    _ = ((2*C*t^27+4*t^349+2*C*t^299)*U+2*K^2*t^68)*t^10 := by field_simp
    _ ≤ (1/2)*t^10 := mul_le_mul_of_nonneg_right s.ratio (by positivity)
    _ = _ := by ring

end Small


/-- The late problem after scaling with t = L⁻¹. The duration estimates
are uniform for both the first strip and the later strips. -/
structure Late (a b c C K κ u U β t : ℝ) (A : ℝ → Entries) (r x y : ℝ → ℝ) : Prop where
  consts : Constants c C K κ u U β
  small : Small c C K κ u U β t
  strip : Strip a b c C (t^400) (t^78) A r x y
  time_lo : 2*(u/t^40) ≤ b-a
  time_hi : b-a ≤ U/t^41
  rmin : ∀ s ∈ Icc (b-2*(u/t^40)) b, β*t^78 ≤ r s
  init_lo : -(t^400)*x a ≤ y a
  init_hi : y a ≤ t^400*x a
  init_log : |log (x a)| ≤ 1

private theorem sqrt_r₀ (ht : 0 < t) : √(t^78) = t^39 := by
  have e : t^78 = (t^39)^2 := by ring
  rw [e, Real.sqrt_sq (by positivity)]

namespace Late
variable (h : Late a b c C K κ u U β t A r x y)
include h

theorem positive : ∀ s ∈ Icc a b, 0 < x s :=
  h.strip.positive (h.small.lower h.consts h.time_hi) h.init_lo

theorem floor : ∀ s ∈ Icc a b, -(t^350) ≤ y s / x s :=
  fun _ hs => (h.strip.lower (h.small.lower h.consts h.time_hi) h.init_lo hs).2

theorem cap : K*(√(t^78)+t^150) ≤ 2*K*t^39 := by
  have hk := h.consts.Klarge
  rw [sqrt_r₀ h.small.pos]
  have hη : t^150 ≤ t^39 := pow_le_pow_of_le_one h.small.pos.le h.small.one (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hη (by linarith : 0 ≤ K)]

theorem upper : ∀ s ∈ Icc a b, y s / x s ≤ K*(√(r s)+t^150) := by
  have ht := h.small.pos
  have hk := h.consts.Klarge
  intro s hs
  apply h.strip.upper h.positive (by linarith) (by positivity) _ h.consts.Kbound _ _ hs
  · rw [← pow_mul]
    exact pow_le_pow_of_le_one ht.le h.small.one (by norm_num)
  · apply h.init_hi.trans
    apply mul_le_mul_of_nonneg_right _ h.strip.start.le
    exact (pow_le_pow_of_le_one ht.le h.small.one (show 150 ≤ 400 by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) hk)
  · exact h.cap.trans (h.small.upper.trans (by norm_num))

theorem abs_slope : ∀ s ∈ Icc a b, |y s/x s| ≤ 2*K*t^39 := by
  have ht := h.small.pos
  have hk := h.consts.Klarge
  intro s hs
  apply abs_le.mpr
  constructor
  · apply le_trans _ (h.floor s hs)
    apply neg_le_neg
    exact (pow_le_pow_of_le_one ht.le h.small.one (show 39 ≤ 350 by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  · exact (h.upper s hs).trans ((mul_le_mul_of_nonneg_left
      (add_le_add_left (Real.sqrt_le_sqrt (h.strip.amp s hs).2) _) (by linarith)).trans h.cap)

theorem terminal : ∀ s ∈ Icc (b-u/t^40) b, κ*t^39 ≤ y s/x s := by
  have ht := h.small.pos
  have hu := h.consts.upos
  have hw : 0 < u/t^40 := by positivity
  intro s hs
  apply h.strip.terminal (h.small.lower h.consts h.time_hi) h.init_lo hw _ _
    (h.rmin (s-u/t^40) ⟨by linarith [hs.1],by linarith [hs.2]⟩) (h.small.terminal_gain h.consts)
  · calc
      t^350 = t^311 * t^39 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.small.slope (by positivity)
  · exact ⟨by linarith [h.time_lo,hs.1], hs.2⟩

theorem ratio {v w : ℝ} (hv : a ≤ v) (hvw : v ≤ w) (hw : w ≤ b) :
    length (x v) (y v) ≤ (1+t^10)*length (x w) (y w) :=
  h.strip.ratio (pow_nonneg h.small.pos.le 350) h.positive
    (fun s hs => ⟨h.floor s hs,h.abs_slope s hs⟩) (pow_nonneg h.small.pos.le 10)
    (pow_le_one₀ h.small.pos.le h.small.one)
    (h.small.ratio_cost h.consts h.time_hi) hv hvw hw

theorem growth_lower :
    c*κ*u/4/t ≤ log (length (x b) (y b)) := by
  have ht := h.small.pos
  have hc := h.consts.cpos
  have hC := h.consts.Cpos
  have hκ := h.consts.κpos
  have hu := h.consts.upos
  have hw : 0 < u/t^40 := by positivity
  have hu' : b-u/t^40 ∈ Icc a b := ⟨by linarith [h.time_lo], by linarith⟩
  have hlow := h.strip.terminal_length (pow_nonneg ht.le 350)
    (mul_nonneg hκ.le (pow_nonneg ht.le 39)) hu' h.positive h.floor h.terminal
  have hmain : c/2*(κ*t^39)*(u/t^40) = 2*(c*κ*u/4/t) := by field_simp; norm_num
  have hmain' : 2 ≤ c*κ*u/4/t := (le_div_iff₀ ht).mpr h.small.grow
  have ht10 : t^10 ≤ 1 := pow_le_one₀ ht.le h.small.one
  linarith only [hlow,hmain,hmain',ht10,h.small.ratio_cost h.consts h.time_hi,
    sq_nonneg (2*K*t^39), (abs_le.mp h.init_log).1,
    show 0 ≤ 2*C*t^350*(u/t^40) by positivity]

theorem growth_upper {k k₀ : ℝ} (hk₀ : 0 < k₀) (hk : k₀*t^40 ≤ k)
    (hp : ∀ s ∈ Icc a b, HasDerivWithinAt (fun v => √(r v)) (k*√(r s)) (Icc a b) s) :
    log (length (x b) (y b)) ≤ (2*C*(1+K)/k₀ + 3)/t := by
  have ht := h.small.pos
  have hC := h.consts.Cpos
  have hK : 0 < K := by linarith [h.consts.Klarge]
  have hu := h.consts.upos
  have hab : a ≤ b := by linarith [h.time_lo,show 0 ≤ u/t^40 by positivity]
  have hkp : 0 < k₀*t^40 := by positivity
  have hhi := h.strip.length_upper hab hK (pow_nonneg ht.le 150) (hkp.trans_le hk)
    h.positive (pow_le_one₀ ht.le h.small.one) hp h.upper
    (h.abs_slope _ (right_mem_Icc.mpr hab))
  have hmain : 2*C*(1+K)/k*√(t^78) ≤ 2*C*(1+K)/k₀/t := by
    rw [sqrt_r₀ ht]
    calc
      _ ≤ 2*C*(1+K)/(k₀*t^40)*t^39 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hkp hk) (by positivity)
      _ = _ := by field_simp
  have hold : (4*t^400 + 2*C*K*t^150)*(b-a) ≤ 1 := by
    calc
      _ ≤ (4*t^400 + 2*C*K*t^150)*(U/t^41) := mul_le_mul_of_nonneg_left
        h.time_hi (by positivity)
      _ = (4*t^359 + 2*C*K*t^109)*U := by field_simp
      _ ≤ _ := h.small.old
  have hz : (2*K*t^39)^2 ≤ 1 := pow_le_one₀ (by positivity) (h.small.upper.trans (by norm_num))
  have hmain' : 3 ≤ 3/t := (le_div_iff₀ ht).mpr (by linarith [h.small.one])
  rw [add_div]
  linarith only [hhi,hmain,hold,hz,hmain',(abs_le.mp h.init_log).2]


end Late

/-- The amplitude in `ou:par1`, expressed in t = 1/L. -/
def wave (t f s : ℝ) := t^78 * Real.exp (f*t^40*s)

theorem wave_sqrt (ht : 0 < t) (f s : ℝ) :
    √(wave t f s) = t^39 * Real.exp (f*t^40/2*s) := by
  have hm : wave t f s = (t^39 * Real.exp (f*t^40/2*s))^2 := by
    rw [wave,mul_pow,sq (Real.exp _),← Real.exp_add]
    ring_nf
  rw [hm,Real.sqrt_sq (by positivity)]

theorem wave_deriv (ht : 0 < t) (a f s : ℝ) :
    HasDerivWithinAt (fun v => √(wave t f v))
      (f*t^40/2*√(wave t f s)) (Icc a 0) s := by
  simp only [wave_sqrt ht]
  convert ((((hasDerivAt_id' s).const_mul (f*t^40/2)).exp).const_mul (t^39)).hasDerivWithinAt
    using 1
  ring

theorem wave_mono (ht : 0 < t) {f : ℝ} (hf : 0 < f) :
    Monotone (wave t f) := by
  intro v w hvw
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hvw (by positivity))) (by positivity)

theorem wave_last (ht : 0 < t) {f : ℝ} (hf : 0 < f) (hu : 2*f*u ≤ 1) :
    ∀ s ∈ Icc (0-2*(u/t^40)) 0, Real.exp (-1)*t^78 ≤ wave t f s := by
  intro s hs
  rw [wave,mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    -1 ≤ -(2*f*u) := by linarith
    _ = f*t^40*(0-2*(u/t^40)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs.1 (by positivity)

/-- Both choices of J, with one pair of constants independent of c₀ and τ. -/
theorem duration {f₀ f₁ f c₀ : ℝ} (ht : 0 < t) (ht' : t ≤ c₀)
    (hc : c₀ ≤ 1) (hf₀ : 0 < f₀) (hf : f₀ ≤ f) (hf' : f ≤ f₁)
    (hJ : a = -(1/t^40) ∨ a = -(c₀/(f*t^41))) :
    let u := min (1/2) (1/(4*f₁))
    2*f*u ≤ 1 ∧ 2*(u/t^40) ≤ 0-a ∧ 0-a ≤ max 1 (1/f₀) / t^41 := by
  intro u
  have hfpos := hf₀.trans_le hf
  have hf₁ := hfpos.trans_le hf'
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1/(4*f₁) := min_le_right _ _
  have hk : 2*f*u ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*f₁)).mp hu',
      mul_le_mul_of_nonneg_right hf' hu.le]
  refine ⟨hk,?_⟩
  rcases hJ with rfl|rfl
  · simp only [sub_neg_eq_add,zero_add]
    constructor
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by linarith [show u ≤ 1/2 from min_le_left _ _]) (by positivity)
    · calc
        _ = t/t^41 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right
          ((ht'.trans hc).trans (le_max_left _ _)) (by positivity)
  · simp only [sub_neg_eq_add,zero_add]
    constructor
    · calc
        _ = 2*f*u*t/(f*t^41) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right ((mul_le_of_le_one_left ht.le hk).trans ht')
          (by positivity)
    · calc
        _ = c₀ / f / t^41 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right
          ((div_le_div₀ zero_le_one hc hf₀ hf).trans (le_max_right _ _)) (by positivity)

/-- The passage from (S4) and the entrywise perturbation in Step 4
to the four coefficient estimates used by the comparison argument. -/
theorem Bounds.of_S4 {M N : Entries}
    (htrace : M.a + M.d = 0) (hb : c ≤ M.b ∧ M.b ≤ C)
    (ha : |M.a| ≤ C*u + ε) (hc : c*u - ε ≤ M.c ∧ M.c ≤ C*u + ε)
    (he : ε ≤ c/2) (h₁ : |N.a - M.a| ≤ ε) (h₂ : |N.b - M.b| ≤ ε)
    (h₃ : |N.c - M.c| ≤ ε) (h₄ : |N.d - M.d| ≤ ε) :
    Bounds N c C u ε := by
  have hd : |M.d| ≤ C*u + ε := by
    rw [show M.d = -M.a by linarith,abs_neg]
    exact ha
  have hna := (abs_le.mp h₁)
  have hnb := (abs_le.mp h₂)
  have hnc := (abs_le.mp h₃)
  have hnd := (abs_le.mp h₄)
  have he' := (abs_nonneg _).trans h₁
  refine ⟨by linarith,by linarith,?_,by linarith,by linarith⟩
  have hna' : |N.a| ≤ C*u + 2*ε := abs_le.mpr (by have := abs_le.mp ha; constructor <;> linarith)
  have hnd' : |N.d| ≤ C*u + 2*ε := abs_le.mpr (by have := abs_le.mp hd; constructor <;> linarith)
  linarith only [hna',hnd']

namespace Late
variable (h : Late a b c C K κ u U β t A r x y)
include h

/-- Step 6. The background χ is allowed to be zero for the first strip. -/
theorem physical {s H ν χ : ℝ} (hs : s ∈ Icc (b-u/t^40) b)
    (hH : 0 < H) (hν : H/2 ≤ ν) (hν' : ν ≤ H) (hχ : 0 ≤ χ) (hχ' : χ ≤ H*t^100) :
    let z := y s/x s
    c*κ/8*(H*t^39) ≤ χ + ν*rate (A s) z ∧
      χ + ν*rate (A s) z ≤ (1 + 3*c*κ/16 + 4*C*K)*(H*t^39) ∧
    c*H/16 ≤ ν*shear (A s) z ∧ ν*shear (A s) z ≤ H*(2*C + c*κ/8) := by
  intro z
  have ht := h.small.pos
  have hc := h.consts.cpos
  have hC := h.consts.Cpos
  have hκ := h.consts.κpos
  have hu := h.consts.upos
  have hs' : s ∈ Icc a b :=
    ⟨by linarith [h.time_lo,hs.1, show 0 ≤ u/t^40 by positivity],hs.2⟩
  have hsmall : 2*C*r s+4*t^400 ≤ c*(κ*t^39)/16 := by
    calc
      _ ≤ 2*C*t^78+4*t^400 := add_le_add_left
        (mul_le_mul_of_nonneg_left (h.strip.amp _ hs').2 (by positivity)) _
      _ = (2*C*t^39 + 4*t^361)*t^39 := by ring
      _ ≤ c*κ/16*t^39 := mul_le_mul_of_nonneg_right h.small.diag (by positivity)
      _ = _ := by ring
  have hr := (h.strip.amp s hs').1
  have hz : z ≤ 2*K*t^39 := (le_abs_self _).trans (h.abs_slope _ hs')
  obtain ⟨l₁,u₁,l₂,u₂⟩ := (h.strip.entry _ hs').physical_rates hc hC hr h.strip.εpos
    (by positivity) (h.terminal _ hs) hz h.small.upper hsmall hH hν hν'
    (χ := 0) le_rfl (by positivity)
  have hg := mul_le_mul_of_nonneg_left hsmall hH.le
  have h1 : H*t^100 ≤ H*t^39 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht.le h.small.one (by norm_num)) hH.le
  dsimp [z] at *
  refine ⟨by linarith only [l₁,hχ], by linarith only [u₁,hχ',h1,hg], l₂, ?_⟩
  have h2 : c*κ*H*t^39 ≤ c*κ*H := mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ ht.le h.small.one)
  linarith only [u₂,hg,h2]

end Late

/-- The input of Steps 4–6. Here A denotes the full rescaled matrix,
B the datum in (S4). The estimates only use pointwise control of A-B. -/
structure Problem (a c C f t : ℝ) (A : ℝ → Entries) (x y : ℝ → ℝ) : Prop where
  ode : System a 0 A x y
  s4 : ∀ s ∈ Icc a 0, ∃ B : Entries, B.a + B.d = 0 ∧
    (c ≤ B.b ∧ B.b ≤ C) ∧ |B.a| ≤ C*wave t f s + t^400 ∧
    (c*wave t f s - t^400 ≤ B.c ∧ B.c ≤ C*wave t f s + t^400) ∧
    |(A s).a - B.a| ≤ t^400 ∧ |(A s).b - B.b| ≤ t^400 ∧
    |(A s).c - B.c| ≤ t^400 ∧ |(A s).d - B.d| ≤ t^400
  x_init : |x a-1| ≤ 1/2
  y_init : |y a| ≤ t^400/2

/-- A common terminal subinterval of length u L⁴⁰ for the first and
subsequent strips. It contains s(Iⱼ) when ν ≤ H there. -/
def window (f₁ : ℝ) := min (1/2) (1/(4*f₁))

theorem Problem.late {f f₀ f₁ c₀ : ℝ} (p : Problem a c C f t A x y)
    (h : Constants c C K κ (window f₁) (max 1 (1/f₀)) (Real.exp (-1)))
    (s : Small c C K κ (window f₁) (max 1 (1/f₀)) (Real.exp (-1)) t)
    (he : t^400 ≤ c/2) (ht : t ≤ c₀) (hc : c₀ ≤ 1)
    (hf₀ : 0 < f₀) (hf : f₀ ≤ f) (hf' : f ≤ f₁)
    (hJ : a = -(1/t^40) ∨ a = -(c₀/(f*t^41))) :
    Late a 0 c C K κ (window f₁) (max 1 (1/f₀)) (Real.exp (-1)) t A (wave t f) x y := by
  obtain ⟨hmin,hlo,hhi⟩ := duration s.pos ht hc hf₀ hf hf' hJ
  have hxp : 1/2 ≤ x a := by linarith [(abs_le.mp p.x_init).1]
  have hx : 0 < x a := by linarith
  have hfpos := hf₀.trans_le hf
  have hp := s.pos
  have hε : 0 ≤ t^400 := by positivity
  refine ⟨h,s,⟨p.ode,?_,?_,(wave_mono hp hfpos).monotoneOn _,hx,h.cpos,h.Cpos,by positivity⟩,
    hlo,hhi,wave_last hp hfpos hmin,?_,?_,?_⟩
  · intro v hv
    obtain ⟨B,htr,hb,ha,hc',ha',hb',hc'',hd'⟩ := p.s4 v hv
    exact Bounds.of_S4 htr hb ha hc' he ha' hb' hc'' hd'
  · intro v hv
    refine ⟨by unfold wave; positivity, (wave_mono hp hfpos hv.2).trans ?_⟩
    simp [wave]
  · linarith only [mul_le_mul_of_nonneg_left hxp hε,(abs_le.mp p.y_init).1]
  · linarith only [mul_le_mul_of_nonneg_left hxp hε,(abs_le.mp p.y_init).2]
  · apply abs_le.mpr
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    have hi' : (x a)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hx).mpr (by linarith)
    rw [Real.log_inv] at hi
    exact ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos hx,(abs_le.mp p.x_init).2]⟩

/-- Scalar conclusions of Steps 4–6, restricted to J. -/
structure Estimates (a c C K κ f₀ f₁ t : ℝ) (A : ℝ → Entries) (x y : ℝ → ℝ) : Prop where
  positive : ∀ s ∈ Icc a 0, 0 < x s
  slope : ∀ s ∈ Icc a 0, -(t^350) ≤ y s / x s ∧ |y s / x s| ≤ 2*K*t^39
  last : ∀ s ∈ Icc (0-window f₁/t^40) 0, κ*t^39 ≤ y s / x s
  ratio : ∀ v w, a ≤ v → v ≤ w → w ≤ 0 →
    length (x v) (y v) ≤ (1+t^10)*length (x w) (y w)
  lower : c*κ*window f₁/4/t ≤ log (length (x 0) (y 0))
  upper : log (length (x 0) (y 0)) ≤ (2*C*(1+K)/(f₀/2) + 3)/t
  physical : ∀ s ∈ Icc (0-window f₁/t^40) 0, ∀ H ν χ : ℝ, 0 < H → H/2 ≤ ν → ν ≤ H →
    0 ≤ χ → χ ≤ H*t^100 →
    let z := y s/x s
    c*κ/8*(H*t^39) ≤ χ + ν*rate (A s) z ∧
      χ + ν*rate (A s) z ≤ (1 + 3*c*κ/16 + 4*C*K)*(H*t^39) ∧
    c*H/16 ≤ ν*shear (A s) z ∧ ν*shear (A s) z ≤ H*(2*C + c*κ/8)

/-- Lemma 6.8, the rescaled stretching theorem on J. Constants are chosen
before c₀. The threshold in L is uniform in the frequency f, the choice of
strip, the data and the solutions. In the left alternative a = -T, in the
right alternative a = -S. -/
theorem scalar_stretching {f₀ f₁ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) :
    ∃ K κ : ℝ, 1 ≤ K ∧ 0 < κ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 →
      ∀ᶠ L : ℝ in atTop, ∀ f a : ℝ, f₀ ≤ f → f ≤ f₁ →
        (a = -(L^40) ∨ a = -(c₀*L^41/f)) →
        ∀ (A : ℝ → Entries) (x y : ℝ → ℝ),
          Problem a c C f L⁻¹ A x y → Estimates a c C K κ f₀ f₁ L⁻¹ A x y := by
  obtain ⟨K,κ,h⟩ := choose_constants hc hC
    (show 0 < window f₁ by unfold window; positivity)
    (show 0 < max 1 (1/f₀) by positivity) (Real.exp_pos (-1))
  refine ⟨K,κ,h.Klarge,h.κpos,?_⟩
  intro c₀ hc₀ hc₀'
  have hε : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t^400 < c/2 :=
    continuous_event_lt (continuous_id.pow 400) continuous_const (by simp; positivity)
  filter_upwards [small_eventually h, tendsto_inv_atTop_zero.eventually hε,
      tendsto_inv_atTop_zero.eventually (gt_mem_nhds hc₀)] with L hL he ht
  intro f a hf hf' ha A x y p
  have hLp := inv_pos.mp hL.pos
  have hfp := hf₀.trans_le hf
  have hJ : a = -(1/(L⁻¹)^40) ∨ a = -(c₀/(f*(L⁻¹)^41)) := by
    rcases ha with h1|h2
    · left; rw [h1]; field_simp
    · right; rw [h2]; field_simp
  have d := p.late h hL he.le ht.le hc₀' hf₀ hf hf' hJ
  refine ⟨d.positive,fun s hs => ⟨d.floor s hs,d.abs_slope s hs⟩, d.terminal,
    fun _ _ hv hw hr => d.ratio hv hw hr,d.growth_lower,?_,
    fun _ hs _ _ _ => d.physical hs⟩
  apply d.growth_upper (by positivity) _ (fun s _ => wave_deriv hL.pos a f s)
  linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ (L⁻¹)^40 by positivity)]

/-- The rotated shear, without choosing an angular branch. -/
theorem shear_components (M : Mat) (e : ℝ × ℝ) :
    MovingFrame.shear M e =
      ((entries M).b+(entries M).c)*(e.1^2-e.2^2) +
      ((entries M).d-(entries M).a)*(2*e.1*e.2) := by
  rw [MovingFrame.shear,omega,FlowJacobian.vector_components M (J e),
    FlowJacobian.vector_components M e]
  simp only [entries, dot, J_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem shear_bound (M : Mat) {e : ℝ × ℝ} (he : dot e e = 1)
    (ha : |(entries M).a| ≤ ε) (hb : |(entries M).b| ≤ ε)
    (hc : |(entries M).c| ≤ ε) (hd : |(entries M).d| ≤ ε) :
    |MovingFrame.shear M e| ≤ 4*ε := by
  have h1 : |e.1^2-e.2^2| ≤ 1 := by
    unfold dot at he
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg e.1,sq_nonneg e.2]
  have h2 : |2*e.1*e.2| ≤ 1 := by
    unfold dot at he
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (e.1-e.2),sq_nonneg (e.1+e.2)]
  rw [shear_components]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hi := mul_le_of_le_one_right (abs_nonneg ((entries M).b+(entries M).c)) h1
  have hj := mul_le_of_le_one_right (abs_nonneg ((entries M).d-(entries M).a)) h2
  linarith only [hi,hj,abs_add_le (entries M).b (entries M).c,
    abs_sub (entries M).d (entries M).a,ha,hb,hc,hd]

theorem shear_opNorm (M : Mat) {e : ℝ × ℝ} (he : dot e e = 1) :
    |MovingFrame.shear M e| ≤ 4*‖M‖ := by
  have h1 : ‖M (1,0)‖ ≤ ‖M‖ := (M.le_opNorm _).trans (by simp)
  have h2 : ‖M (0,1)‖ ≤ ‖M‖ := (M.le_opNorm _).trans (by simp)
  apply shear_bound M he
  all_goals rw [← Real.norm_eq_abs]
  · exact (norm_fst_le _).trans h1
  · exact (norm_fst_le _).trans h2
  · exact (norm_snd_le _).trans h1
  · exact (norm_snd_le _).trans h2

/-- Step 6, the bound for |b_* - b₀| with the stated error constant. -/
theorem shear_error (M R : Mat) {e : ℝ × ℝ} (he : dot e e = 1)
    (ha : |(entries R).a| ≤ ε/2) (hb : |(entries R).b| ≤ ε/2)
    (hc : |(entries R).c| ≤ ε/2) (hd : |(entries R).d| ≤ ε/2) :
    |MovingFrame.shear (M+R) e - MovingFrame.shear M e| ≤ 2*ε := by
  have h : MovingFrame.shear (M+R) e - MovingFrame.shear M e = MovingFrame.shear R e := by
    simp only [MovingFrame.shear,omega,dot, show ∀ z, (M+R) z = M z + R z from fun _ => rfl,
      Prod.fst_add,Prod.snd_add]
    ring
  rw [h]
  linarith only [shear_bound R he ha hb hc hd]

section Physical
variable {T : ℝ} {M N : ℝ → Mat} (F : Frame T M) (G : Frame T N)

/-- Steps 6 and 8. Recover χⱼ, b_* and the matrix lower bound from the
actual moving frames. The conclusion holds throughout the terminal window,
so evaluation at T gives (M3). -/
theorem Estimates.frame {f₀ f₁ : ℝ} (h : Estimates a c C K κ f₀ f₁ t A x y)
    {s v H ν : ℝ} (hs : s ∈ Icc (0-window f₁/t^40) 0) (hsa : a ≤ s)
    (hv : v ∈ Icc 0 T)
    (hx : x s = (relative F G v).1) (hy : y s = (relative F G v).2)
    (hA : A s = entries (ν⁻¹ • relativeMatrix F (N := N) v))
    (hH : 0 < H) (hν : H/2 ≤ ν) (hν' : ν ≤ H)
    (hχ : 0 ≤ chi (M v) (F.e v)) (hχ' : chi (M v) (F.e v) ≤ H*t^100) :
    c*κ/8*(H*t^39) ≤ chi (N v) (G.e v) ∧
      chi (N v) (G.e v) ≤ (1 + 3*c*κ/16 + 4*C*K)*(H*t^39) ∧
    c*H/16 ≤ MovingFrame.shear (N v) (G.e v) ∧
      MovingFrame.shear (N v) (G.e v) ≤ H*(2*C + c*κ/8) ∧
    c*H/64 ≤ ‖N v‖ := by
  have hphys := h.physical _ hs H ν _ hH hν hν' hχ hχ'
  have hp := h.positive s ⟨hsa,hs.2⟩
  rw [hx] at hp
  have hν₀ : 0 < ν := by linarith
  obtain ⟨hr,hb⟩ := frame_rates F G hv hν₀.ne' hp
  dsimp only at hphys
  rw [hx,hy,hA,← hr,← hb] at hphys
  obtain ⟨l₁,u₁,l₂,u₂⟩ := hphys
  refine ⟨l₁,u₁,l₂,u₂,?_⟩
  linarith only [l₂,le_abs_self (MovingFrame.shear (N v) (G.e v)),
    shear_opNorm (N v) (G.unit _ hv)]

/-- Step 5. Multiplication by the old length introduces precisely one
new factor in the product pⱼ. -/
theorem transfer_ratio {v w p : ℝ} (hv : v ∈ Icc 0 T) (hw : w ∈ Icc 0 T)
    (hp : 0 ≤ p) (hprev : F.g v ≤ p * F.g w)
    (h : length (relative F G v).1 (relative F G v).2 ≤
      (1+t^10) * length (relative F G w).1 (relative F G w).2) :
    G.g v ≤ p*(1+t^10)*G.g w := by
  rw [relative_length F G hv, relative_length F G hw]
  have hw' := F.positive w hw
  apply (mul_le_mul hprev h (Real.sqrt_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem length_floor {v : ℝ} (hv : v ∈ Icc 0 T) (hsmall : t^10 ≤ 1)
    (h : length (relative F G 0).1 (relative F G 0).2 ≤
      (1+t^10) * length (relative F G v).1 (relative F G v).2) :
    F.g v/2 ≤ G.g v := by
  rw [relative_start] at h
  have hi : length 1 0 = 1 := by simp [length]
  rw [hi] at h
  have he := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ length (relative F G v).1 (relative F G v).2 from Real.sqrt_nonneg _)
  rw [relative_length F G hv]
  linarith only [mul_le_mul_of_nonneg_left h (F.positive _ hv).le,
    mul_le_mul_of_nonneg_left he (F.positive _ hv).le]

end Physical

end GsqgSingular.Stretch
