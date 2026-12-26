/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldWaveBase

@[expose] public section

/-!
# Exact horizontal translations of the shear and the first harmonic

For the harmonic the full Jacobian on the center line is a cosine
multiple of its value at the origin. This proof uses translation
invariance and evenness, without spectral assumptions.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.OldField
open MovingFrame Stretch

variable {α A B C κ : ℝ} {f g : Field} {U : Point → Point} {x : Point}

structure Shear (A : ℝ) (f : Field) : Prop extends Uniform A f where
  even : ∀ z, f (-z) = f z
  axis : ∀ x y : Point, x.2 = y.2 → f x = f y

def shearField (α : ℝ) (f : Field) (y : ℝ) := (safe α f (0,y)).1

def β₀ (α : ℝ) (f : Field) := (entries (fderiv ℝ (safe α f) 0)).b

def β₁ (α : ℝ) (f : Field) := (entries (fderiv ℝ (safe α f) 0)).c

theorem mat_sub_apply (A B : Mat) (x : Point) : (A-B) x = A x - B x := rfl
theorem mat_add_apply (A B : Mat) (x : Point) : (A+B) x = A x + B x := rfl

theorem fderiv_translate (_h : ContDiff ℝ ∞ U) (x a : Point) :
    fderiv ℝ (fun z => U (z+a)) x = fderiv ℝ U (x+a) := by
  exact fderiv_comp_add_right _

theorem norm_y (x : Point) : ‖x - (x.1,0)‖ = |x.2| := by
  simp [Prod.norm_def]

namespace Shear

variable (h : Shear A f)
include h

theorem velocity (α : ℝ) (x y : Point) (he : x.2 = y.2) :
    safe α f x = safe α f y := by
  have hh (z : Point) := h.axis (x-z) (y-z) (by simp [he])
  simp only [safe,PV.Convolution.exteriorVelocity,hh]

theorem gradient (α : ℝ) (ha : 1 < α) (x y : Point) (he : x.2 = y.2) :
    fderiv ℝ (safe α f) x = fderiv ℝ (safe α f) y := by
  have ht : (fun z => safe α f (z+x)) = fun z => safe α f (z+y) :=
    funext fun z => h.velocity α _ _ (by simp [he])
  have hh := congrArg (fun U : Point → Point => fderiv ℝ U 0) ht
  simpa only [fderiv_translate (h.smooth ha),zero_add] using hh

theorem first_zero (ha : 1 < α) (x : Point) : fderiv ℝ (safe α f) x (1,0) = 0 := by
  let r := fun t : ℝ => (t+x.1,x.2)
  have hr : HasDerivAt r ((1,0) : Point) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).add_const x.1).prodMk (hasDerivAt_const _ x.2)
  have hw := ((h.smooth ha).differentiable (by simp) (r 0)).hasFDerivAt.comp_hasDerivAt 0 hr
  have heq : safe α f ∘ r = (fun _ => safe α f x) :=
    funext fun t => h.velocity α (r t) x rfl
  rw [heq] at hw
  simpa only [r,zero_add,Prod.mk.eta] using hw.unique (hasDerivAt_const (0 : ℝ) (safe α f x))

theorem jacobian (ha : 1 < α) (x : Point) :
    fderiv ℝ (safe α f) x = EarlyStretch.base (entries (fderiv ℝ (safe α f) x)).b := by
  let D := fderiv ℝ (safe α f) x
  have ht := (h.odd ha h.even).trace x
  have h₀ : D (1,0) = 0 := h.first_zero ha x
  have h₁ : (D (0,1)).2 = 0 := by
    change (D (1,0)).1 + (D (0,1)).2 = 0 at ht
    simpa [h₀] using ht
  apply ContinuousLinearMap.ext
  intro v
  change D v = EarlyStretch.base (entries D).b v
  have hD : D v = v.2 • D (0,1) := by
    calc
      D v = D (v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point)) := by
        congr 1
        ext <;> simp
      _ = _ := by rw [map_add,map_smul,map_smul,h₀,smul_zero,zero_add]
  rw [hD,EarlyStretch.base_apply]
  ext <;> simp [entries,h₁,mul_comm]

theorem form (ha : 1 < α) (x : Point) :
    safe α f x = (shearField α f x.2,0) := by
  let V := fun z => (safe α f z).2
  have hd : Differentiable ℝ V := ((h.smooth ha).differentiable (by simp)).snd
  have hz (z) (_ : z ∈ (univ : Set Point)) : ‖fderiv ℝ V z‖ ≤ 0 := by
    have hg := ((h.smooth ha).differentiable (by simp) z).hasFDerivAt.snd
    have hzero : fderiv ℝ V z = 0 := by
      rw [show fderiv ℝ V z = _ from hg.fderiv,h.jacobian ha z]
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [hzero,norm_zero]
  have hh := (convex_univ (𝕜 := ℝ) (E := Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) hz (mem_univ 0) (mem_univ x)
  have h₀ : V 0 = 0 := congrArg Prod.snd (h.odd ha h.even).zero_at_origin
  rw [h₀,sub_zero,zero_mul,norm_le_zero_iff] at hh
  refine Prod.ext ?_ hh
  change (safe α f x).1 = (safe α f (0,x.2)).1
  rw [h.velocity α x (0,x.2) rfl]

theorem slope (ha : 1 < α) (hc : Control α C) (x : Point) :
    |(entries (fderiv ℝ (safe α f) x)).b| ≤ C*A ∧
    |(entries (fderiv ℝ (safe α f) x)).b - β₀ α f| ≤ C*A*|x.2| := by
  have hh := hc.change h.toUniform (x.1,0) x
  rw [h.gradient α ha (x.1,0) 0 rfl,norm_y] at hh
  exact ⟨(EarlyStretch.box_of_norm (hc.gradient h.toUniform x)).b,
    (EarlyStretch.box_of_norm hh).b⟩

theorem drift (ha : 1 < α) (hc : Control α C) (y : ℝ) :
    |shearField α f y| ≤ C*A*|y| := by
  have hh := (convex_univ (𝕜 := ℝ) (E := Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (h.smooth ha).differentiable (by simp) z) (fun z _ => hc.gradient h.toUniform z)
    (mem_univ 0) (mem_univ ((0,y) : Point))
  rw [(h.odd ha h.even).zero_at_origin,sub_zero,sub_zero,
    show ‖((0,y) : Point)‖ = |y| by simp [Prod.norm_def]] at hh
  exact (norm_fst_le _).trans hh

end Shear

structure Harmonic (A κ : ℝ) (f : Field) : Prop extends Uniform A f where
  even : ∀ z, f (-z) = f z
  symmetric_shift : ∀ z X, f (z+(X,0)) + f (z+(-X,0)) = (2*Real.cos (κ*X))*f z

def mode (κ : ℝ) (a b : ℝ → ℝ) (z : Point) :=
  a z.2 * Real.cos (κ*z.1) + b z.2 * Real.sin (κ*z.1)

theorem harmonic_mode {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha' : ∀ y, a (-y) = a y) (hb' : ∀ y, b (-y) = -b y)
    (h : ∀ y, |a y| + |b y| ≤ A) (κ : ℝ) : Harmonic A κ (mode κ a b) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · unfold mode
    fun_prop
  · intro z
    have hi := mul_le_of_le_one_right (abs_nonneg (a z.2)) (Real.abs_cos_le_one (κ*z.1))
    have hj := mul_le_of_le_one_right (abs_nonneg (b z.2)) (Real.abs_sin_le_one (κ*z.1))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add hi hj).trans (h z.2)
  · intro z
    simp [mode,ha',hb']
  · intro z X
    simp only [mode,Prod.fst_add,Prod.snd_add,add_zero,mul_add,mul_neg,Real.cos_add,
      Real.sin_add,Real.cos_neg,Real.sin_neg]
    ring

theorem Harmonic.center (h : Harmonic A κ f) (ha : 1 < α) (X : ℝ) :
    fderiv ℝ (safe α f) (X,0) = Real.cos (κ*X) • fderiv ℝ (safe α f) 0 := by
  let v : Point := (X,0)
  let s := Real.cos (κ*X)
  have ht : (fun z => f (z+v)) + (fun z => f (z+ -v)) = (2*s) • f := by
    funext z
    rw [Pi.add_apply,Pi.smul_apply,show -v = ((-X,0) : Point) by ext <;> simp [v]]
    exact h.symmetric_shift z X
  have hh := congrArg (safe α) ht
  rw [safe_add ha (h.shift v) (h.shift (-v)),safe_shift,safe_shift,safe_smul] at hh
  have hg := congrArg (fun U : Point → Point => fderiv ℝ U 0) hh
  have hd (a : Point) : DifferentiableAt ℝ (fun z => safe α f (z+a)) 0 :=
    ((h.smooth ha).differentiable (by simp) _).comp 0 (differentiableAt_id.add_const a)
  change fderiv ℝ ((fun z => safe α f (z+v)) + (fun z => safe α f (z+ -v))) 0 =
    fderiv ℝ ((2*s) • safe α f) 0 at hg
  rw [fderiv_add (hd v) (hd (-v)),fderiv_translate (h.smooth ha),
    fderiv_translate (h.smooth ha),zero_add,zero_add,(h.odd ha h.even).deriv_even,
    fderiv_const_smul_field,Pi.smul_apply,← two_smul ℝ, mul_smul] at hg
  exact (smul_right_injective _ (two_ne_zero : (2:ℝ) ≠ 0)) hg

theorem Harmonic.channel (h : Harmonic A κ f) (ha : 1 < α) (hc : Control α C) (x : Point) :
    |(entries (fderiv ℝ (safe α f) x)).c - β₁ α f * Real.cos (κ*x.1)| ≤ C*A*|x.2| := by
  have hh := hc.change h.toUniform (x.1,0) x
  rw [h.center ha,norm_y] at hh
  have hk := (EarlyStretch.box_of_norm hh).c
  simpa only [β₁,entries,mat_sub_apply,mat_smul_apply,Prod.snd_sub,
    Prod.smul_snd,smul_eq_mul,mul_comm (Real.cos _)] using hk

end GsqgSingular.OldField
end
