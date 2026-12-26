/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Partials.lean and
   Gsqg/ExteriorSmooth.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyDefs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Mixed derivatives on the plane before periodization

The partials use the same coordinate words as the energy estimates.
No periodicity is needed to commute them on the physical square.
-/

noncomputable section
open scoped ContDiff
namespace GsqgSingular.PreparedOld
open GlobalEnergy

variable {f : Field}

def pD (i : Bool) (f : Field) : Field := fun x => fderiv ℝ f x (axis i)

theorem pD_step (i : Bool) (f : Field) : pD i f = step 1 i f := by
  funext x
  rw [step_apply, one_mul]
  rfl

def mixed (a b : ℕ) (f : Field) : Field := (pD false)^[a] ((pD true)^[b] f)

theorem hasDerivAt_pD_zero (hf : ContDiff ℝ ∞ f) (x : Point) :
    HasDerivAt (fun t => f (t, x.2)) (pD false f x) x.1 := by
  have h := (hf.differentiable (by simp) x).hasFDerivAt
  have s := (hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)
  simpa [pD, axis, Function.comp_def] using h.comp_hasDerivAt_of_eq x.1 s rfl

theorem hasDerivAt_pD_one (hf : ContDiff ℝ ∞ f) (x : Point) :
    HasDerivAt (fun t => f (x.1, t)) (pD true f x) x.2 := by
  have h := (hf.differentiable (by simp) x).hasFDerivAt
  have s := (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
  simpa [pD, axis, Function.comp_def] using h.comp_hasDerivAt_of_eq x.2 s rfl

theorem smooth_pD (hf : ContDiff ℝ ∞ f) (i : Bool) : ContDiff ℝ ∞ (pD i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_iterate (hf : ContDiff ℝ ∞ f) (i : Bool) (a : ℕ) :
    ContDiff ℝ ∞ ((pD i)^[a] f) := by
  induction a with
  | zero => exact hf
  | succ a ih => rw [Function.iterate_succ_apply']; exact smooth_pD ih i

theorem smooth_mixed (hf : ContDiff ℝ ∞ f) (a b : ℕ) : ContDiff ℝ ∞ (mixed a b f) :=
  smooth_iterate (smooth_iterate hf true b) false a

/-- Schwarz's theorem for two successive coordinate derivatives. -/
theorem commute (hf : ContDiff ℝ ∞ f) (i j : Bool) :
    pD i (pD j f) = pD j (pD i f) := by
  funext x
  have d := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold pD
  rw [fderiv_clm_apply d (differentiableAt_const _),
      fderiv_clm_apply d (differentiableAt_const _)]
  simpa using (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    (axis i) (axis j)

theorem pD_first_mixed (a b : ℕ) (f : Field) :
    pD false (mixed a b f) = mixed (a+1) b f := by
  rw [mixed, mixed, Function.iterate_succ_apply']

theorem pD_second_mixed (hf : ContDiff ℝ ∞ f) (a b : ℕ) :
    pD true (mixed a b f) = mixed a (b+1) f := by
  induction a with
  | zero => simp only [mixed, Function.iterate_zero_apply, Function.iterate_succ_apply']
  | succ a ih =>
    rw [← pD_first_mixed, commute (smooth_mixed hf a b), ih, pD_first_mixed]

theorem jet_mixed_word (hf : ContDiff ℝ ∞ f) (w : Word) :
    ∃ i j : ℕ, w.length = i+j ∧ jet 1 w f = mixed i j f := by
  induction w with
  | nil => exact ⟨0,0,rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨i,j,hl,he⟩ := ih
    cases b
    · exact ⟨i+1,j, by rw [List.length_cons,hl]; omega,
        by rw [jet, he, ← pD_step, pD_first_mixed]⟩
    · exact ⟨i,j+1, by rw [List.length_cons,hl]; omega,
        by rw [jet, he, ← pD_step, pD_second_mixed hf]⟩

section Potential
variable {φ : Field}

/-- A smooth extension of the real compactly cut-off potential in `ep:field`.
Only the strip |Y| ≤ 2 is tested for support, parity and numerical estimates.
A further cutoff outside this strip has no effect on the construction. -/
structure Potential (C B d R : ℝ) (φ : Field) : Prop where
  smooth : ContDiff ℝ ∞ φ
  support : ∀ x y : ℝ, 2*R ≤ |x| → |y| ≤ 2 → φ (x,y) = 0
  bound : ∀ i j : ℕ, ∀ x y : ℝ, |y| ≤ 2 →
    |mixed i j φ (x,y)| ≤ C*B*(C/d)^(i+j) * (Nat.factorial (i+j) : ℝ)^2

theorem vertical_mixed (h : ContDiff ℝ ∞ φ) (i j n : ℕ) (x y : ℝ) :
    iteratedDeriv n (fun t => mixed i j φ (x,t)) y = mixed i (j+n) φ (x,y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have he := (hasDerivAt_pD_one (smooth_mixed h i (j+n)) (x,y)).deriv
    rw [pD_second_mixed h] at he
    exact he

def evalJets (φ : Field) (j : ℕ) (x : ℝ) : ℂ :=
  Complex.ofReal (iteratedDeriv j (fun y => φ (x,y)) (0:ℝ))

theorem jet_mixed (h : ContDiff ℝ ∞ φ) (n q : ℕ) (x : ℝ) :
    iteratedDeriv n (evalJets φ q) x = Complex.ofReal (mixed n q φ (x,0)) := by
  induction n generalizing x with
  | zero =>
    rw [iteratedDeriv_zero]
    have hv := vertical_mixed h 0 0 q x 0
    rw [Nat.zero_add] at hv
    simpa [evalJets,mixed] using congrArg Complex.ofReal hv
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have he := (hasDerivAt_pD_zero (smooth_mixed h n q) (x,0)).ofReal_comp.deriv
    rw [pD_first_mixed] at he
    exact he

theorem mixed_slice {φ : Field} (h : ContDiff ℝ ∞ φ) (i j : ℕ) (x y : ℝ) :
    mixed i j φ (x,y) =
      iteratedDeriv i (fun t => iteratedDeriv j (fun v => φ (t,v)) y) x := by
  induction i generalizing x with
  | zero =>
    simpa [mixed] using (vertical_mixed h 0 0 j x y).symm
  | succ i ih =>
    rw [iteratedDeriv_succ,← funext ih]
    rw [(hasDerivAt_pD_zero (smooth_mixed h i j) (x,y)).deriv,
      pD_first_mixed]

end Potential

end GsqgSingular.PreparedOld
