/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialInitialReady
public import GsqgSingular.TrialInitialRows
public import GsqgSingular.CausalObservedClose
public import GsqgSingular.RecoveryEnergyScores
public import GsqgSingular.TrialClosure

@[expose] public section

/-!
# Moving strips in the compact trial map

A raw moving profile determines both the trial scalar and the matrix.
Only the additional matrix correction is supplied by causal projection.
The predicate R allows one to keep any further pointwise conclusions of
the particular strip construction, including an equation on a prefix.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.TrialChoice
open Scales FrameChain SmoothStability StripMollify TrialInitial Causal.Observed
open TrialUpdate (Domain stepRule box)

variable {α b first c C τ c₀ m A B : ℝ} {n i : ℕ} {d : WaveBounds}
  {K H J : ℕ → ℝ} {V : Path}

def central (α b : ℝ) (i : ℕ) (V : Path) (t : ℝ) : MovingFrame.Mat :=
  fderiv ℝ (PV.Convolution.squareVelocity α (cutoff α b i)
    (ContinuousLinearMap.id ℝ Point) (V t)) 0

/-- All tests here concern a single model strip in its own coordinates. -/
structure Unscaled (b A : ℝ) (J : ℕ → ℝ) (V : Path) : Prop where
  start : Slice (V 0)
  nine : Bounded 9 (V 0) J
  continuous : ContinuousOn V.uncurry (Icc 0 (T b) ×ˢ univ)
  smooth : ∀ t ∈ Icc 0 (T b), ContDiff ℝ (4 : ℕ) (V t)
  unit : ∀ t ∈ Icc 0 (T b), ∀ z, V t z ∈ Icc 0 1
  core : ∀ t ∈ Icc 0 (T b), ∀ z : Point, |z.2| ≤ 3/4 → V t z = 1
  outside : ∀ t ∈ Icc 0 (T b), ∀ z : Point, 5/4 ≤ |z.2| → V t z = 0
  gradient : ∀ t ∈ Icc 0 (T b), ∀ z, ‖fderiv ℝ (V t) z‖ ≤ A

theorem Unscaled.observed (h : Unscaled b A J V) (α : ℝ) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 (T b)) :
    LaterProfile α b A i (central α b i V t) (V t) := by
  refine ⟨(h.smooth t ht).of_le (by norm_num),h.unit t ht,?_,h.gradient t ht,rfl⟩
  intro z hz
  have hn := (PV.norm_le_radius z).trans hz
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hn
  exact h.core t ht z (by linarith [hn.2])

theorem Unscaled.test (h : Unscaled b A J V) {t : ℝ} (ht : t ∈ Icc 0 (T b))
    (z : Point) (hz : z ∈ TrialGap.test) : V t z = 0 :=
  h.outside t ht z ((show (5:ℝ)/4 ≤ 3/2 by norm_num).trans (hz.2.1.trans (le_abs_self _)))

variable (R : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop)

def moving (A m : ℝ) (J : ℕ → ℝ)
    (i : ℕ) (x : Domain α b first c C K) (y : Stage b) (v : Wave) (p : Smooth) : Prop :=
  ∃ (V : Path) (h : Unscaled b A J V)
    (a : Fit (extent α b i) (blur b m i) (w b i)),
    v.A = central α b i V ∧ p.val = (pack a h.start).val ∧ R i x y v.f V

/-- The projection does not change the initial data, frequency or central matrix. -/
theorem next (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (hb : 40 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hf : 0 < first) (hf' : first ≤ 1)
    (hK : ∀ k, 1 ≤ K k) (hcap : OutputBound b m H J K)
    (a : Fit (extent α b i) (blur b m i) (w b i))
    (s : ∀ y : Domain α b first c C K → Stage b, Family y →
      (∀ x, (y x).admissible c C τ i) →
      ∃ (f : Domain α b first c C K → ℝ) (V : Domain α b first c C K → Path),
        (∀ x, Unscaled b A J (V x)) ∧
        (∀ x, High (L b i) H J (V x 0)) ∧
        Continuous (fun z : Domain α b first c C K × Point => V z.1 0 z.2) ∧
        Continuous (fun z : Domain α b first c C K × Icc 0 (T b) =>
          central α b i (V z.1) z.2) ∧
        (∀ x, (⟨f x,central α b i (V x),0⟩ : Wave).next d α τ c₀ i (y x)) ∧
        ∀ x, R i x (y x) (f x) (V x)) :
    nextChoice (stepRule (box b first K)
      (projectedStep ha hu.le B n τ (moving R A m J))) d α c C τ c₀ i := by
  apply next_choice ha hu.le B n hb ht ht' i
  intro y hy had
  obtain ⟨f,V,hv,hh,hc,hc',hw,hr⟩ := s y hy had
  refine ⟨f,fun x => central α b i (V x),fun x => pack a (hv x).start,⟨?_,?_⟩,hc',hw⟩
  · exact TrialInitial.ready (V := fun x => V x 0) hf hf' hK hcap a
      (fun x => (hv x).start) hc hh
  · exact fun x => ⟨V x,hv x,a,rfl,rfl,hr x⟩

end GsqgSingular.TrialChoice
