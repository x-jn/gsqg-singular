/- Jianuo Xu, 2026. CC BY 4.0.
   Finite-order adaptation of this project's FlowJets.lean. -/
module

public import GsqgSingular.EarlyProfileDefs
public import GsqgSingular.FlowImplicit
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-!
# Finite spatial regularity with continuous parameters

At each scale the background is only supplied through a finite order.
The lemmas keep this order through composition and reduce it by exactly
one when the differential is taken.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.EarlyProfile

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {f : P → E → F}

/-- Spatially differentiable slices with joint continuity through order n. -/
structure CJets (n : ℕ) (f : P → E → F) : Prop where
  slice : ∀ p, ContDiff ℝ n (f p)
  jet : ∀ m ≤ n, Continuous (fun z : P × E => iteratedFDeriv ℝ m (f z.1) z.2)

namespace CJets

theorem continuous (h : CJets n f) : Continuous f.uncurry := by
  have hc := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp (h.jet 0 (Nat.zero_le n))
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply]
    using! hc

theorem zero (hs : ∀ p, ContDiff ℝ 0 (f p)) (hc : Continuous f.uncurry) : CJets 0 f := by
  refine ⟨by simpa using hs, fun m hm => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hm
  exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp hc

theorem lower (h : CJets (n+1) f) : CJets n f :=
  ⟨fun p => (h.slice p).of_le (by exact_mod_cast Nat.le_succ n), fun _ hm => h.jet _ (Nat.le_succ_of_le hm)⟩

theorem deriv (h : CJets (n+1) f) : CJets n (fun p => fderiv ℝ (f p)) := by
  refine ⟨fun p => (h.slice p).fderiv_right (by simp), fun m hm => ?_⟩
  have hc := (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp
    (h.jet (m+1) (Nat.succ_le_succ hm))
  simpa only [Function.comp_def, iteratedFDeriv_succ_eq_comp_right,
    LinearIsometryEquiv.apply_symm_apply] using hc

theorem succ (hs : ∀ p, ContDiff ℝ (n+1 : ℕ) (f p)) (hc : Continuous f.uncurry)
    (hd : CJets n (fun p => fderiv ℝ (f p))) : CJets (n+1) f := by
  refine ⟨hs, fun m hm => ?_⟩
  cases m with
  | zero => exact (zero (fun p => contDiff_zero.mpr (hs p).continuous) hc).jet 0 le_rfl
  | succ m =>
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.continuous.comp
      (hd.jet m (Nat.le_of_succ_le_succ hm))

theorem reindex (h : CJets n f) {a : Q → P} (ha : Continuous a) :
    CJets n (fun q => f (a q)) :=
  ⟨fun q => h.slice (a q), fun m hm =>
    (h.jet m hm).comp ((ha.comp continuous_fst).prodMk continuous_snd)⟩

theorem constant {g : E → F} (hg : ContDiff ℝ n g) : CJets n (fun _ : P => g) :=
  ⟨fun _ => hg, fun m hm => (hg.continuous_iteratedFDeriv (m := m) (by exact_mod_cast hm)).comp continuous_snd⟩

theorem clm (h : CJets n f) (A : F →L[ℝ] G) :
    CJets n (fun p => A ∘ f p) := by
  induction n generalizing F G with
  | zero => exact zero (fun p => contDiff_zero.mpr (A.continuous.comp (h.slice p).continuous)) (A.continuous.comp h.continuous)
  | succ n ih =>
    refine succ (fun p => A.contDiff.comp (h.slice p)) (A.continuous.comp h.continuous) ?_
    have he : (fun p => fderiv ℝ (A ∘ f p)) =
        fun p => (ContinuousLinearMap.compL ℝ E F G A) ∘ fderiv ℝ (f p) := by
      funext p x
      exact (A.hasFDerivAt.comp x ((h.slice p).differentiable (by simp) x).hasFDerivAt).fderiv
    rw [he]
    exact ih h.deriv _

theorem prod {g : P → E → G} (h : CJets n f) (k : CJets n g) :
    CJets n (fun p x => (f p x, g p x)) := by
  induction n generalizing F G with
  | zero =>
    exact zero (fun p => contDiff_zero.mpr ((h.slice p).continuous.prodMk (k.slice p).continuous))
      (h.continuous.prodMk k.continuous)
  | succ n ih =>
    refine succ (fun p => (h.slice p).prodMk (k.slice p))
      (h.continuous.prodMk k.continuous) ?_
    let A : (E →L[ℝ] F) × (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] F × G) :=
      (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    have he : (fun p => fderiv ℝ (fun x => (f p x, g p x))) =
        fun p => A ∘ (fun x => (fderiv ℝ (f p) x, fderiv ℝ (g p) x)) := by
      funext p x
      exact ((h.slice p).differentiable (by simp) x).fderiv_prodMk
        ((k.slice p).differentiable (by simp) x)
    rw [he]
    exact (ih h.deriv k.deriv).clm A

theorem post {g : F → G} (h : CJets n f) (hg : ∀ p x, ContDiffAt ℝ ∞ g (f p x)) :
    CJets n (fun p => g ∘ f p) := by
  induction n generalizing E F G with
  | zero =>
    exact zero (fun p => contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (hg p x).continuousAt.comp (h.slice p).continuous.continuousAt))
      (continuous_iff_continuousAt.mpr fun z =>
        ContinuousAt.comp (x := z) (f := f.uncurry) (hg z.1 z.2).continuousAt h.continuous.continuousAt)
  | succ n ih =>
    refine succ (fun p => contDiff_iff_contDiffAt.mpr fun x =>
      ((hg p x).of_le (by simp)).comp x (h.slice p).contDiffAt)
      (continuous_iff_continuousAt.mpr fun z =>
        ContinuousAt.comp (x := z) (f := f.uncurry) (hg z.1 z.2).continuousAt h.continuous.continuousAt) ?_
    have hd := ih (g := fderiv ℝ g) h.lower fun p x =>
      (hg p x).fderiv_right (m := ∞) (by simp)
    let A (z : (F →L[ℝ] G) × (E →L[ℝ] F)) := z.1.comp z.2
    have ha : ContDiff ℝ ∞ A := contDiff_fst.clm_comp contDiff_snd
    have he : (fun p => fderiv ℝ (g ∘ f p)) = fun p =>
        A ∘ (fun x => (fderiv ℝ g (f p x), fderiv ℝ (f p) x)) := by
      funext p x
      exact fderiv_comp x ((hg p x).differentiableAt (by simp))
        ((h.slice p).differentiable (by simp) x)
    rw [he]
    exact ih (hd.prod h.deriv) (fun _ _ => ha.contDiffAt)

theorem comp {g : P → F → G} (hg : CJets n g) (h : CJets n f) :
    CJets n (fun p => g p ∘ f p) := by
  induction n generalizing E F G with
  | zero =>
    exact zero (fun p => contDiff_zero.mpr ((hg.slice p).continuous.comp (h.slice p).continuous))
      (hg.continuous.comp (continuous_fst.prodMk h.continuous))
  | succ n ih =>
    refine succ (fun p => (hg.slice p).comp (h.slice p))
      (hg.continuous.comp (continuous_fst.prodMk h.continuous)) ?_
    have hd := ih hg.deriv h.lower
    let A (z : (F →L[ℝ] G) × (E →L[ℝ] F)) := z.1.comp z.2
    have ha : ContDiff ℝ ∞ A := contDiff_fst.clm_comp contDiff_snd
    have he : (fun p => fderiv ℝ (g p ∘ f p)) = fun p =>
        A ∘ (fun x => (fderiv ℝ (g p) (f p x), fderiv ℝ (f p) x)) := by
      funext p x
      exact fderiv_comp x ((hg.slice p).differentiable (by simp) (f p x))
        ((h.slice p).differentiable (by simp) x)
    rw [he]
    exact (hd.prod h.deriv).post (fun _ _ => ha.contDiffAt)

theorem param {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : P → F} (hc : Continuous c) :
    CJets n (fun p => fun _ : E => c p) := by
  cases n with
  | zero => exact zero (fun _ => contDiff_const) (hc.comp continuous_fst)
  | succ n =>
    refine succ (fun _ => contDiff_const) (hc.comp continuous_fst) ?_
    have he : (fun p => fderiv ℝ (fun _ : E => c p)) =
        fun _ : P => fun _ : E => (0 : E →L[ℝ] F) := by
      funext p x
      exact (hasFDerivAt_const (𝕜 := ℝ) (c p) x).fderiv
    rw [he]
    exact constant contDiff_const


theorem of_continuous (hc : Continuous f.uncurry) : CJets 0 f :=
  zero (fun _ => contDiff_zero.mpr (hc.comp (continuous_const.prodMk continuous_id))) hc

theorem post_smooth {g : F → G} (h : CJets n f) (hg : ContDiff ℝ ∞ g) :
    CJets n (fun p => g ∘ f p) :=
  h.post fun _ _ => hg.contDiffAt

end CJets

variable {T : ℝ} {u : ℝ → Point → E}

theorem spatial_iff :
    Spatial T n u ↔ CJets n (fun t : Icc 0 T => u t) := by
  constructor
  · intro h
    refine ⟨fun t => h.1 t t.property, fun m hm => ?_⟩
    exact (h.2 m hm).comp_continuous
      (continuous_fst.subtypeVal.prodMk continuous_snd) (fun z => ⟨z.1.property,trivial⟩)
  · intro h
    refine ⟨fun t ht => h.slice ⟨t,ht⟩, fun m hm => ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact (h.jet m hm).comp
      ((continuous_subtypeVal.fst.subtype_mk (fun z => z.property.1)).prodMk
        continuous_subtypeVal.snd)

theorem Spatial.continuousOn (h : Spatial T n u) :
    ContinuousOn u.uncurry (Icc 0 T ×ˢ (univ : Set Point)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (spatial_iff.mp h).continuous.comp
    ((continuous_subtypeVal.fst.subtype_mk (fun z => z.property.1)).prodMk
      continuous_subtypeVal.snd)

theorem Spatial.deriv (h : Spatial T (n+1) u) :
    Spatial T n (fun t => fderiv ℝ (u t)) :=
  spatial_iff.mpr (spatial_iff.mp h).deriv

theorem Spatial.lower (h : Spatial T (n+1) u) : Spatial T n u :=
  spatial_iff.mpr (spatial_iff.mp h).lower

end GsqgSingular.EarlyProfile
