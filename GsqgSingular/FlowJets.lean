/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FlowImplicit
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-!
# Spatial derivatives with continuous external parameters

A family can be smooth in space and only continuous in the parameter.
Joint continuity of its spatial derivatives is stable under composition,
including when the inner and outer maps depend on the same parameter.
No differentiable structure on the parameter space is required.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.TorusFlow

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {f : P → E → F}

/-- Spatially smooth slices with joint continuity through order n. -/
structure Jets (n : ℕ) (f : P → E → F) : Prop where
  slice : ∀ p, ContDiff ℝ ∞ (f p)
  jet : ∀ m ≤ n, Continuous (fun z : P × E => iteratedFDeriv ℝ m (f z.1) z.2)

/-- Joint continuity of all orders of spatial derivatives. -/
def Family (f : P → E → F) : Prop := ∀ n : ℕ, Jets n f

namespace Jets

theorem continuous (h : Jets n f) : Continuous f.uncurry := by
  have hc := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp (h.jet 0 (Nat.zero_le n))
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply]
    using! hc

theorem zero (hs : ∀ p, ContDiff ℝ ∞ (f p)) (hc : Continuous f.uncurry) : Jets 0 f := by
  refine ⟨hs, fun m hm => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hm
  exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp hc

theorem lower (h : Jets (n+1) f) : Jets n f :=
  ⟨h.slice, fun _ hm => h.jet _ (Nat.le_succ_of_le hm)⟩

theorem deriv (h : Jets (n+1) f) : Jets n (fun p => fderiv ℝ (f p)) := by
  refine ⟨fun p => (contDiff_infty_iff_fderiv.mp (h.slice p)).2, fun m hm => ?_⟩
  have hc := (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp
    (h.jet (m+1) (Nat.succ_le_succ hm))
  simpa only [Function.comp_def, iteratedFDeriv_succ_eq_comp_right,
    LinearIsometryEquiv.apply_symm_apply] using hc

theorem succ (hs : ∀ p, ContDiff ℝ ∞ (f p)) (hc : Continuous f.uncurry)
    (hd : Jets n (fun p => fderiv ℝ (f p))) : Jets (n+1) f := by
  refine ⟨hs, fun m hm => ?_⟩
  cases m with
  | zero => exact (zero hs hc).jet 0 le_rfl
  | succ m =>
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.continuous.comp
      (hd.jet m (Nat.le_of_succ_le_succ hm))

theorem reindex (h : Jets n f) {a : Q → P} (ha : Continuous a) :
    Jets n (fun q => f (a q)) :=
  ⟨fun q => h.slice (a q), fun m hm =>
    (h.jet m hm).comp ((ha.comp continuous_fst).prodMk continuous_snd)⟩

theorem constant {g : E → F} (hg : ContDiff ℝ ∞ g) : Jets n (fun _ : P => g) :=
  ⟨fun _ => hg, fun m _ => (hg.continuous_iteratedFDeriv (m := m) (by simp)).comp continuous_snd⟩

theorem clm (h : Jets n f) (A : F →L[ℝ] G) :
    Jets n (fun p => A ∘ f p) := by
  induction n generalizing F G with
  | zero => exact zero (fun p => A.contDiff.comp (h.slice p)) (A.continuous.comp h.continuous)
  | succ n ih =>
    refine succ (fun p => A.contDiff.comp (h.slice p)) (A.continuous.comp h.continuous) ?_
    have he : (fun p => fderiv ℝ (A ∘ f p)) =
        fun p => (ContinuousLinearMap.compL ℝ E F G A) ∘ fderiv ℝ (f p) := by
      funext p x
      exact (A.hasFDerivAt.comp x ((h.slice p).differentiable (by simp) x).hasFDerivAt).fderiv
    rw [he]
    exact ih h.deriv _

theorem prod {g : P → E → G} (h : Jets n f) (k : Jets n g) :
    Jets n (fun p x => (f p x, g p x)) := by
  induction n generalizing F G with
  | zero =>
    exact zero (fun p => (h.slice p).prodMk (k.slice p))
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

theorem post {g : F → G} (h : Jets n f) (hg : ∀ p x, ContDiffAt ℝ ∞ g (f p x)) :
    Jets n (fun p => g ∘ f p) := by
  induction n generalizing E F G with
  | zero =>
    exact zero (fun p => contDiff_iff_contDiffAt.mpr fun x =>
      (hg p x).comp x (h.slice p).contDiffAt)
      (continuous_iff_continuousAt.mpr fun z =>
        ContinuousAt.comp (x := z) (f := f.uncurry) (hg z.1 z.2).continuousAt h.continuous.continuousAt)
  | succ n ih =>
    refine succ (fun p => contDiff_iff_contDiffAt.mpr fun x =>
      (hg p x).comp x (h.slice p).contDiffAt)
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

theorem comp {g : P → F → G} (hg : Jets n g) (h : Jets n f) :
    Jets n (fun p => g p ∘ f p) := by
  induction n generalizing E F G with
  | zero =>
    exact zero (fun p => (hg.slice p).comp (h.slice p))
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

end Jets

namespace Family

theorem continuous (h : Family f) : Continuous f.uncurry := (h 0).continuous

theorem slice (h : Family f) (p : P) : ContDiff ℝ ∞ (f p) := (h 0).slice p

theorem deriv (h : Family f) : Family (fun p => fderiv ℝ (f p)) :=
  fun n => (h (n+1)).deriv

theorem reindex (h : Family f) {a : Q → P} (ha : Continuous a) :
    Family (fun q => f (a q)) := fun n => (h n).reindex ha

theorem constant {g : E → F} (hg : ContDiff ℝ ∞ g) : Family (fun _ : P => g) :=
  fun _ => Jets.constant hg

theorem prod {g : P → E → G} (h : Family f) (k : Family g) :
    Family (fun p x => (f p x, g p x)) := fun n => (h n).prod (k n)

theorem comp {g : P → F → G} (hg : Family g) (h : Family f) :
    Family (fun p => g p ∘ f p) := fun n => (hg n).comp (h n)

theorem post {g : F → G} (h : Family f) (hg : ContDiff ℝ ∞ g) :
    Family (fun p => g ∘ f p) := fun n => (h n).post fun _ _ => hg.contDiffAt

end Family
end GsqgSingular.TorusFlow
