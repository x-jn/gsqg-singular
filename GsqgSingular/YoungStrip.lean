/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripPhysical
public import GsqgSingular.YoungStripTransfer

@[expose] public section

/-!
# The full unprojected analytic trace of the first exterior potential

For every finite trial this gives the input field of the first graph
fixed point, with a uniform analytic, Lipschitz and parameter estimate.
Both sign symmetries are asserted at the actual Fourier coefficients.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open Horizontal.KernelData (Strip)
open GraphLevel.ErrorMode.Time (J column OddAt Trace)
open PeriodicYoung (Controlled modes Small)
open scoped Topology ComplexConjugate

variable {X : Type*} [TopologicalSpace X]
    {S R l b α δ ε B : ℝ} {m : ℕ} {G : Grid}
    {W : Weights (J S)} {f : X → Path}

namespace Plan

variable (P : Plan α δ ε l b G W) (H : Controlled α δ S l R m G.N f)
    {u v : Strip W G.measure ε m}

/-- Pull back along the exact isometry of spaces on the first lattice. -/
def apply (z : X) (u : Strip W G.measure ε m) : Strip W G.measure ε m :=
  iso G W ε m (P.compose H z ((iso G W ε m).symm u))

theorem apply_iso (z : X) (w : Lattice G W ε m) :
    P.apply H z (iso G W ε m w) = iso G W ε m (P.compose H z w) := by
  rw [apply,LinearIsometryEquiv.symm_apply_apply]

theorem apply_bound (z : X) (hu : ‖u‖ ≤ 1/32) :
    ‖P.apply H z u‖ ≤ constant b m * Real.exp (-R/2) := by
  rw [apply,LinearIsometryEquiv.norm_map]
  exact P.compose_le H z (by simpa using hu)

theorem apply_lipschitz (z : X) (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32) :
    ‖P.apply H z u - P.apply H z v‖ ≤
      constant b m * Real.exp (-R/2) * ‖u-v‖ := by
  rw [apply,apply,← map_sub,LinearIsometryEquiv.norm_map]
  refine (P.compose_lipschitz H z (u := (iso G W ε m).symm u)
    (v := (iso G W ε m).symm v) (by simpa using hu) (by simpa using hv)).trans_eq ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]

theorem apply_param (z z' : X) (hu : ‖u‖ ≤ 1/32)
    (h : Bounded S l m G.N (modes α δ (f z) - modes α δ (f z')) B) :
    ‖P.apply H z u - P.apply H z' u‖ ≤ constant b m * B := by
  rw [apply,apply,← map_sub,LinearIsometryEquiv.norm_map]
  exact P.compose_param H z z' (by simpa using hu) h

theorem apply_joint (z z' : X) (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32)
    (h : Small m G.N l S B (modes α δ (f z) - modes α δ (f z'))) :
    ‖P.apply H z u - P.apply H z' v‖ ≤
      constant b m * Real.exp (-R/2) * ‖u-v‖ + constant b m * B :=
  (norm_sub_le_norm_sub_add_norm_sub _ (P.apply H z v) _).trans
    (add_le_add (P.apply_lipschitz H z hu hv)
      (P.apply_param H z z' hv ⟨h.1,h.2.1,h.2.2.le⟩))

/-- Uniform dependence on the parameter over the entire closed ball. -/
theorem apply_param_uniform (z : X) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ z' in 𝓝 z, ∀ u : Strip W G.measure ε m, ‖u‖ ≤ 1/32 →
      ‖P.apply H z' u - P.apply H z u‖ < d := by
  have hc := constant_pos b m
  let a := d / 2 / constant b m
  filter_upwards [H.2.1.2 z a (by unfold a; positivity)] with z' hz'
  intro u hu
  refine (P.apply_param H z' z hu ⟨hz'.1,hz'.2.1,hz'.2.2.le⟩).trans_lt ?_
  unfold a
  rw [mul_div_cancel₀ _ hc.ne']
  exact half_lt_self hd

theorem apply_analytic (z : X) (hu : ‖u‖ ≤ 1/32) :
    AnalyticAt ℂ (P.apply H z) u := by
  let e := iso G W ε m
  exact (e.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
    ((P.analytic H z (u := e.symm u) (by simpa [e] using hu)).comp
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _))

/-- The full complex identity. In particular the arbitrary horizontal
constant in the definition of a trace may be taken to be zero. -/
theorem apply_identity (z : X) (hu : ‖u‖ ≤ 1/32) (hr : KernelData.Hermitian u)
    (t : J S) (x : ℝ) (y : domain ε) :
    coordCLM (domain ε) m 0 y
        (StarProduct.synth G.measure (Weights.coeff (P.apply H z u)) x t) =
      (PeriodicYoung.potential α δ (f z t)
        (x/W.ω t,y + column P.time u 0 ((t,x),y)):ℂ) := by
  obtain ⟨w,rfl⟩ := (iso G W ε m).surjective u
  rw [P.apply_iso,synth_iso]
  exact P.eval_real H z (u := w) (by simpa using hu) t x y (eval_iso w P.time hr x t y)

theorem apply_trace (z : X) (hu : ‖u‖ ≤ 1/32) (hr : KernelData.Hermitian u) :
    Trace P.time u (P.apply H z u) (fun t => PeriodicYoung.potential α δ (f z t)) := by
  intro t y
  refine ⟨0,fun x => ?_⟩
  rw [add_zero,GraphLevel.ErrorMode.Time.column_eq P.time (P.apply H z u),← coordCLM_apply,
    P.apply_identity H z hu hr,Complex.ofReal_re]

theorem apply_hermitian (z : X) (hu : ‖u‖ ≤ 1/32) (hr : KernelData.Hermitian u) :
    KernelData.Hermitian (P.apply H z u) := by
  obtain ⟨w,rfl⟩ := (iso G W ε m).surjective u
  rw [P.apply_iso]
  apply hermitian_iso
  intro t y x
  rw [P.eval_real H z (u := w) (by simpa using hu) t x y (eval_iso w P.time hr x t y),
    Complex.conj_ofReal]

theorem apply_even (z : X) (hu : ‖u‖ ≤ 1/32) {t : J S} (ho : OddAt u t) :
    EvenAt (G := G) (P.apply H z u) t := by
  obtain ⟨w,rfl⟩ := (iso G W ε m).surjective u
  rw [P.apply_iso]
  exact even_iso _ _ (fun y => P.eval_even H z (by simpa using hu) t y (odd_iso w t ho y))

/-- Continuity along an arbitrary continuous family in the closed ball. -/
theorem apply_continuous {v : X → Strip W G.measure ε m}
    (hv : Continuous v) (h : ∀ z, ‖v z‖ ≤ 1/32) :
    Continuous (fun z => P.apply H z (v z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h₁ := (P.apply_analytic H z (h z)).continuousAt.comp (hv.continuousAt (x := z))
  rw [Metric.continuousAt_iff'] at h₁ ⊢
  intro d hd
  filter_upwards [P.apply_param_uniform H z (half_pos hd), h₁ _ (half_pos hd)] with w hw he
  rw [dist_eq_norm] at he ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.apply H z (v w)) _).trans_lt
    ((add_lt_add (hw (v w) (h w)) he).trans_eq (add_halves d))

end Plan
end GsqgSingular.YoungStrip
