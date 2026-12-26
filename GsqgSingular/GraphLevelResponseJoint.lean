/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelSpatialContinuous
public import GsqgSingular.GraphLevelResponseContinuous
public import GsqgSingular.GraphLevelResponseNorm

@[expose] public section

/-!
# Continuous spatial derivatives of the graph and its time derivative

Parameter, time, horizontal coordinate and vertical label may vary
simultaneously. There is no time differentiability requirement for the
highest spatial derivatives.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)

variable {S ε l : ℝ} {m n j : ℕ} {μ : Measure ℝ} {W : Weights (J S)}
    {X : Type*} [TopologicalSpace X]

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

theorem joint_rescaled (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hj : j ≤ m) {u : X → Strip W μ ε m} (hu : Continuous u)
    {t : X → J S} (ht : Continuous t) {p : X → Point} (hp : Continuous p)
    (hy : ∀ i, (p i).2 ∈ bands ε) :
    Continuous fun i => iteratedFDerivWithin ℝ j
      (Estimates.rescale (column h (u i) 0) (t i) (W.ω (t i))) (Estimates.domain ε) (p i) := by
  rw [Estimates.domain,bands_eq_domain]
  induction j generalizing m with
  | zero =>
    simp only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ Point ℝ).symm.continuous.comp
      (column_joint h hu ht ((W.ω.continuous.comp ht).mul hp.fst) hp.snd hy)
  | succ j ih =>
    let H := fun i => scaledX hj (u i)
    let V := fun i => verticalX hj (u i)
    have hH : Continuous H := ((W.diff (domain ε)
      (by omega : 0+j+1 ≤ m)).map μ).continuous.comp hu
    have hV : Continuous V := ((W.diff (domain ε)
      (by omega : 1+j+0 ≤ m)).map μ).continuous.comp hu
    refine Estimates.spatial_continuous_succ (domain_geometry he he').2
      (a := fun i => Estimates.rescale (column h (H i) 0) (t i) (W.ω (t i)))
      (b := fun i => Estimates.rescale (column h (V i) 0) (t i) (W.ω (t i)))
      (fun i => ⟨trivial,bands_eq_domain ε ▸ hy i⟩)
      (fun i => (rescaled_to_order h he he' le_rfl (H i) (t i)).reg)
      (fun i => (rescaled_to_order h he he' le_rfl (V i) (t i)).reg)
      ?_ ?_ (ih le_rfl hH) (ih le_rfl hV)
    · intro i x y hy'
      exact scaled_deriv h hj (u i) (t i) x ⟨y,hy'⟩
    · intro i x y hy'
      have hd := column_vertical h he he' (by omega) (u i) (t i) (W.ω (t i)*x) y hy'
      rw [← verticalX_column h hj (u i)] at hd
      exact hd

theorem joint_shifted (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hj : j ≤ m) (hω : ∀ t, W.ω t = l) {u : X → Strip W μ ε m} (hu : Continuous u)
    {s : X → ℝ} (hs : Continuous s) (hs' : ∀ i, s i ∈ Icc (-S) 0)
    {p : X → Point} (hp : Continuous p) (hy : ∀ i, (p i).2 ∈ bands ε) :
    Continuous fun i => iteratedFDerivWithin ℝ j
      (Estimates.rescale (shifted S (column h (u i) 0)) (s i) l) (Estimates.domain ε) (p i) := by
  let t := fun i => (⟨s i+S,shift_mem (hs' i)⟩ : J S)
  have ht : Continuous t := (hs.add continuous_const).subtype_mk _
  have h₀ := joint_rescaled h he he' hj hu ht hp hy
  simp only [hω] at h₀
  exact h₀

theorem joint_time_derivative (hS : 0 < S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hj : j ≤ n) (hω : ∀ t, W.ω t = l)
    {u : X → Strip W μ ε m} {v : X → Strip W μ ε n}
    (hf : ∀ i, Follows hS.le (u i) (v i)) (hv : Continuous v)
    {s : X → ℝ} (hs : Continuous s) (hs' : ∀ i, s i ∈ Icc (-S) 0)
    {p : X → Point} (hp : Continuous p) (hy : ∀ i, (p i).2 ∈ bands ε) :
    Continuous fun i => iteratedFDerivWithin ℝ j
      (Estimates.rescale (timeDerivative S (shifted S (column hS.le (u i) 0))) (s i) l)
      (Estimates.domain ε) (p i) := by
  apply (joint_shifted hS.le he he' hj hω hv hs hs' hp hy).congr
  intro i
  refine Eq.symm (iteratedFDerivWithin_congr ?_ (show p i ∈ Estimates.domain ε
    from ⟨trivial,hy i⟩) _)
  exact fun _ h => (hf i).time_derivative hS (hs' i) _ h.2

end GsqgSingular.GraphLevel.ErrorMode.Time
