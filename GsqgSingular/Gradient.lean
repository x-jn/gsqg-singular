/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Gradient.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Spec
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Continuity of spatial derivatives on a closed time slab
-/

noncomputable section

namespace GsqgSingular.Gradient

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

variable {α S T : ℝ} {θ : Path} {u : Velocity} {f : Field}

theorem cell_compact : IsCompact cell := isCompact_Icc

theorem cell_nonempty : cell.Nonempty := by
  have h := Real.pi_pos.le
  exact ⟨(0, 0), ⟨⟨neg_nonpos.mpr h, neg_nonpos.mpr h⟩, ⟨h, h⟩⟩⟩

theorem cell_closure_interior : closure (interior cell) = cell := by
  have h : -Real.pi ≠ Real.pi :=
    ((neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos).ne
  unfold cell
  rw [← Icc_prod_Icc, interior_prod_eq, closure_prod_eq, closure_interior_Icc h]

/-- Spatial derivatives come from the joint hypothesis on the time cylinder.
No smooth extension of the trajectory outside its time domain is used. -/
theorem continuousOn_spatial (s : Set ℝ)
    (h : ContDiffOn ℝ ∞ (Function.uncurry θ) (s ×ˢ (univ : Set Point))) :
    ContinuousOn (fun p : ℝ × Point => fderiv ℝ (θ p.1) p.2)
      (s ×ˢ (univ : Set Point)) := by
  let A := s ×ˢ (univ : Set Point)
  have hc : ContDiffOn ℝ ∞ (Function.uncurry fun p : ℝ × Point => θ p.1)
      (A ×ˢ (univ : Set Point)) :=
    h.comp ((contDiffOn_fst.fst).prodMk contDiffOn_snd) (fun _ hx => ⟨hx.1.1, hx.2⟩)
  intro x hx
  have hd := ContDiffWithinAt.fderivWithin (m := 0)
    (f := fun p : ℝ × Point => θ p.1) (g := Prod.snd)
    (hc (x, x.2) ⟨hx, trivial⟩) contDiffWithinAt_snd uniqueDiffOn_univ
    (by simp) hx (by simp)
  simpa only [fderivWithin_univ] using hd.continuousWithinAt

end GsqgSingular.Gradient
