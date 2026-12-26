/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSlicePath
public import GsqgSingular.WeightedStepContinuity

@[expose] public section

/-!
# The projected graph on its common clock

The finite label set is shared by all inputs at the current scales.
The vertical order is at most the order of the equation. Horizontal
derivatives of every fixed order obey the qualitative continuity result.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (value)
open Horizontal.Capped (Grid)
open Band (density Scales)
open scoped ContDiff Topology

variable {α ε R s u : ℝ} {φ : ℝ → ℝ} {M b : ℕ}
    {I : Type*} {l : Filter I} {s' : I → ℝ}
    (w : StripProfile α ε φ) (G : Grid) (K : ℝ)
    (F : Family ε M s) (F' : ∀ i, Family ε M (s' i))
    (N : ℤ → Course ε M s) (N' : ∀ i, ℤ → Course ε M (s' i))

theorem lattice_cut (u : ℝ) (t : Icc u 0) :
    CutAt G K (atClock (latticePath G K F N u) t) := by
  intro j hj
  have he := lattice_out G K F N (j := j) (fun h => hj.not_ge h.2) u
  exact congrArg (fun p : Course ε M u => p t) he

theorem lattice_zero (u : ℝ) (t : Icc u 0) :
    atClock (latticePath G K F N u) t 0 = 0 := by
  have he := lattice_out G K F N (j := 0) (fun h => h.1 rfl) u
  exact congrArg (fun p : Course ε M u => p t) he

include w in
theorem lattice_joint (u : ℝ) (a : ℕ) (hb : b ≤ M) :
    ContinuousOn (fun z : Icc u (0:ℝ) × ℝ × ℝ =>
      partialSlice G (atClock (latticePath G K F N u) z.1) a b z.2.1 z.2.2)
      (pathRegion ε u) :=
  partial_joint w (lattice_cut G K F N u) a hb

theorem lattice_path_moments (h : LatticeLimit w G K F F' N N' u l) (a : ℕ) :
    let X := latticePath G K F N u
    let X' := fun i => latticePath G K (F' i) (N' i) u
    (∀ i, Summable (fun j => (1+|G.freq j|)^a * ‖X' i j - X j‖)) ∧
    Tendsto (fun i => ∑' j, (1+|G.freq j|)^a * ‖X' i j - X j‖) l (𝓝 0) := by
  intro X X'
  refine moving_trace_continuity G.freq a (X := fun i j => X' i j - X j)
    (labels_finite G K) ?_ ?_
  · intro i j hj
    dsimp only [X,X']
    rw [lattice_out _ _ _ _ hj,lattice_out _ _ _ _ hj,sub_zero]
  · intro j _
    dsimp only [X,X',latticePath]
    have hh := (h j).1.sub_const (common u (projected G K F N j))
    rw [sub_self] at hh
    exact hh

theorem lattice_joint_limit (h : LatticeLimit w G K F F' N N' u l)
    (a : ℕ) (hb : b ≤ M) :
    let X := latticePath G K F N u
    let X' := fun i => latticePath G K (F' i) (N' i) u
    TendstoUniformlyOn (fun i (z : Icc u (0:ℝ) × ℝ × ℝ) =>
      partialSlice G (atClock (X' i) z.1) a b z.2.1 z.2.2)
      (fun z => partialSlice G (atClock X z.1) a b z.2.1 z.2.2) l (pathRegion ε u) := by
  obtain ⟨hs,ht⟩ := lattice_path_moments w G K F F' N N' h a
  exact partial_joint_limit w (lattice_cut G K F N u)
    (fun i => lattice_cut G K (F' i) (N' i) u) hb hs ht

theorem lattice_shape (hs : s ≤ 0)
    (hb : ∀ k X, F (-k) (barPath X) = barPath (F k X))
    (ho : ∀ k X, EvenPotential X → OddCoefficient (F k X))
    (hn : ∀ j, N (-j) = barPath (N j)) (hev : ∀ j, EvenPotential (N j))
    (u : ℝ) (t : Icc u 0) :
    let Z := slice G (atClock (latticePath G K F N u) t)
    (∀ x y, ((Z x y).re:ℂ) = Z x y) ∧
    (∀ x y, Z (x+G.period) y = Z x y) ∧
    (∀ x, ∀ y ∈ domain ε, Z (-x) (-y) = -Z x y) ∧
    (∀ y, (∫ x in G.cell, Z x y) = 0) := by
  have he (j : ℤ) :
      atClock (latticePath G K F N u) t (-j) =
        barJet (atClock (latticePath G K F N u) t j) := by
    rw [atClock,atClock,lattice_real G K F N hb hn,barPath_apply]
  exact ⟨slice_real G he,slice_period _ _,
    fun x y hy => slice_odd G (fun j => lattice_odd G K F N hs hb ho hn hev u j t y hy) x,
    (lattice_cut G K F N u t).mean_zero (lattice_zero G K F N u t)⟩

end GsqgSingular.WeightedStep

