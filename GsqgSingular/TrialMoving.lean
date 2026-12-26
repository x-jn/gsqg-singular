/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialSource
public import GsqgSingular.TrialVelocity

@[expose] public section

/-!
# Removing the younger scalar restriction in the moving frame

The trial input belongs to L¹ even when the trial does not respect
the physical support bounds. Once the support in the central cell is
known, the same input is the smooth compact lift of the scaled scalar.
-/

noncomputable section
open Set Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.TrialYoung
open SmoothStability FiniteHistory LayerScale Scales FrameChain MovingFrame
open TrialUpdate (Trials)

variable {α b first c C t B R r : ℝ} {W : ℕ → Schauder.Window}
  {hα : 1 < α} {hu : α ≤ 2} {n i : ℕ} {p : Stage b} {z : Trials W α b first c C}

theorem younger_smooth (hα : 1 < α) (hu : α ≤ 2) (B : ℝ)
    (n : ℕ) (z : Trials W α b first c C) (i : ℕ) (ht : t ∈ Icc 0 (T b)) :
    ContDiff ℝ ∞ (younger hα hu B n z i t) := by
  unfold younger tail
  exact ContDiff.sum (fun j _ => contDiff_const.mul
    (strip_regular hα hu B (T_pos b) n z (i+j+1) ht).1)

theorem smooth_extension {G : Field} {A : Mat} (hg : ContDiff ℝ ∞ G)
    (hs : MapsTo A (rect R r) (interior cell))
    (he : EqOn (restrict R r G) G (A ⁻¹' cell)) :
    ContDiff ℝ ∞ (restrict R r G) ∧ HasCompactSupport (restrict R r G) ∧
    restrict R r G = (A ⁻¹' cell).indicator G := by
  have hc := rect_compact R r
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    HasCompactSupport.of_support_subset_isCompact hc (fun x hx => by
      by_contra hn
      exact hx (indicator_of_notMem hn _)), ?_⟩
  · by_cases hm : x ∈ rect R r
    · apply hg.contDiffAt.congr_of_eventuallyEq
      have hn : A ⁻¹' cell ∈ 𝓝 x :=
        A.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (hs hm))
      filter_upwards [hn] with y hy
      exact he hy
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hm] with y hy
      exact indicator_of_notMem hy _
  · funext x
    by_cases hm : x ∈ A ⁻¹' cell
    · rw [indicator_of_mem hm, he hm]
    · rw [indicator_of_notMem hm, restrict, indicator_of_notMem
        (show x ∉ rect R r from fun hx => hm (show A x ∈ cell from interior_subset (hs hx)))]

def Inside (b : ℝ) (p : Stage b) (i : ℕ) (t : ℝ) : Prop :=
  MapsTo (p.F.A (w b i) t) (rect (Q b (i+1)) (radius b (i+1))) (interior cell)

def Trapped (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (p : Stage b) (i : ℕ) (t : ℝ) : Prop :=
  ∀ x ∈ cell, younger hα hu B n z (i+1) t x ≠ 0 →
    let X := p.F.B (w b i) t x
    |X.1| ≤ Q b (i+1) ∧ |X.2| ≤ radius b (i+1)

theorem Trapped.eqOn (h : Trapped hα hu B n z p i t) (ht : t ∈ Icc 0 (T b)) :
    EqOn (movingData hα hu B n i z p t) (translated hα hu B n i z p t)
      (p.F.A (w b i) t ⁻¹' cell) := by
  intro x hx
  by_cases he : younger hα hu B n z (i+1) t (p.F.A (w b i) t x) = 0
  · simp [movingData,translated,restrict,Set.indicator,he]
  · have hr := h _ hx he
    dsimp only at hr
    rw [p.F.B_A (w_pos _ _) ht] at hr
    exact indicator_of_mem ((rect_mem x).mpr hr) _

theorem Trapped.smooth (h : Trapped hα hu B n z p i t) (ht : t ∈ Icc 0 (T b))
    (ha : Inside b p i t) :
    let F := movingData hα hu B n i z p t
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      F = (p.F.A (w b i) t ⁻¹' cell).indicator (translated hα hu B n i z p t) :=
  smooth_extension (contDiff_const.mul
    ((younger_smooth hα hu B n z (i+1) ht).comp (p.F.A (w b i) t).contDiff))
      ha (h.eqOn ht)

end GsqgSingular.TrialYoung
