/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseJet
public import GsqgSingular.GraphLevelResponseFirst

@[expose] public section

/-!
# Joint smoothness from a sequence of frequency equations

All time derivatives may be specified through equations on the zeroth
vertical coordinate alone. At each finite order, constant-scale spatial
differentiation preserves these equations.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {S ε l : ℝ} {m n : ℕ} {μ : Measure ℝ} {W : Weights (J S)}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

theorem joint_of_equations (hS : 0 < S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hω : ∀ t, W.ω t = l) (hn : n ≤ m) (f : ℕ → Strip W μ ε m)
    (hf : ∀ i < n, Follows hS.le (f i) (f (i+1))) :
    ContDiffOn ℝ n (column hS.le (f 0) 0) (shape (J S) (domain ε)) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact column_continuous hS.le (f 0) 0
  | succ n ih =>
    have ht := ih (m := m) (by omega) (fun i => f (i+1))
      (fun i hi => hf (i+1) (by omega))
    have hx := ih (m := n) le_rfl (fun i => scaledX hn (f i))
      (fun i hi => (hf i (by omega)).diff he he' hω (by omega : 0+n+1 ≤ m))
    have hy := ih (m := n) le_rfl (fun i => verticalX hn (f i))
      (fun i hi => (hf i (by omega)).diff he he' hω (by omega : 1+n+0 ≤ m))
    rw [verticalX_column] at hy
    have hb : ContDiffOn ℝ n (horizontal hS.le hn (f 0)) (shape (J S) (domain ε)) := by
      unfold horizontal
      simp only [hω]
      exact hx.div_const l
    rw [Nat.cast_succ]
    refine contDiffOn_event_succ (uniqueDiffOn_Icc hS) (convex_Icc _ _)
      (domain_geometry he he').2 ht hb hy ?_ ?_ ?_
    · exact fun t h x y hy' => column_time (hf 0 (by omega)) ⟨t,h⟩ x ⟨y,hy'⟩
    · exact fun t h x y hy' => column_horizontal hS.le hn (f 0) ⟨t,h⟩ x ⟨y,hy'⟩
    · exact fun t h => column_vertical hS.le he he' (by omega) (f 0) ⟨t,h⟩

/-- The value of the input path need only agree almost everywhere in
frequency with the bottom row of each finite sequence. -/
def SmoothCoefficients (h : 0 ≤ S) (u : Strip W μ ε m) : Prop :=
  ∀ n : ℕ, ∃ f : ℕ → Strip W μ ε n,
    (∀ᵐ k ∂μ, ∀ (t : J S) (y : domain ε),
      value 0 (coeff u k t) y = value 0 (coeff (f 0) k t) y) ∧
    ∀ i < n, Follows h (f i) (f (i+1))

theorem SmoothCoefficients.joint {u : Strip W μ ε m} (hS : 0 < S)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hω : ∀ t, W.ω t = l)
    (hs : SmoothCoefficients hS.le u) :
    ContDiffOn ℝ ∞ (column hS.le u 0) (shape (J S) (bands ε)) := by
  rw [bands_eq_domain,contDiffOn_infty]
  intro n
  obtain ⟨f,heq,hf⟩ := hs n
  refine (joint_of_equations hS he he' hω le_rfl f hf).congr ?_
  intro p hp
  let t := projIcc 0 S hS.le p.1.1
  have hv : value 0 (synth μ (atTime u t) p.1.2) p.2 =
      value 0 (synth μ (atTime (f 0) t) p.1.2) p.2 := by
    rw [← GraphKernel.synth_value ((KernelData.atTime_data u t).integrable (W.ω_pos t).le),
      ← GraphKernel.synth_value ((KernelData.atTime_data (f 0) t).integrable (W.ω_pos t).le)]
    exact integral_congr_ae (heq.mono fun k hk =>
      congrArg (GraphKernel.phase (k*p.1.2) * ·) (hk t ⟨_,hp.2⟩))
  rw [synth_atTime,synth_atTime] at hv
  exact congrArg Complex.re hv

theorem SmoothCoefficients.first {u : Strip W μ ε m} (hS : 0 < S)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hω : ∀ t, W.ω t = l)
    (hs : SmoothCoefficients hS.le u) :
    ContDiffOn ℝ ∞ (shifted S (column hS.le u 0)) (shape (Icc (-S) 0) (bands ε)) :=
  shifted_regular (hs.joint hS he he' hω)

end GsqgSingular.GraphLevel.ErrorMode.Time
