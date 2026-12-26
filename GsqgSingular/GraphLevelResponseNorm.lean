/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseSpatial

@[expose] public section

/-!
# Spatial bounds and dependence in the first-strip graph norm

The time derivative is taken at fixed (x,y), with both endpoints
included. Its spatial derivative order is that of the right-hand side.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.Weights
open Horizontal.KernelData (Strip)

variable {S ε l : ℝ} {μ : Measure ℝ} {W : Weights (J S)} {m n : ℕ}
    {u : Strip W μ ε m} {v : Strip W μ ε n}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 500000

def timeDerivative (S : ℝ) (Z : Event → ℝ) (q : Event) : ℝ :=
  derivWithin (fun s => Z ((s,q.1.2),q.2)) (Icc (-S) 0) q.1.1

theorem Follows.time_derivative (hS : 0 < S) (hf : Follows hS.le u v)
    {s : ℝ} (hs : s ∈ Icc (-S) 0) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    timeDerivative S (shifted S (column hS.le u 0)) ((s,x),y) =
      shifted S (column hS.le v 0) ((s,x),y) := by
  let t : J S := ⟨s+S,shift_mem hs⟩
  have ht : HasDerivWithinAt (fun r => r+S) 1 (Icc (-S) 0) s :=
    ((hasDerivAt_id' s).add_const S).hasDerivWithinAt
  have h := (column_time (u := u) (v := v) hf t x ⟨y,bands_eq_domain ε ▸ hy⟩).comp
    s ht (fun _ h => shift_mem h)
  rw [mul_one] at h
  exact h.derivWithin (uniqueDiffOn_Icc (neg_lt_zero.mpr hS) s hs)

theorem Follows.time_bound (hS : 0 < S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hf : Follows hS.le u v) {s : ℝ} (hs : s ∈ Icc (-S) 0) :
    let t : J S := ⟨s+S,shift_mem hs⟩
    Estimates.Bounded (Estimates.domain ε) n (2^n * W.w t * ‖v‖)
      (Estimates.rescale (timeDerivative S (shifted S (column hS.le u 0))) s (W.ω t)) := by
  intro t
  apply (shifted_bound hS.le he he' v hs).congr
  intro p hp
  exact hf.time_derivative hS hs _ hp.2

theorem Follows.uniform_time_bound (hS : 0 < S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hf : Follows hS.le u v) (hω : ∀ t, W.ω t = l) {B : ℝ} (hb : ∀ t, W.w t * ‖v‖ ≤ B) :
    ∀ s ∈ Icc (-S) 0, Estimates.Bounded (Estimates.domain ε) n (2^n * B)
      (Estimates.rescale (timeDerivative S (shifted S (column hS.le u 0))) s l) := by
  intro s hs
  have hd := hf.time_bound hS he he' hs
  dsimp only at hd
  rw [hω] at hd
  exact hd.enlarge (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb _) (by positivity))

theorem shifted_sub (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hω : ∀ t, W.ω t = l) (hw : ∀ t, W.w t ≤ 1)
    (a b : Strip W μ ε m) {s : ℝ} (hs : s ∈ Icc (-S) 0) :
    Estimates.Bounded (Estimates.domain ε) m (2^m * ‖a-b‖)
      (Estimates.rescale (shifted S (column h a 0)) s l -
       Estimates.rescale (shifted S (column h b 0)) s l) := by
  let t : J S := ⟨s+S,shift_mem hs⟩
  have hd := rescaled_sub h he he' a b t
  rw [hω t] at hd
  exact hd.enlarge (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (hw t)) (norm_nonneg _))

theorem uniform_dependence {X : Type*} [TopologicalSpace X] (h : 0 ≤ S)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hω : ∀ t, W.ω t = l) (hw : ∀ t, W.w t ≤ 1)
    {u : X → Strip W μ ε m} (hu : Continuous u) (a : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ b in 𝓝 a, ∀ s ∈ Icc (-S) 0, Estimates.Bounded (Estimates.domain ε) m d
      (Estimates.rescale (shifted S (column h (u b) 0)) s l -
       Estimates.rescale (shifted S (column h (u a) 0)) s l) := by
  have hc : Continuous (fun b => (2:ℝ)^m * ‖u b-u a‖) :=
    continuous_const.mul (hu.sub continuous_const).norm
  have h₀ : (2:ℝ)^m * ‖u a-u a‖ < d := by simpa using hd
  filter_upwards [(hc.tendsto a).eventually (gt_mem_nhds h₀)] with b hb
  intro s hs
  exact (shifted_sub h he he' hω hw (u b) (u a) hs).enlarge (le_of_lt hb)

end GsqgSingular.GraphLevel.ErrorMode.Time
