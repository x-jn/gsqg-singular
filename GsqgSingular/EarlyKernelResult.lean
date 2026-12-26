/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernelWeighted
public import GsqgSingular.EarlyKernelGraph
public import GsqgSingular.EarlyKernelLocality
public import GsqgSingular.EarlyKernelSpatial
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Uniform local estimates for the early kernels

Both observation points and the two derivative orders in the first
line may be chosen independently. This permits taking the supremum
for each velocity separately. The maximum norm is the product norm.
-/

noncomputable section
open Set
open scoped Real ContDiff

namespace GsqgSingular.EarlyKernel
open EarlyProfile

variable {α d ε A : ℝ} {s : Set Point} {f : Field} {n : ℕ}

/-- Equation (ep:pv) on an arbitrary subset of the plane. -/
theorem local_pv (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε) (hed : ε ≤ d)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hA : 0 ≤ A)
    (h : ∀ j ≤ n+1, ∀ x ∈ Metric.cthickening d s, ‖iteratedFDeriv ℝ j f x‖ ≤ A) :
    (∀ i ≤ n, ∀ j ≤ n, ∀ x ∈ s, ∀ y ∈ s,
      ‖iteratedFDeriv ℝ i (conv (kc α d ε) f) x‖ +
      ‖iteratedFDeriv ℝ j (Kd α d f) y‖ ≤ 8 * cost α * A) ∧
    (∀ i ≤ n, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ i (Kd α d f - conv (kc α d ε) f) x‖ ≤
        4 * cost α * ε ^ (2-α) * A) := by
  have hr (i : ℕ) (hi : i ≤ n) : ContDiff ℝ (i+1 : ℕ) f :=
    hf.of_le (by exact_mod_cast Nat.succ_le_succ hi)
  have hbnd (i : ℕ) (hi : i ≤ n) (x : Point) (hx : x ∈ s) :=
    pv_frechet ha hb hd hε (x := x) (hr i hi) hA
      (fun z hz => h i (by omega) z (Metric.closedBall_subset_cthickening hx d hz))
      (fun z hz => h (i+1) (by omega) z (Metric.closedBall_subset_cthickening hx d hz))
  constructor
  · intro i hi j hj x hx y hy
    have hl := (le_add_of_nonneg_right (norm_nonneg _)).trans (hbnd i hi x hx)
    have hu := (le_add_of_nonneg_left (norm_nonneg _)).trans (hbnd j hj y hy)
    exact (add_le_add hl hu).trans_eq (by ring)
  · intro i hi x hx
    exact error_frechet ha hb hd hε (hr i hi) hA (fun z hz => h (i+1) (by omega) z
      (Metric.closedBall_subset_cthickening hx d (Metric.closedBall_subset_closedBall hed hz)))

theorem early_pv (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d) {M : ℝ} (hM : 0 ≤ M)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hA : 0 ≤ A)
    (h : ∀ j ≤ n+1, ∀ x ∈ Metric.cthickening d s, ‖iteratedFDeriv ℝ j f x‖ ≤ A) :
    (∀ i ≤ n, ∀ j ≤ n, ∀ x ∈ s, ∀ y ∈ s,
      ‖iteratedFDeriv ℝ i (conv (kc α d (εc α M)) f) x‖ +
      ‖iteratedFDeriv ℝ j (Kd α d f) y‖ ≤ 8 * cost α * A) ∧
    (∀ i ≤ n, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ i (Kd α d f - conv (kc α d (εc α M)) f) x‖ ≤
        4 * cost α * Real.exp (-100000*M) * A) := by
  rw [← εc_power hb]
  exact local_pv ha hb (by linarith) (εc_pos α M) ((εc_le hb hM).trans (by linarith)) hf hA h

end GsqgSingular.EarlyKernel
