/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/StripMap.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Quotient
public import GsqgSingular.StripMollify

@[expose] public section

/-!
# Passing the strip outputs to the outer self-map

The compactly supported output in (S3) lives on the plane. Here it is
periodized with explicit local charts, transferring every derivative
estimate across the boundary of the period cell. The first strip is already
periodic. Pointwise continuity suffices for the product map because it takes
values in the compact set of complete jets.
-/

noncomputable section
open Set Filter Real
open scoped Topology ContDiff

namespace GsqgSingular.StripMap

theorem reduce_to_cell (x : Point) : ∃ k, x - lattice k ∈ cell := by
   obtain ⟨y,hy,k,hx⟩ := Quotient.exists_cell x
   exact ⟨k,by rw [hx,add_sub_cancel_right]; exact hy⟩

section Periodize

def shift (x : Point) : Mode := (reduce_to_cell x).choose

theorem shift_mem (x : Point) : x - lattice (shift x) ∈ cell :=
  (reduce_to_cell x).choose_spec

/-- Use the central copy. On overlaps both local expressions vanish. -/
def periodize (f : Field) (x : Point) : ℝ := f (x - lattice (shift x))

private theorem cell_norm {x : Point} (hx : x ∈ cell) : ‖x‖ ≤ π := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨hx.1.1,hx.2.1⟩) (abs_le.mpr ⟨hx.1.2,hx.2.2⟩)

private theorem coordinate_gap {k m : ℤ} (h : k ≠ m) :
    2 * π ≤ |2 * π * k - 2 * π * m| := by
  have hg : (1 : ℤ) ≤ |k-m| := by
    have := abs_pos.mpr (sub_ne_zero.mpr h)
    omega
  have hg' : (1 : ℝ) ≤ |(k : ℝ) - m| := by exact_mod_cast hg
  rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  exact le_mul_of_one_le_right Real.two_pi_pos.le hg'

theorem lattice_gap {k m : Mode} (h : k ≠ m) :
    2 * π ≤ ‖lattice k - lattice m‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases h₁ : k.1 = m.1
  · exact le_max_of_le_right (coordinate_gap (show k.2 ≠ m.2 from fun h₂ => h (Prod.ext h₁ h₂)))
  · exact le_max_of_le_left (coordinate_gap h₁)

variable {r : ℝ} {f : Field} (hr : r < π) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ r)

private theorem vanish_other {x : Point} {k m : Mode} (h : k ≠ m)
    (hx : ‖x - lattice k‖ < 2 * π - r) (hf' : ∀ x, f x ≠ 0 → ‖x‖ ≤ r) :
    f (x - lattice m) = 0 := by
  by_contra hn
  have hu : 2 * π ≤ ‖x - lattice m‖ + ‖x - lattice k‖ := by
    have hg := lattice_gap h
    rw [show lattice k - lattice m = (x - lattice m) - (x - lattice k) by abel] at hg
    exact hg.trans (norm_sub_le _ _)
  linarith [hf' _ hn]

include hr hf

theorem periodize_chart {x : Point} {k : Mode} (hx : ‖x - lattice k‖ < 2 * π - r) :
    periodize f x = f (x - lattice k) := by
  by_cases h : k = shift x
  · rw [h]
    rfl
  · have hy := (cell_norm (shift_mem x)).trans_lt (show π < 2 * π - r by linarith)
    rw [periodize, vanish_other h hx hf, vanish_other (Ne.symm h) hy hf]

theorem periodize_local {x : Point} {k : Mode} (hx : x - lattice k ∈ cell) :
    periodize f =ᶠ[𝓝 x] fun z => f (z - lattice k) := by
  have hc : Continuous (fun z => ‖z - lattice k‖) := (continuous_id.sub continuous_const).norm
  have ht := (cell_norm hx).trans_lt (show π < 2 * π - r by linarith)
  exact (hc.continuousAt.eventually (gt_mem_nhds ht)).mono fun _ hz =>
    periodize_chart hr hf hz

theorem periodize_cell {x : Point} (hx : x ∈ cell) : periodize f x = f x := by
  have he : x - lattice 0 = x := by simp [lattice]
  have h := (periodize_local hr hf (show x - lattice 0 ∈ cell by rw [he]; exact hx)).eq_of_nhds
  rwa [he] at h

theorem periodize_periodic : Periodic (periodize f) := by
  intro x k
  have he : x + lattice k - lattice (shift x + k) = x - lattice (shift x) := by
    ext <;> simp [lattice] <;> ring
  have hx : x + lattice k - lattice (shift x + k) ∈ cell := he.symm ▸ shift_mem x
  rw [(periodize_local hr hf hx).eq_of_nhds, he]
  rfl

theorem periodize_even (heven : ∀ x, f (-x) = f x) (x : Point) :
    periodize f (-x) = periodize f x := by
  have h : -x - lattice (-shift x) = -(x - lattice (shift x)) := by
    ext <;> simp [lattice] <;> ring
  have hx : ‖-x - lattice (-shift x)‖ < 2 * π - r := by
    rw [h, norm_neg]
    exact (cell_norm (shift_mem x)).trans_lt (by linarith)
  rw [periodize_chart hr hf hx, h, heven]
  rfl

theorem periodize_smooth {n : ℕ∞ω} (hs : ContDiff ℝ n f) : ContDiff ℝ n (periodize f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (hs.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (periodize_local hr hf (shift_mem x))

theorem periodize_derivatives (k : ℕ) (x : Point) :
    iteratedFDeriv ℝ k (periodize f) x = iteratedFDeriv ℝ k f (x - lattice (shift x)) := by
  rw [((periodize_local hr hf (shift_mem x)).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
    iteratedFDeriv_comp_sub]

end Periodize

end GsqgSingular.StripMap
