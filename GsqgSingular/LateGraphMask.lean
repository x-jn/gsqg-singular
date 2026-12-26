/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphShift
public import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

@[expose] public section

/-!
# Scalar Fourier multiplication as a bounded operator on the full graph space

The series converges in operator norm. At each output frequency the
coefficient is the entire convolution. After synthesis it is the
pointwise scalar product, including all vertical jet coordinates.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 680000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal Horizontal.VerticalJet Horizontal.Capped PacketBudget

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {G : Grid} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {K ρ Δ B c : ℝ} {C : ℤ → ℂ} {i : ℕ}

namespace Admissible
variable (h : Admissible W K ρ)

def mask (G : Grid) (E : Set ℝ) [CompactSpace E] (m : ℕ) (C : ℤ → ℂ) :
    Space G (ENNReal.ofReal K) W E m →L[ℂ] Space G (ENNReal.ofReal K) W E m :=
  ∑' n, C n • h.shift G E m n

theorem mask_major (G : Grid) (E : Set ℝ) [CompactSpace E] (m : ℕ) (C : ℤ → ℂ) (n : ℤ) :
    ‖C n • h.shift G E m n‖ ≤ windowCost G m K ρ C n := by
  rw [norm_smul,windowCost,mul_comm ‖C n‖]
  exact mul_le_mul_of_nonneg_right (h.shift_norm ..) (norm_nonneg _)

theorem mask_absolute (E : Set ℝ) [CompactSpace E] (hs : Summable (windowCost G m K ρ C)) :
    Summable (fun n => ‖C n • h.shift G E m n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h.mask_major G E m C) hs

theorem mask_norm (E : Set ℝ) [CompactSpace E] (hs : Summable (windowCost G m K ρ C)) :
    ‖h.mask G E m C‖ ≤ ∑' j, windowCost G m K ρ C j :=
  (norm_tsum_le_tsum_norm (h.mask_absolute E hs)).trans
    ((h.mask_absolute E hs).tsum_le_tsum (h.mask_major G E m C) hs)

theorem mask_apply (hs : Summable (windowCost G m K ρ C))
    (u : Space G (ENNReal.ofReal K) W E m) :
    HasSum (fun n => C n • h.shift G E m n u) (h.mask G E m C u) :=
  hasSum_apply (h.mask_absolute E hs).of_norm.hasSum u

theorem mask_coeff (hs : Summable (windowCost G m K ρ C))
    (u : Space G (ENNReal.ofReal K) W E m) (j : ℤ) :
    HasSum (fun n => C n • coeff u (j-n)) (coeff (h.mask G E m C u) j) := by
  apply ((atIndex G (ENNReal.ofReal K) W E m j).hasSum (h.mask_apply hs u)).congr_fun
  intro n
  change _ = coeff (C n • h.shift G E m n u) j
  rw [coeff_smul,h.shift_coeff]

theorem mask_synthesis (hs : Summable (windowCost G m K ρ C))
    (u : Space G (ENNReal.ofReal K) W E m) (x : ℝ) (t : T) {z : ℂ}
    (hz : HasSum (fun j => phase G j x * C j) z) :
    synth G (ENNReal.ofReal K) W E m x t (h.mask G E m C u) =
      z • synth G (ENNReal.ofReal K) W E m x t u := by
  let S := synth G (ENNReal.ofReal K) W E m x t
  refine (S.hasSum (h.mask_apply hs u)).unique ((hz.smul_const (S u)).congr_fun ?_)
  intro j
  rw [map_smul]
  unfold S
  rw [h.shift_synthesis,smul_smul,mul_comm]

theorem eta_mask (hb : CutBound G Δ i m K ρ B c)
    (u : Space G (ENNReal.ofReal K) W E m) (x : ℝ) (t : T) :
    synth G (ENNReal.ofReal K) W E m x t (h.mask G E m (etaCoeff G Δ i) u) =
      (eta G Δ i x:ℂ) • synth G (ENNReal.ofReal K) W E m x t u :=
  h.mask_synthesis hb.summable u x t (hb.synthesis h.cap h.radius x)

theorem derivative_mask (hb : CutBound G Δ i m K ρ B c)
    (u : Space G (ENNReal.ofReal K) W E m) (x : ℝ) (t : T) :
    synth G (ENNReal.ofReal K) W E m x t
        (h.mask G E m (dxCoeff G (etaCoeff G Δ i)) u) =
      ((deriv (eta G Δ i) x : ℝ) : ℂ) • synth G (ENNReal.ofReal K) W E m x t u :=
  h.mask_synthesis hb.dx.1 u x t (hb.deriv_synthesis h.cap h.radius x)

theorem difference_mask (hb : CutBound G Δ i m K ρ B c)
    (u : Space G (ENNReal.ofReal K) W E m) (x d : ℝ) (t : T) :
    synth G (ENNReal.ofReal K) W E m x t
        (h.mask G E m (diffCoeff G d (etaCoeff G Δ i)) u) =
      ((eta G Δ i (x-d):ℂ) - eta G Δ i x) • synth G (ENNReal.ofReal K) W E m x t u :=
  h.mask_synthesis (hb.diff d).1 u x t (hb.diff_synthesis h.cap h.radius x d)

theorem mask_bounds (hb : CutBound G Δ i m K ρ B c) (E : Set ℝ) [CompactSpace E] :
    ‖h.mask G E m (etaCoeff G Δ i)‖ ≤ B * Real.log ((i:ℝ)+2) ∧
    ‖h.mask G E m (dxCoeff G (etaCoeff G Δ i))‖ ≤ B/Δ ∧
    ∀ d, ‖h.mask G E m (diffCoeff G d (etaCoeff G Δ i))‖ ≤ |d| * (B/Δ) :=
  ⟨(h.mask_norm E hb.summable).trans hb.total,(h.mask_norm E hb.dx.1).trans hb.dx.2,
    fun d => (h.mask_norm E (hb.diff d).1).trans (hb.diff d).2⟩

end Admissible
end GsqgSingular.LateGraph
