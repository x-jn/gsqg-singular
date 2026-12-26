module

public import GsqgSingular.PropagatorKernelDerivative
public import GsqgSingular.GraphKernelLinear
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! # The cutoff estimate on the Fourier block of the graph generator

The Riesz normalization in GraphKernel.blockIntegral uses q = α−1
and the absolute frequency. The identity below restricts to the slab
|y−t| ≤ 3 before applying the two one-sided integral estimates. Relative
derivatives at all boundary points agree with those of the smooth
extension by convolution.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open Horizontal.VerticalJet
open GraphKernel (blockDensity blockIntegral)

variable {α ε k y δ H B : ℝ} {f : ℝ → ℂ} {M j : ℕ} {A : ℕ → ℝ}

theorem block_eq_green (ha : 1 < α) (ha' : α < 2) (k : ℝ) (hf : Continuous f)
    (hb : ∀ t, ‖f t‖ ≤ H) (hs : ∀ t, f t ≠ 0 → |y-t| ≤ 3) :
    blockIntegral α k y f = green (α-1) |k| 3 f y := by
  let J (v : ℝ) := Band.G (α-1) |k| |v| • f (y-v)
  have he : J = fun v => blockDensity α k y f (y-v) := by
    funext v
    simp only [J,blockDensity,sub_sub_cancel,Complex.real_smul]
  have hi : Integrable J := by
    rw [he]
    exact (GraphKernel.source_transform ha ha' k hf.measurable hb hs).1.comp_sub_left y
  have hzero (v : ℝ) (hv : v ∉ Icc (-3:ℝ) 3) : J v = 0 := by
    have hz : f (y-v) = 0 := by
      by_contra hn
      apply hv
      simpa only [sub_sub_cancel,abs_le,mem_Icc] using hs _ hn
    simp only [J,hz,smul_zero]
  have hleft : (∫ v in (-3:ℝ)..0, J v) =
      ∫ v in (0:ℝ)..3, Band.G (α-1) |k| v • f (y+v) := by
    calc
      _ = ∫ v in (0:ℝ)..3, J (-v) := by rw [intervalIntegral.integral_comp_neg,neg_zero]
      _ = _ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3)]
        intro v hv
        simp only [J,abs_neg,abs_of_nonneg hv.1,sub_neg_eq_add]
  have hright : (∫ v in (0:ℝ)..3, J v) =
      ∫ v in (0:ℝ)..3, Band.G (α-1) |k| v • f (y-v) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3)]
    intro v hv
    simp only [J,abs_of_nonneg hv.1]
  calc
    blockIntegral α k y f = ∫ v, J v := by
      rw [he,integral_sub_left_eq_self]
      rfl
    _ = ∫ v in Icc (-3:ℝ) 3, J v := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-3:ℝ) ≤ 3),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hi.intervalIntegrable (a := -3) (b := 0)) (hi.intervalIntegrable (a := 0) (b := 3)),
        hleft,hright,add_comm]
      rfl

/-- Equality at the two closed bands, including both endpoints. -/
theorem block_eqOn_green (ha : 1 < α) (ha' : α < 2) (k : ℝ)
    (hf : Continuous f) (hb : ∀ t, ‖f t‖ ≤ H) (hs : ∀ t ∉ domain ε, f t = 0)
    (hε : ε ≤ 1/10) :
    EqOn (fun y => blockIntegral α k y f) (green (α-1) |k| 3 f) (domain ε) := by
  intro y hy
  refine block_eq_green ha ha' k hf hb ?_
  intro t ht
  have ht' : t ∈ domain ε := by_contra (fun hn => ht (hs _ hn))
  rcases hy with hy | hy <;> rcases ht' with ht' | ht' <;>
    exact abs_le.mpr ⟨by linarith only [hε,hy.1,ht'.2],by linarith only [hε,hy.2,ht'.1]⟩

theorem block_regular (ha : 1 < α) (ha' : α < 2) (k : ℝ)
    (hf : ContDiff ℝ M f) (hb : ∀ i ≤ M, ∀ t, ‖iteratedDeriv i f t‖ ≤ A i)
    (hs : ∀ t ∉ domain ε, f t = 0) (hε : ε ≤ 1/10) :
    ContDiffOn ℝ M (fun y => blockIntegral α k y f) (domain ε) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ha,by linarith only [ha']⟩
  have h₀ := hb 0 (Nat.zero_le M)
  rw [iteratedDeriv_zero] at h₀
  exact (green_regular hq |k| (by norm_num : (0:ℝ) ≤ 3) hf hb).1.contDiffOn.congr
    (block_eqOn_green ha ha' k hf.continuous h₀ hs hε)

/-- Ev:cut for the actual Fourier multiplier on both bands. -/
theorem block_jet_cut (ha : 1 < α) (ha' : α < 2) (k : ℝ)
    (hf : ContDiff ℝ M f) (hb : ∀ i ≤ M, ∀ t, ‖iteratedDeriv i f t‖ ≤ A i)
    (hs : ∀ t ∉ domain ε, f t = 0) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hi : Integrable f volume) (hB : (∫ t, ‖f t‖) ≤ B)
    (hδ : δ ∈ Ioc 0 1) (hj : j ≤ M) (hy : y ∈ domain ε) :
    let β := 2-α
    ‖iteratedDerivWithin j (fun z => blockIntegral α k z f) (domain ε) y‖ ≤
      2 * Band.d (α-1) / β * δ^β * A j + 2 * Band.d (α-1) * δ^(β-1) *
      (if j = 0 then B else 2 * A (j-1)) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ha,by linarith only [ha']⟩
  have hbase := hb 0 (Nat.zero_le M)
  rw [iteratedDeriv_zero] at hbase
  have he := block_eqOn_green ha ha' k hf.continuous hbase hs hε
  have hcont := (green_regular hq |k| (by norm_num : (0:ℝ) ≤ 3) hf hb).1
  have hj' : ContDiffAt ℝ j (green (α-1) |k| 3 f) y :=
    (hcont.of_le (Nat.cast_le.mpr hj)).contDiffAt
  rw [iteratedDerivWithin_congr he hy,iteratedDerivWithin_eq_iteratedDeriv
    (domain_geometry h₀ hε).2 hj' hy]
  exact green_jet_cut ha ha' |k| y ⟨hδ.1,hδ.2.trans (by norm_num : (1:ℝ) ≤ 3)⟩ hf hb hi hB hj

end GsqgSingular.Propagator
