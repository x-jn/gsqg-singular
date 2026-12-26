module

public import GsqgSingular.BandAction
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

@[expose] public section

/-! # A sharp split of the singular graph kernel in ev:cut

Set q = α − 1. The unweighted kernel is nonnegative and antitone
on positive radii. On the exterior interval the vector second mean
value theorem bounds the integral by a primitive of the density times
G(δ). This recovers one full derivative there. On the interior interval
integrate the power majorant exactly. Neither estimate differentiates
the kernel at coincidence.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open Band (G d)

variable {q k v R δ H B : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

theorem green_le (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hv : 0 < v) :
    G q k v ≤ d q * v^(-q) := by
  rw [Real.rpow_neg hv.le,← div_eq_mul_inv,← Band.base_eq hv]
  exact Band.G_le_base hq k hv

theorem green_integrable (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hR : 0 ≤ R) :
    IntervalIntegrable (G q k) volume 0 R := by
  have hi : IntervalIntegrable (fun v => d q * v^(-q)) volume 0 R :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith only [hq.2])).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  apply Integrable.mono' hi.1 (Band.G_measurable hq k).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [Real.norm_of_nonneg (Band.G_nonneg hq k hv.1)]
  exact green_le hq k hv.1

theorem green_smul_integrable (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hR : 0 ≤ R)
    (hf : ContinuousOn f (Icc 0 R)) :
    IntervalIntegrable (fun v => G q k v • f v) volume 0 R :=
  (green_integrable hq k hR).smul_continuousOn (by rwa [uIcc_of_le hR])

theorem green_near (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc 0 δ)) (hh : ∀ v ∈ Icc 0 δ, ‖f v‖ ≤ H) :
    IntervalIntegrable (fun v => G q k v • f v) volume 0 δ ∧
    ‖∫ v in (0:ℝ)..δ, G q k v • f v‖ ≤ d q / (1-q) * δ^(1-q) * H := by
  have hi : IntervalIntegrable (fun v => (d q * H) * v^(-q)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith only [hq.2])).const_mul _
  have he : (∫ v in (0:ℝ)..δ, (d q * H) * v^(-q)) = d q / (1-q) * δ^(1-q) * H := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith only [hq.2])),show -q+1 = 1-q by ring,
      Real.zero_rpow (sub_pos.mpr hq.2).ne',sub_zero]
    ring
  refine ⟨green_smul_integrable hq k hδ.le hf,
    (intervalIntegral.norm_integral_le_of_norm_le hδ.le ?_ hi).trans_eq he⟩
  filter_upwards with v hv
  rw [norm_smul,Real.norm_of_nonneg (Band.G_nonneg hq k hv.1)]
  exact (mul_le_mul (green_le hq k hv.1) (hh v (Ioc_subset_Icc_self hv))
    (norm_nonneg _) ((Band.G_nonneg hq k hv.1).trans (green_le hq k hv.1))).trans_eq (by ring)

/-- A single primitive estimate covers both j = 0 and j > 0. -/
theorem green_cut_side (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hδ : δ ∈ Ioc 0 R)
    (hf : ContinuousOn f (Icc 0 R)) (hh : ∀ v ∈ Icc 0 δ, ‖f v‖ ≤ H)
    (hb : ∀ ξ ∈ Icc δ R, ‖∫ v in δ..ξ, f v‖ ≤ B) :
    ‖∫ v in (0:ℝ)..R, G q k v • f v‖ ≤ d q / (1-q) * δ^(1-q) * H + d q * δ^(-q) * B := by
  have hr := hδ.1.trans_le hδ.2
  obtain ⟨hi,hnear⟩ := green_near hq k hδ.1 (hf.mono (Icc_subset_Icc_right hδ.2)) hh
  have hfar := (green_smul_integrable hq k hr.le hf).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc (Ioc_subset_Icc_self hδ)) right_mem_uIcc)
  have hanti : AntitoneOn (G q k) (Icc δ R) :=
    fun _ hv _ _ hvw => Band.G_anti hq k (hδ.1.trans_le hv.1) hvw
  obtain ⟨ξ,hξ,hbound⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
    hδ.2 (Band.G_nonneg hq k hr) hanti
    ((hf.mono (Icc_subset_Icc_left hδ.1.le)).intervalIntegrable_of_Icc hδ.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hfar]
  exact (norm_add_le _ _).trans (add_le_add hnear (hbound.trans
    (mul_le_mul (green_le hq k hδ.1) (hb ξ hξ) (norm_nonneg _)
      ((Band.G_nonneg hq k hδ.1).trans (green_le hq k hδ.1)))))

/-- Symmetric convolution written in nonnegative separation coordinates.
The natural band application uses R larger than the diameter of E. -/
def green (q k R : ℝ) (f : ℝ → E) (y : ℝ) :=
  (∫ v in (0:ℝ)..R, G q k v • f (y-v)) + ∫ v in (0:ℝ)..R, G q k v • f (y+v)

theorem green_cut (hq : q ∈ Ioo (0:ℝ) 1) (k y : ℝ) (hδ : δ ∈ Ioc 0 R)
    (hf : Continuous f) (hh : ∀ z, ‖f z‖ ≤ H)
    (hb : ∀ u t, u ≤ t → ‖∫ z in u..t, f z‖ ≤ B) :
    ‖green q k R f y‖ ≤ 2 * (d q / (1-q) * δ^(1-q) * H + d q * δ^(-q) * B) := by
  have h₁ (v : ℝ) (hv : v ∈ Icc δ R) : ‖∫ r in δ..v, f (y-r)‖ ≤ B := by
    rw [intervalIntegral.integral_comp_sub_left]
    exact hb _ _ (sub_le_sub_left hv.1 _)
  have h₂ (v : ℝ) (hv : v ∈ Icc δ R) : ‖∫ r in δ..v, f (y+r)‖ ≤ B := by
    rw [intervalIntegral.integral_comp_add_left]
    exact hb _ _ (add_le_add_right hv.1 _)
  rw [green,two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (green_cut_side hq k hδ (f := fun v => f (y-v))
      (hf.comp (continuous_const.sub continuous_id)).continuousOn (fun _ _ => hh _) h₁)
    (green_cut_side hq k hδ (f := fun v => f (y+v))
      (hf.comp (continuous_const.add continuous_id)).continuousOn (fun _ _ => hh _) h₂))

/-- Zeroth order: only the L¹ mass of the density enters the far part. -/
theorem green_cut_zero (hq : q ∈ Ioo (0:ℝ) 1) (k y : ℝ) (hδ : δ ∈ Ioc 0 R)
    (hf : Continuous f) (hh : ∀ z, ‖f z‖ ≤ H)
    (hi : Integrable f volume) (hb : (∫ z, ‖f z‖) ≤ B) :
    ‖green q k R f y‖ ≤ 2 * (d q / (1-q) * δ^(1-q) * H + d q * δ^(-q) * B) := by
  apply green_cut hq k y hδ hf hh
  intro u t hut
  rw [intervalIntegral.integral_of_le hut]
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral hi.norm (Eventually.of_forall (fun _ => norm_nonneg _))).trans hb)

variable [CompleteSpace E]

/-- Positive orders: take a primitive of the last derivative of the
density. No L¹ bound for the derivative of G across zero is needed. -/
theorem green_cut_derivative {g : ℝ → E} (hq : q ∈ Ioo (0:ℝ) 1) (k y : ℝ)
    (hδ : δ ∈ Ioc 0 R) (hf : Continuous f) (hh : ∀ z, ‖f z‖ ≤ H)
    (hg : ∀ z, HasDerivAt g (f z) z) (hb : ∀ z, ‖g z‖ ≤ B) :
    ‖green q k R f y‖ ≤ 2 * (d q / (1-q) * δ^(1-q) * H + d q * δ^(-q) * (2 * B)) := by
  apply green_cut hq k y hδ hf hh
  intro u t _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hg z)
    (hf.intervalIntegrable u t),two_mul]
  exact (_root_.norm_sub_le _ _).trans (add_le_add (hb t) (hb u))

/-- In the singular range these are precisely δ^β and δ^(β−1)
for β = 2−α. The bound is uniform in the horizontal frequency. -/
theorem ev_cut_derivative {α : ℝ} {g : ℝ → E} (ha : 1 < α) (ha' : α < 2)
    (k y : ℝ) (hδ : δ ∈ Ioc 0 R) (hf : Continuous f) (hh : ∀ z, ‖f z‖ ≤ H)
    (hg : ∀ z, HasDerivAt g (f z) z) (hb : ∀ z, ‖g z‖ ≤ B) :
    let β := 2 - α
    ‖green (α-1) k R f y‖ ≤ 2 * d (α-1) / β * δ^β * H + 4 * d (α-1) * δ^(β-1) * B := by
  intro β
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ha,by linarith only [ha']⟩
  refine (green_cut_derivative hq k y hδ hf hh hg hb).trans_eq ?_
  rw [show 1-(α-1) = β by unfold β; ring,show -(α-1) = β-1 by unfold β; ring]
  ring

end GsqgSingular.Propagator
