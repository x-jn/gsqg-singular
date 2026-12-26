/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# A radial bound uniform in the strip width

A genuine plateau controls the velocity close to the centre. Away from the
plateau, the first derivative of the normalized field may grow linearly in
the distance measured in units of the strip width. Thus an inner uniform
bound and a much larger global derivative bound suffice when the comparison
region covers the transition between the two.
-/

noncomputable section

open Set Metric MeasureTheory
open scoped ContDiff
namespace GsqgSingular.Causal.Observed
open PV PV.Convolution

variable {α δ A U : ℝ} {f : Field}

theorem local_velocity (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hf : SmoothPeriodic f) (hb : ∀ y, f y ∈ Icc 0 1) (hA : 1 ≤ A) (x : Point)
    (hd : ∀ y, ‖y-x‖ ≤ δ → δ * ‖fderiv ℝ f y‖ ≤ A) :
    ‖Synthesis.velocity α f x‖ ≤ A * (6 / (α * (α - 1)) * δ ^ (1 - α)) := by
  have h1 : SmoothPeriodic (1 : Field) := ⟨contDiff_const, fun _ _ => rfl⟩
  have heq : commutator α f 1 x = -Synthesis.velocity α f x := by
    have hker (z : Point) : commutatorKernel α f 1 x z = -compensated α f x z := by
      simp only [commutatorKernel, Pi.one_apply, mul_one, compensated, ← neg_smul, neg_sub]
    rw [commutator_integral ha hu hf h1,
      velocity_eq_integral ha hu hf (Synthesis.velocity_smooth hu.le hf).continuous
        (Synthesis.velocity_periodic _ _) (Synthesis.velocity_law hu.le hf)]
    simp_rw [hker, integral_neg, smul_neg]
  have hA' := zero_le_one.trans hA
  have hnear (z) (hz : z ∈ core δ) : |f x - f (x-z)| ≤ A/δ * radius z := by
    have hz' : x-z ∈ closedBall x δ := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact (norm_le_radius _).trans hz
    have hh := (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hf.1.differentiable (by simp) y)
      (fun y hy => (le_div_iff₀' hδ).mpr (hd y (by rwa [mem_closedBall,dist_eq_norm] at hy)))
      hz' (mem_closedBall_self hδ.le)
    rw [Real.norm_eq_abs, sub_sub_cancel] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_le_radius z) (div_nonneg hA' hδ.le))
  have hfar (z) (_ : z ∈ exterior δ) : |f x - f (x-z)| ≤ A := by
    apply le_trans _ hA
    exact abs_le.mpr ⟨by linarith [(hb x).1,(hb (x-z)).2],
      by linarith [(hb x).2,(hb (x-z)).1]⟩
  have ht := commutator_scale ha hu hδ hf h1 x hA' zero_le_one hnear hfar
    (fun _ => le_of_eq (abs_of_pos zero_lt_one))
  rwa [heq, norm_neg, mul_one] at ht

/-- Only the plateau, evenness and range matter in the innermost ball. -/
theorem radial_inside (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ} {f : Field}, 0 < δ → SmoothPeriodic f →
      (∀ y, f y ∈ Icc 0 1) → (∀ y, f (-y) = f y) →
      (∀ y, radius y ≤ δ/2 → f y = 1) →
      ∀ x, radius x ≤ δ/8 → ‖Synthesis.velocity α f x‖ ≤ C * δ^(-α) * radius x := by
  obtain ⟨C, hC, hc⟩ := plateau_scaled ha hu 1
  refine ⟨C * (1/2 : ℝ)^(-α), by positivity, ?_⟩
  intro δ f hδ hf hb he hp x hx
  let v := Synthesis.velocity α f
  have hv : v 0 = 0 := by
    have h : v 0 = -v 0 := by simpa only [neg_zero] using velocity_odd ha hu hf he 0
    have he' : (2 : ℝ) • v 0 = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp he').resolve_left (by norm_num)
  have hh : 0 < δ/2 := by positivity
  have hr (y : Point) : |f y| ≤ (δ/2)^(-α) * (δ/2)^α := by
    rw [← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero, abs_of_nonneg (hb y).1]
    exact (hb y).2
  have hlocal (y) (hy : y ∈ closedBall (0 : Point) (δ/8)) (z) (hz : radius (z-y) ≤ δ/2/4) :
      f z = f y := by
    rw [mem_closedBall_zero_iff] at hy
    rw [hp z (by linarith only [radius_le_twice z, norm_le_radius (z-y),
        norm_sub_norm_le z y, hy, hz]), hp y (by linarith only [radius_le_twice y,hy,hδ])]
  have hcomp (i : Bool) : Differentiable ℝ (fun z => component i (v z)) := by
    have h := (Synthesis.velocity_smooth hu.le hf).differentiable (by simp)
    cases i
    · exact h.fst
    · exact h.snd
  have hbound (i : Bool) :
      |component i (v x)| ≤ C * (1/2 : ℝ)^(-α) * δ^(-α) * radius x := by
    have hd (y) (hy : y ∈ closedBall (0 : Point) (δ/8)) :
        ‖fderiv ℝ (fun z => component i (v z)) y‖ ≤ C * (δ/2)^(-α) := by
      have hd := hc _ hh f hf _ hr y (hlocal y hy) i
      rw [Nat.cast_one, sub_self, Real.rpow_zero, one_mul, norm_iteratedFDeriv_one] at hd
      exact hd
    have hx' : x ∈ closedBall (0 : Point) (δ/8) :=
      mem_closedBall_zero_iff.mpr ((norm_le_radius x).trans hx)
    have hh' := (convex_closedBall (0 : Point) (δ/8)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hcomp i z) hd (mem_closedBall_self (by positivity)) hx'
    rw [hv, show component i 0 = 0 by cases i <;> rfl, sub_zero, sub_zero,
      Real.norm_eq_abs, show δ/2 = (1/2)*δ by ring, Real.mul_rpow (by norm_num) hδ.le,
      ← mul_assoc] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left (norm_le_radius x) (by positivity))
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (hbound false) (hbound true)

/-- The inner range can be as small as a fixed multiple of the width
when the scaled derivative is uniformly bounded globally. -/
theorem radial (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ A : ℝ} {f : Field}, 0 < δ → 1 ≤ A → SmoothPeriodic f →
      (∀ y, f y ∈ Icc 0 1) → (∀ y, f (-y) = f y) →
      (∀ y, radius y ≤ δ/2 → f y = 1) →
      (∀ y, δ * ‖fderiv ℝ f y‖ ≤ A * (1 + radius y / δ)) →
      ∀ x, ‖Synthesis.velocity α f x‖ ≤ C * A * δ^(-α) * radius x := by
  obtain ⟨C,hC,hc⟩ := radial_inside ha hu
  let K := 32 * (6 / (α * (α-1)))
  have hα := zero_lt_one.trans ha
  have hα' := sub_pos.mpr ha
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max C K,hC.trans_le (le_max_left _ _),?_⟩
  intro δ A f hδ hA hf hb he hp hd x
  have hA' := zero_lt_one.trans_le hA
  have hx' := radius_nonneg x
  by_cases hx : radius x ≤ δ/8
  · refine (hc hδ hf hb he hp x hx).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_mul_of_one_le_right (hC.trans_le (le_max_left _ _)).le hA))
      (by positivity)) hx'
  have hlow : 1/8 ≤ radius x / δ := (le_div_iff₀ hδ).mpr (by linarith)
  let U := 32 * A * (radius x / δ)
  have hU : 1 ≤ U := by
    unfold U
    exact le_trans (by norm_num : (1:ℝ) ≤ 32 * 1 * (1/8))
      (mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hlow
        (by norm_num) (by positivity))
  have hloc (y : Point) (hy : ‖y-x‖ ≤ δ) : δ * ‖fderiv ℝ f y‖ ≤ U := by
    have hlo : radius y / δ ≤ 2 + 2 * (radius x / δ) := by
      rw [div_le_iff₀ hδ, add_mul, mul_assoc, div_mul_cancel₀ _ hδ.ne']
      linarith only [radius_le_twice y, norm_sub_norm_le y x, norm_le_radius x, hy]
    refine (hd y).trans ((mul_le_mul_of_nonneg_left
      (by linarith only [hlo, hlow] : 1 + radius y / δ ≤ 32 * (radius x / δ)) hA'.le).trans_eq ?_)
    unfold U
    ring
  refine (local_velocity ha hu hδ hf hb hU x hloc).trans ?_
  calc
    _ = K * A * δ^(-α) * radius x := by
      unfold K U
      rw [show 1-α = -α+1 by ring, Real.rpow_add_one hδ.ne']
      field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hA'.le) (by positivity)) hx'

theorem graded_of_inner (hδ : 0 < δ) (hA : 1 ≤ A) (hU : 0 ≤ U)
    (hloc : ∀ y, radius y ≤ U * δ → δ * ‖fderiv ℝ f y‖ ≤ A)
    (hglobal : ∀ y, δ * ‖fderiv ℝ f y‖ ≤ U) (y : Point) :
    δ * ‖fderiv ℝ f y‖ ≤ A * (1 + radius y / δ) := by
  by_cases hy : radius y ≤ U * δ
  · have hh := div_nonneg (radius_nonneg y) hδ.le
    exact (hloc y hy).trans (le_mul_of_one_le_right (zero_le_one.trans hA) (by linarith))
  · have hh := (le_div_iff₀ hδ).mpr (le_of_not_ge hy)
    exact (hglobal y).trans ((by linarith : U ≤ 1 + radius y / δ).trans
      (le_mul_of_one_le_left (by linarith) hA))

end GsqgSingular.Causal.Observed
