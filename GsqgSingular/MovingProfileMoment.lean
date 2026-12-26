/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPlaneWave

@[expose] public section

/-!
# One uniform moment

The estimate for the first spatial derivative is uniform in the outer
cutoff. Its first moment is finite precisely on the side α > 1 used here.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV OldField
open PV.Convolution (correction correction_derivative correction_derivative_zero)

variable {α d : ℝ}

def tail (α : ℝ) : Field :=
  (exterior (small/4)).indicator (fun y => radius y ^ (-1-α))

theorem tail_nonneg (α : ℝ) (z : Point) : 0 ≤ tail α z :=
  indicator_nonneg (fun y _ => Real.rpow_nonneg (radius_nonneg y) _) _

theorem tail_integrable (ha : 1 < α) : Integrable (tail α) :=
  (far_integrable ha (by norm_num [small] : 0 < small/4)).integrable_indicator
    (exterior_measurable _)

theorem tail_integral (ha : 1 < α) (x : Point) :
    (∫ y, tail α (x-y)) = farMass α (small/4) := by
  rw [show (∫ y, tail α (x-y)) = ∫ z, tail α z from (reflect_preserving x).integral_comp' _]
  unfold tail
  rw [integral_indicator (exterior_measurable _),far_integral ha (by norm_num [small])]

theorem corr_moment (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ d, small ≤ d → ∀ i z,
      ‖correction α 1 d identityMap i z‖ +
        (1+radius z)*‖fderiv ℝ (correction α 1 d identityMap i) z‖ ≤ C * tail α z := by
  obtain ⟨B,hB,h₀⟩ := correction_derivative ha 0
  obtain ⟨C,hC,h₁⟩ := correction_derivative ha 1
  refine ⟨B + 129*C,by positivity,fun d hd i z => ?_⟩
  have hd' := small_pos.trans_le hd
  rw [← norm_iteratedFDeriv_one,← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
  by_cases hz : z ∈ exterior (small/4)
  · rw [tail,indicator_of_mem hz]
    have hr : 0 < radius z := lt_trans (by norm_num [small] : 0 < small/4) hz
    have hh₀ := h₀ d hd' _ identity_radius i z hr
    have hh₁ := h₁ d hd' _ identity_radius i z hr
    rw [add_mul B (129*C)]
    refine add_le_add (by simpa only [Nat.cast_zero,add_zero] using hh₀) ?_
    have hr' : 1 + radius z ≤ 129 * radius z := by
      have ht : small/4 < radius z := hz
      norm_num [small] at ht
      linarith
    refine (mul_le_mul hr' hh₁ (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show (129:ℝ) * radius z * (C * radius z ^ (-1 - (α + ((1:ℕ):ℝ)))) =
      129*C * (radius z ^ (-1 - (α + ((1:ℕ):ℝ))) * radius z) by ring,
      ← Real.rpow_add_one hr.ne',show (-1:ℝ)-(α+((1:ℕ):ℝ))+1 = -1-α by push_cast; ring]
  · have hr : radius z < d/2 := by
      have hu := le_of_not_gt (show ¬ small/4 < radius z from hz)
      linarith [small_pos]
    rw [tail,indicator_of_notMem hz,correction_derivative_zero α hd' identity_radius i 0 hr,
      correction_derivative_zero α hd' identity_radius i 1 hr,norm_zero,norm_zero,
      mul_zero,add_zero,mul_zero]

end GsqgSingular.MovingProfile
end
