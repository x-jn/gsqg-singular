/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphInverse

@[expose] public section

/-!
# Subtraction of zero and nonzero primitive modes

At zero frequency the primitive is the time integral based at the
left endpoint. At every other frequency it is the Fourier primitive.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Set MeasureTheory Horizontal.VerticalJet
open LateGraph (Moving)
open WeightedStep (extend_sub extend_continuousOn)
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}

theorem primitive_mode_sub (P : Moving) (k : ℝ)
    (X Y D V : C(P.Time,Jet E m)) :
    P.primitive k (X-Y) (D-V) = P.primitive k X D - P.primitive k Y V := by
  by_cases hk : k = 0
  · simp only [Moving.primitive, ite_eq_left hk]
    refine ContinuousMap.ext fun t => ?_
    have hi : uIcc P.a t.val ⊆ Icc P.a 0 := uIcc_subset_Icc P.left.property t.property
    have hD := ((extend_continuousOn D).mono hi).intervalIntegrable (μ := volume)
    have hV := ((extend_continuousOn V).mono hi).intervalIntegrable (μ := volume)
    simp only [sub_apply,Moving.integralPath_apply,Moving.timeInt,
      extend_sub,Pi.sub_apply]
    exact intervalIntegral.integral_sub hD hV
  · simp only [Moving.primitive, ite_eq_right hk, smul_sub]

end GsqgSingular.PacketBudget
