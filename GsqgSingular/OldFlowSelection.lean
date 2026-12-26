/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowExterior
public import GsqgSingular.OldFlowApplication

@[expose] public section

/-!
# Measurable convex selections are automatically integrable

For a fixed trial and time prefix the two physical velocities have
bounded gradients. The size of this bound is used only for existence
of the propagator and never enters the stretching comparison.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open TrialWidths (TailBound younger_bound)
open TrialYoung (younger younger_even)
open Causal.Observed (cutoff cutoff_pos speed speed_solenoidal speed_regular)
open OldField (Solenoidal rowVelocity)
open PV.Convolution (exteriorVelocity)
set_option maxRecDepth 4096

variable {α b first B c C c' C' S : ℝ} {ha : 1 < α} {hu : α < 2}
    {i n : ℕ} {W : ℕ → Schauder.Window} {z : Trials W α b first c C}
    {y : ℕ → Stage b} {P : ℝ → Set Point} {A : ℝ → Mat}

theorem Selected.bounded {D : ℝ → Set Mat} {a b C : ℝ} (h : Selected D a b A)
    (hb : ∀ t ∈ Icc a b, ∀ M ∈ D t, ‖M‖ ≤ C) :
    ∀ᵐ t, t ∈ Icc a b → ‖A t‖ ≤ C := by
  filter_upwards [h] with t ht
  intro htime
  have ht' : D t ⊆ Metric.closedBall (0:Mat) C :=
    fun M hM => mem_closedBall_zero_iff.mpr (hb t htime M hM)
  exact mem_closedBall_zero_iff.mp
    (hull_subset (convex_closedBall _ _) Metric.isClosed_closedBall ht' (ht htime))

theorem row_gradients (hp : FiniteHistory.physical ha hu n B z S) (hs : S ≤ T b)
    (hf : 0 < first) (hg : LayerScale.Growth b c' C' n (lengths y)) (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) (hi : i ≤ n) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 S, ∀ U : Velocity,
      U = rowVelocity ha hu B n z y i ∨ U = speed ha hu.le B (T_pos b) n z i →
      ∀ x, ‖fderiv ℝ (U t) x‖ ≤ K := by
  let V := speed ha hu.le B (T_pos b) n z i
  have hV := speed_regular hp hs i
  obtain ⟨K,hK⟩ := TorusFlow.compact_bound (v := fun r => fderiv ℝ (V r)) hV.derivative
    (fun r hr => Quotient.periodic_fderiv (hV.periodic r hr))
  obtain ⟨A,hA,hjet⟩ := OldField.far_gevrey ha hu
  let d := cutoff α b i
  have hd : 0 < d := cutoff_pos _ _ _
  let E := A^2 * (8*H b (i+1)) * d^(-α)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg
    (by norm_num) (H_pos _ _).le)) (Real.rpow_pos_of_pos hd _).le
  refine ⟨K+E,?_⟩
  intro t ht U hU x
  have ht' := Icc_subset_Icc_right hs ht
  rcases hU with rfl|rfl
  · have hδ := TrialWidths.positive hg hf (Nat.succ_le_succ hi) ht'
    have hν := younger_bound (B := B) ha hu.le hf hg hm he hi ⟨t,ht'⟩
    have hcm := younger_measurable ha hu B n z i ht'
    have ho := OldField.solenoidal_exterior ha (mul_pos hδ hd) ((y i).F.unit t ht')
      hcm hν (younger_even ha hu.le B n z i ⟨t,ht'⟩)
    have hj := hjet hδ hd ((y i).F.unit t ht') hcm hν 1 x
    rw [norm_iteratedFDeriv_one,Nat.cast_one,sub_self,Real.rpow_zero,one_mul,
      show (1:ℝ)-α-1 = -α by ring,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] at hj
    rw [rowVelocity,fderiv_add (hV.differentiable t ht x)
      (ho.smooth.differentiable (by simp) x)]
    exact (norm_add_le _ _).trans (add_le_add (hK _ ht x) hj)
  · exact (hK _ ht x).trans (le_add_of_nonneg_right hE)

theorem trial_propagator (hp : FiniteHistory.physical ha hu n B z S) (hs : S ≤ T b)
    (hf : 0 < first) (hg : LayerScale.Growth b c' C' n (lengths y)) (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n)
    (h : CommonGrowth (samples (rowVelocity ha hu B n z y i)
      (speed ha hu.le B (T_pos b) n z i) P) (y i).F.g 0 S (Q b (i+1)^5))
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 S)))
    (hsel : Selected (samples (rowVelocity ha hu B n z y i)
      (speed ha hu.le B (T_pos b) n z i) P) 0 S A) :
    ∃ Φ, Fundamental A 0 S Φ ∧ ∀ u ∈ Icc 0 S, ∀ v ∈ Icc u S,
      opE (Φ u v) = opE (Φ v u) ∧ opE (Φ u v) ≤ Q b (i+1)^5 * ((y i).F.g v / (y i).F.g u) := by
  obtain ⟨K,hK⟩ := row_gradients hp hs hf hg hm he hi
  have hbound := hsel.bounded (C := K) (fun t ht =>
    samples_forall fun U hU x _ => hK t ht U hU x)
  refine h.measurable hp.2.positive.le hA hbound hsel ?_
    (fun _ ht => (y i).F.positive _ (Icc_subset_Icc_right hs ht))
    (pow_nonneg (Q_pos _ _).le _)
  intro t ht
  have ht' := Icc_subset_Icc_right hs ht
  apply samples_forall
  rintro U (rfl|rfl) x _
  · exact (row_solenoidal ha hu B hf hg hm he hi ht').trace x
  · exact (speed_solenoidal ha hu B (T_pos b) n z i ht').trace x

end GsqgSingular.OldFlow
end
