module

public import GsqgSingular.PropagatorCappedSource

@[expose] public section

/-! # From essential bounds to the actual two closed windows

On the early window the allowance is constant. At the joining time
the late window uses the right-hand value of the jet allowance. The
early assertion requires a nondegenerate early interval.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open WeightedStep (extend extend_continuousOn)

theorem closed_comparison {a b : ℝ} {F W : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn F (Icc a b)) (hw : ContinuousOn W (Icc a b))
    (h : ∀ᵐ r ∂volume.restrict (Icc a b), F r ≤ W r) :
    ∀ r ∈ Icc a b, F r ≤ W r := by
  have hm : ContinuousOn (fun r => max (F r) (W r)) (Icc a b) := hf.sup hw
  have he : (fun r => max (F r) (W r)) =ᵐ[volume.restrict (Icc a b)] W :=
    h.mono fun _ hr => max_eq_right hr
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne he hm hw
  exact fun _ hr => (le_max_left _ _).trans (heq hr).le

theorem jetWeight_continuous_late (B η r₀ h S : ℝ) (j : ℕ) :
    ContinuousOn (jetWeight B η r₀ h S j) (Icc (-S) 0) := by
  have hc : ContinuousOn (fun t => B^(j+1)*amplitude r₀ h (-S) +
      (η⁻¹)^(j+1)*amplitude r₀ h t) (Icc (-S) 0) := by
    unfold amplitude
    fun_prop
  refine hc.congr ?_
  intro t ht
  rw [jetWeight,activeAmplitude,ite_eq_right (not_lt.mpr ht.1)]

private theorem exp_continuous (f P Q S k K : ℝ) :
    Continuous (fun t => Real.exp (movingRadius f P Q S t * min |k| K)) :=
  ((movingRadius_continuous f P Q S).mul continuous_const).rexp

variable {ε α L K P Q S f h g i k s : ℝ} {φ : ℝ → ℝ}
    {b c M : ℕ} {J : ℕ → ℝ} {w : StripProfile α ε φ}
    {N : C(Icc s 0,Jet (domain ε) M)}

theorem CappedSource.early_all (hN : CappedSource w K L P f Q S h b c k g i J N)
    (hs : s < -S) (hS : 0 < S) :
    ∀ t ∈ Icc s (-S), Real.exp (movingRadius f P Q S t*min |k| K) * A 1 k (extend N t) ≤
      Q^b * amplitude (1/L^78) h (-S) * i := by
  refine closed_bound hs ((exp_continuous f P Q S k K).continuousOn.mul
    ((total_jet_continuous N k).mono (Icc_subset_Icc_right (neg_nonpos.mpr hS.le)))) ?_
  filter_upwards [hN.2.1] with t ht
  rwa [total_jet_eq]

theorem CappedSource.energy_all (hN : CappedSource w K L P f Q S h b c k g i J N)
    (hs : s ≤ -S) (hS : 0 < S) :
    ∀ t ∈ Icc (-S) 0, Real.exp (movingRadius f P Q S t*min |k| K) * (1+|k|)^M *
      ‖w.embed M (extend N t)‖ ≤ 1/L^78 * amplitude (1/L^78) h t * g := by
  apply closed_comparison (neg_neg_of_pos hS)
  · exact (((exp_continuous f P Q S k K).continuousOn.mul continuousOn_const).mul
      ((w.embed M).continuous.comp_continuousOn
        ((extend_continuousOn N).mono (Icc_subset_Icc_left hs))).norm)
  · unfold amplitude
    fun_prop
  exact hN.2.2.1

theorem CappedSource.jet_all (hN : CappedSource w K L P f Q S h b c k g i J N)
    (hs : s ≤ -S) (hS : 0 < S) {j : ℕ} (hj : j ≤ M) :
    ∀ t ∈ Icc (-S) 0, Real.exp (movingRadius f P Q S t*min |k| K) *
      horizontal M k j * jetNorm (extend N) j t ≤
      1/L^78 * jetWeight (Q^c) (jetRatio α L) (1/L^78) h S j t * J j := by
  apply closed_comparison (neg_neg_of_pos hS)
  · exact (((exp_continuous f P Q S k K).continuousOn.mul continuousOn_const).mul
      ((component (domain ε) M j).continuous.comp_continuousOn
        ((extend_continuousOn N).mono (Icc_subset_Icc_left hs))).norm)
  · exact (continuousOn_const.mul
      (jetWeight_continuous_late (Q^c) (jetRatio α L) (1/L^78) h S j)).mul continuousOn_const
  exact hN.2.2.2 j hj

end GsqgSingular.Propagator
