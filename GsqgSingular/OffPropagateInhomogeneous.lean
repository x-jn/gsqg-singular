/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagateDerivative
public import GsqgSingular.RateLogSharp

@[expose] public section

/-! # Two-sided energy control with an additive error -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.OffCenter

open SmoothLimit Galerkin UniformDecay

variable {E a : ℝ → ℝ} {t C D : ℝ} {α : ℝ} {f : Field}

/-- An additive error is integrated only once. No quotient by the
energy is taken, so the estimate includes zero initial energy. -/
theorem comparison_additive (ht : 0 ≤ t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hE : ContinuousOn E (Icc 0 t)) (ha : ContinuousOn a (Icc 0 t)) (ha₀ : ∀ s, 0 ≤ a s)
    (hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt E d s ∧ |d| ≤ C * E s + D * a s) :
    E 0 * Real.exp (-(t*C)) - D * (∫ s in (0:ℝ)..t, a s) ≤ E t ∧
    E t ≤ (E 0 + D * (∫ s in (0:ℝ)..t, a s)) * Real.exp (t*C) := by
  let A (s : ℝ) := ∫ r in (0:ℝ)..s, a r
  have hA₀ : A 0 = 0 := by simp [A]
  have hc : ContinuousOn A (Icc 0 t) := by
    have hi : IntegrableOn a (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact ha.integrableOn_Icc
    simpa only [A,uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval hi
  have hn (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 ≤ A s :=
    intervalIntegral.integral_nonneg hs.1.le (fun x _ => ha₀ x)
  have hm (s : ℝ) (hs : s ∈ Ioo 0 t) : A s ≤ A t :=
    intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2.le
      (Eventually.of_forall ha₀) (ha.intervalIntegrable_of_Icc ht)
  have hA (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt A (a s) s := by
    have h' := ha.mono (Ioo_subset_Icc_self (a := 0) (b := t))
    exact intervalIntegral.integral_hasDerivAt_right
      ((ha.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      (h'.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (ha.continuousAt (Icc_mem_nhds hs.1 hs.2))
  constructor
  · have hl := Lifetime.gronwall (E := fun s => -E s - D*A s) (g := fun _ => -C) ht
      (hE.neg.sub (continuousOn_const.mul hc)) continuousOn_const (fun s hs => by
        obtain ⟨d,he,hb⟩ := hd s hs
        refine ⟨_,he.neg.sub ((hA s hs).const_mul D),?_⟩
        linarith only [(neg_le_abs d).trans hb, mul_nonneg hC (mul_nonneg hD (hn s hs))])
    simp only [hA₀, mul_zero, sub_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_neg, neg_mul] at hl
    change E 0 * Real.exp (-(t*C)) - D * A t ≤ E t
    linarith only [hl]
  · have hu := Lifetime.gronwall (E := fun s => E s + D*(A t - A s)) (g := fun _ => C) ht
      (hE.add (continuousOn_const.mul (continuousOn_const.sub hc))) continuousOn_const (fun s hs => by
        obtain ⟨d,he,hb⟩ := hd s hs
        refine ⟨_,he.add (((hasDerivAt_const s (A t)).sub (hA s hs)).const_mul D),?_⟩
        linarith only [(le_abs_self d).trans hb,
          mul_nonneg hC (mul_nonneg hD (sub_nonneg.mpr (hm s hs)))])
    simpa only [hA₀, sub_self, mul_zero, add_zero, sub_zero, intervalIntegral.integral_const,
      smul_eq_mul] using hu

open RateExample

/-- Absorb the endpoint logarithm in one additional integer order.
The factor 2-α is retained, at the cost of this extra derivative. -/
theorem endpoint_rate (ha : 1 < α) (hu : α ≤ 2) (m : ℕ) (hf : SmoothPeriodic f) :
    |energyRate α m (fourier f)| ≤
      (2-α) * 4^m * hsEnergy (m+1) (fourier f) * (wiener α f).toReal := by
  have hb : (∑' k, weightedTerms (logWeight (4^m) 1) m f k) ≤
      4^m * hsEnergy (m+1) (fourier f) := by
    unfold hsEnergy
    rw [← tsum_mul_left]
    refine (summable_log (4^m) 1 m hf).tsum_le_tsum ?_
      ((Wiener.summable_hs hf (m+1)).mul_left (4^m))
    intro k
    have hlog : 1 + Real.log (1 + freq k ^ 2) ≤ 1 + freq k ^ 2 := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + freq k ^ 2)]
    have hs : hsWeight (m+1) k = (1 + freq k ^ 2) * hsWeight m k := by
      rw [hsWeight,hsWeight,pow_succ']
    simp only [weightedTerms,logWeight,Real.rpow_one,hs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog
      (mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))) (by positivity)
  refine (abs_log_rate ha hu m hf).trans
    ((mul_le_mul_of_nonneg_left hb (mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ (wiener α f).toReal from ENNReal.toReal_nonneg))).trans_eq ?_)
  ring

end GsqgSingular.OffCenter
