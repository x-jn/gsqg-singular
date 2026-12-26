/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphPrimitive

@[expose] public section

/-!
# Integration with decreasing radius and increasing allowance

The same weight is used at the observation time in every summand of
the vertical norm. Pulling it inside the integral costs no factor
depending on the order or the number of modes.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 530000
open Set MeasureTheory Real
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open WeightedStep (extend extend_on extend_continuousOn)

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {K k : ℝ} {G : Grid} (P : Moving)

theorem timeInt_A (v : C(P.Time,Jet E m)) (k : ℝ) (t : P.Time) :
    A 1 k (P.timeInt v t) ≤ ∫ s in P.a..t.val, A 1 k (extend v s) := by
  have hc := (extend_continuousOn v).mono (show Icc P.a t.val ⊆ Icc P.a 0 from
    Icc_subset_Icc_right t.property.2)
  let p := fun j => (1+|k|)^(m-j)
  let g := fun (j : ℕ) (s : ℝ) => p j * ‖component E m j (extend v s)‖
  have hi (j : ℕ) (_ : j ∈ Finset.range (m+1)) : IntervalIntegrable (g j) volume P.a t.val :=
    (continuousOn_const.mul ((component E m j).continuous.comp_continuousOn hc).norm
      ).intervalIntegrable_of_Icc t.property.1
  simp_rw [A_components]
  change _ ≤ ∫ s in P.a..t.val, ∑ j ∈ Finset.range (m+1), g j s
  rw [intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [timeInt,← (component E m j).intervalIntegral_comp_comm
    (hc.intervalIntegrable_of_Icc t.property.1)]
  change _ ≤ ∫ s in P.a..t.val, p j * ‖component E m j (extend v s)‖
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm t.property.1)
    (by positivity)

def factorAt (K k : ℝ) (s : ℝ) :=
  Real.exp (P.radius s * height (ENNReal.ofReal K) k) / P.allowance s

theorem factorAt_pos (K k s : ℝ) : 0 < P.factorAt K k s :=
  div_pos (exp_pos _) (P.allowance_pos s)

theorem factorAt_mono (K k : ℝ) : Antitone (P.factorAt K k) :=
  fun _ _ h => div_le_div₀ (exp_pos _).le
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (P.radius_mono h) (height_nonneg ..)))
    (P.allowance_pos _) (P.allowance_mono h)

theorem timeInt_work (K k : ℝ) (v : C(P.Time,Jet E m)) (t : P.Time) :
    P.factorAt K k t * A 1 k (P.timeInt v t) ≤ P.Q^2 * weight P.W (ENNReal.ofReal K) k v := by
  apply le_trans (mul_le_mul_of_nonneg_left (P.timeInt_A v k t) (P.factorAt_pos K k t).le)
  rw [← intervalIntegral.integral_const_mul]
  apply le_trans (Real.le_norm_self _)
  have hi : |t.val-P.a| ≤ P.Q^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]
    linarith only [P.start,t.property.2]
  rw [mul_comm (P.Q^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (weight_nonneg ..))
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  rw [uIoc_of_le t.property.1] at hs
  have hs' : s ∈ Icc P.a 0 := ⟨hs.1.le,hs.2.trans t.property.2⟩
  rw [Real.norm_of_nonneg (mul_nonneg (P.factorAt_pos ..).le (A_nonneg zero_le_one _ _)),
    extend_on _ hs']
  exact (mul_le_mul_of_nonneg_right (P.factorAt_mono K k hs.2) (A_nonneg zero_le_one _ _)).trans
    (P.work_le K k v ⟨s,hs'⟩)

theorem weight_deriv {u v : C(P.Time,Jet E m)} (h : P.TimeDeriv u v) (K k : ℝ) :
    weight P.W (ENNReal.ofReal K) k u ≤ P.work K k u P.left +
      P.Q^2 * weight P.W (ENNReal.ofReal K) k v := by
  apply P.weight_le (add_nonneg (P.work_nonneg ..) (mul_nonneg (sq_nonneg _) (weight_nonneg ..)))
  intro t
  change P.factorAt K k t * A 1 k (u t) ≤ _
  have he : u t = u P.left + P.timeInt v t := by rw [P.increment h t,add_sub_cancel]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (A_add zero_le_one _ _ _) (P.factorAt_pos ..).le).trans ?_
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (P.factorAt_mono K k t.property.1) (A_nonneg zero_le_one _ _))
    (P.timeInt_work K k v t)

theorem of_deriv (v : P.Paths G K E m) (u : ℤ → C(P.Time,Jet E m))
    (h : ∀ j, P.TimeDeriv (u j) (coeff v j))
    (hi : Summable (fun j => P.work K (G.freq j) (u j) P.left)) :
    ∃ U : P.Paths G K E m, coeff U = u ∧
      ‖U‖ ≤ (∑' j, P.work K (G.freq j) (u j) P.left) + P.Q^2 * ‖v‖ := by
  have hb := hi.hasSum.add ((hasSum_weight v).mul_left (P.Q^2))
  have hf : Capped.Finite G (ENNReal.ofReal K) P.W u :=
    Summable.of_nonneg_of_le (fun _ => weight_nonneg ..)
      (fun j => P.weight_deriv (h j) _ _) hb.summable
  refine ⟨hf.toSpace,hf.coefficient,?_⟩
  rw [hf.norm]
  exact hasSum_le (fun j => P.weight_deriv (h j) _ _) (show
    Summable (fun j => weight P.W (ENNReal.ofReal K) (G.freq j) (u j)) from hf).hasSum hb

theorem primitive_selection (hK : 0 ≤ K) (X D : P.Paths G K E m)
    (hz : ∀ j ∉ active G K, coeff X j = 0)
    (hd : ∀ j, G.freq j ≠ 0 →
      P.TimeDeriv (coeff X j) (symbol (G.freq j) • coeff D j))
    (hi : Summable (fun j => P.work K (G.freq j)
      (P.primitive (G.freq j) (coeff X j) (coeff D j)) P.left)) :
    ∃ U : P.Paths G K E m,
      (∀ j, coeff U j = P.primitive (G.freq j) (coeff X j) (coeff D j)) ∧
      (∀ j ∉ band G K, coeff U j = 0) ∧
      (∀ j, symbol (G.freq j) • coeff U j = coeff X j) ∧
      (∀ j, P.TimeDeriv (coeff U j) (coeff D j)) ∧
      ‖U‖ ≤ (∑' j, P.work K (G.freq j) (coeff U j) P.left) + P.Q^2 * ‖D‖ := by
  obtain ⟨U,he,hb⟩ := P.of_deriv D _ (fun j => P.primitive_deriv (hd j)) hi
  refine ⟨U,fun j => congrFun he j,?_,?_,?_,?_⟩
  · intro j hj
    have hk : G.freq j ≠ 0 := by
      intro hk
      apply hj
      change |G.freq j| ≤ K
      rw [hk,abs_zero]
      exact hK
    rw [he]
    exact P.primitive_of_off hk (hz j (fun hm => hj hm.2))
  · intro j
    rw [he]
    exact P.primitive_dx _ _ (fun hk => hz j (fun hm => freq_ne G hm.1 hk))
  · intro j
    rw [he]
    exact P.primitive_deriv (hd j)
  rw [he]
  exact hb

end GsqgSingular.LateGraph.Moving
