module

public import GsqgSingular.PropagatorSourceRestriction

@[expose] public section

/-! # Constant extension of capped sources

The comparisons in this file are for continuity at a fixed cap.
The extension may go into an earlier time with larger radius. We pay
the full capped exponential once, uniformly over the two start times.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet
open WeightedStep (extend extend_continuousOn)
open Capped (Grid)
open scoped Topology

variable {ε α K L P f Q S h D a s u k : ℝ} {φ : ℝ → ℝ} {M b c : ℕ}
    {w : StripProfile α ε φ} {G : Grid}
    {F : ℤ → C(Icc s 0,Jet (domain ε) M)}

theorem weight_upper (H : DiscardScale L P f Q S h s D) (hK : 0 ≤ K)
    (N : C(Icc s 0,Jet (domain ε) M)) {R : ℝ}
    (hR : 0 ≤ R) (hb : ∀ t, A 1 k (N t) ≤ R) :
    Capped.weight H.weights (ENNReal.ofReal K) k N ≤ Real.exp (baseRadius f P*K)*R := by
  have hf := H.frequency
  have hp := zero_lt_one.trans_le H.divisor
  have hQ := zero_lt_one.trans_le (one_le_two.trans H.scale)
  refine (Capped.atFreq H.weights (ENNReal.ofReal K) k).envelope_le k N
    (mul_nonneg (Real.exp_pos _).le hR) ?_
  intro t
  rw [Capped.factor_eq,Capped.height_finite hK]
  change Real.exp (movingRadius f P Q S t * min |k| K) / 1 * A 1 k (N t) ≤ _
  rw [div_one]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hb t) (A_nonneg zero_le_one _ _) (Real.exp_pos _).le
  exact mul_le_mul (movingRadius_bounds hf hp hQ H.duration (H.start.1.trans H.start.2)
    (Icc_subset_Icc_left H.start.1 t.property)).2 (min_le_right _ _)
    (le_min (abs_nonneg _) hK) (by unfold baseRadius; positivity)

theorem weight_upper_norm (H : DiscardScale L P f Q S h s D) (hK : 0 ≤ K)
    (k : ℝ) (N : C(Icc s 0,Jet (domain ε) M)) :
    Capped.weight H.weights (ENNReal.ofReal K) k N ≤
      Real.exp (baseRadius f P*K) * ((1+|k|)^M * ‖N‖) := by
  refine weight_upper H hK N (by positivity) ?_
  intro t
  have hx := A_le zero_le_one k (N t)
  rw [Horizontal.P,one_mul] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (N.norm_coe_le_norm t) (by positivity))

theorem weight_align (H : DiscardScale L P f Q S h s D) (H' : DiscardScale L P f Q S h u D)
    (hK : 0 ≤ K) (k : ℝ) (N : C(Icc s 0,Jet (domain ε) M)) :
    Capped.weight H'.weights (ENNReal.ofReal K) k (align u N) ≤
      Real.exp (baseRadius f P*K) * Capped.weight H.weights (ENNReal.ofReal K) k N := by
  refine weight_upper H' hK _ (Capped.weight_nonneg _ _ _ _) ?_
  intro t
  have ht : max s t.val ∈ Icc s 0 := ⟨le_max_left _ _,max_le
    (H.start.2.trans (neg_nonpos.mpr H.duration.le)) t.property.2⟩
  have hr : 0 ≤ movingRadius f P Q S (max s t.val) := H.weights.ρ_nonneg ⟨_,ht⟩
  have he := Real.one_le_exp (mul_nonneg hr (le_min (abs_nonneg k) hK))
  exact (le_mul_of_one_le_left (A_nonneg zero_le_one k (align u N t)) he).trans
    (weight_point H hK N ht)

theorem sourceNorm_align (H : DiscardScale L P f Q S h s D) (H' : DiscardScale L P f Q S h u D)
    (hK : 0 ≤ K) (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) :
    (sourcePrices w K L P f Q S h D b c G (fun j => align u (F j))).Nonempty ∧
    sourceNorm w K L P f Q S h D b c G (fun j => align u (F j)) ≤
      sourceCost M L P S h D * (Real.exp (baseRadius f P*K) *
        (Q^(discardPower α M b c) * sourceNorm w K L P f Q S h D b c G F)) := by
  obtain ⟨hu,hb⟩ := sourceNorm_finite H hK hF
  unfold Capped.Finite at hu
  have hm := hu.mul_left (Real.exp (baseRadius f P*K))
  have he (j : ℤ) := weight_align H H' hK (G.freq j) (F j)
  have hi := Summable.of_nonneg_of_le (fun j => Capped.weight_nonneg H'.weights
    (ENNReal.ofReal K) (G.freq j) (align u (F j))) he hm
  have hi' : Capped.Finite G (ENNReal.ofReal K) H'.weights (fun j => align u (F j)) := hi
  obtain ⟨h₁,h₂⟩ := finite_source w H' hK b c hi'
  refine ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left ?_ (sourceCost_nonneg H' M))⟩
  rw [hi'.norm]
  refine (hi.tsum_le_tsum he hm).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

variable {I : Type*} {p : Filter I} {u' : I → ℝ}
    {F' : ∀ i, ℤ → C(Icc (u' i) 0,Jet (domain ε) M)}

theorem sourceNorm_align_zero (H : DiscardScale L P f Q S h a D)
    (H' : ∀ i, DiscardScale L P f Q S h (u' i) D) (hK : 0 ≤ K)
    (hF : ∀ i, (sourcePrices w K L P f Q S h D b c G (F' i)).Nonempty)
    (hl : Tendsto (fun i => sourceNorm w K L P f Q S h D b c G (F' i)) p (𝓝 0)) :
    (∀ i, (sourcePrices w K L P f Q S h D b c G (fun j => align a (F' i j))).Nonempty) ∧
    Tendsto (fun i => sourceNorm w K L P f Q S h D b c G
      (fun j => align a (F' i j))) p (𝓝 0) := by
  have he (i : I) := sourceNorm_align (H' i) H hK (hF i)
  have hm := ((hl.const_mul (Q^(discardPower α M b c))).const_mul
    (Real.exp (baseRadius f P*K))).const_mul (sourceCost M L P S h D)
  simp only [mul_zero] at hm
  exact ⟨fun i => (he i).1,squeeze_zero (fun i => sourceNorm_nonneg H (he i).1)
    (fun i => (he i).2) hm⟩

end GsqgSingular.Propagator
