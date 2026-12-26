module

public import GsqgSingular.PropagatorSourceNorm
public import GsqgSingular.PropagatorZeroSource

@[expose] public section

/-! # Source convergence at each mode, including changes of the start time

The comparison constant Qᵈ is independent of the start, lattice,
frequency and cap. The zero-extension statement uses a comparison
of the reference path on the varying interval. Its missing time
segment is paid for by the difference of the two start times.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet
open Capped (Grid)
open WeightedStep (price extend)
open scoped Topology

variable {ε α L K P Q S f h s D : ℝ} {φ : ℝ → ℝ} {b c M : ℕ}
    {w : StripProfile α ε φ} {G : Grid}
    {F : ℤ → C(Icc s 0,Jet (domain ε) M)}

theorem weight_majorizes (H : DiscardScale L P f Q S h s D) (K k : ℝ)
    (N : C(Icc s 0,Jet (domain ε) M)) :
    ‖N‖ ≤ Capped.weight H.weights (ENNReal.ofReal K) k N := by
  apply (ContinuousMap.norm_le _ (Capped.weight_nonneg _ _ _ _)).mpr
  intro t
  have h₁ := (Capped.atFreq H.weights (ENNReal.ofReal K) k).le_envelope k N t
  rw [Capped.factor_eq] at h₁
  change Real.exp (H.weights.ρ t * Capped.height (ENNReal.ofReal K) k) / 1 *
    A 1 k (N t) ≤ _ at h₁
  rw [div_one] at h₁
  exact (norm_le_A zero_le_one k (N t)).trans ((le_mul_of_one_le_left
    (A_nonneg zero_le_one k (N t)) (Real.one_le_exp
      (mul_nonneg (H.weights.ρ_nonneg t) (Capped.height_nonneg _ _)))).trans h₁)

theorem sourceNorm_finite (H : DiscardScale L P f Q S h s D) (hK : 0 ≤ K)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) :
    Capped.Finite G (ENNReal.ofReal K) H.weights F ∧
    (∑' j, Capped.weight H.weights (ENNReal.ofReal K) (G.freq j) (F j)) ≤
      Q^(discardPower α M b c) * sourceNorm w K L P f Q S h D b c G F := by
  obtain ⟨a,u,J,h,_,hs,he⟩ := sourceNorm_least H hF
  have hb (j : ℤ) := (h j).weight H hK
  have hm := hs.mul_left (Q^(discardPower α M b c))
  have hu := Summable.of_nonneg_of_le
    (fun j => Capped.weight_nonneg H.weights (ENNReal.ofReal K) (G.freq j) (F j)) hb hm
  exact ⟨hu,(hu.tsum_le_tsum hb hm).trans_eq (by rw [tsum_mul_left,he])⟩

theorem sourceNorm_mode (H : DiscardScale L P f Q S h s D) (hK : 0 ≤ K)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) (j : ℤ) :
    ‖F j‖ ≤ Q^(discardPower α M b c) * sourceNorm w K L P f Q S h D b c G F := by
  obtain ⟨hu,hb⟩ := sourceNorm_finite H hK hF
  unfold Capped.Finite at hu
  exact (weight_majorizes H _ (G.freq j) _).trans
    ((hu.le_tsum j (fun _ _ => Capped.weight_nonneg _ _ _ _)).trans hb)

theorem sourceNorm_nonneg (H : DiscardScale L P f Q S h s D)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) :
    0 ≤ sourceNorm w K L P f Q S h D b c G F := by
  obtain ⟨a,u,J,h,_,_,he⟩ := sourceNorm_least H hF
  rw [he]
  exact tsum_nonneg (fun j => (h j).price_nonneg (zero_lt_one.trans_le H.large)
    (zero_le_one.trans H.divisor) (zero_le_one.trans H.early))

variable {I : Type*} {p : Filter I} {s' : I → ℝ}
    {F' : ∀ i, ℤ → C(Icc (s' i) 0,Jet (domain ε) M)}

theorem sourceNorm_mode_tendsto (H : ∀ i, DiscardScale L P f Q S h (s' i) D) (hK : 0 ≤ K)
    (hF : ∀ i, (sourcePrices w K L P f Q S h D b c G (F' i)).Nonempty)
    (hl : Tendsto (fun i => sourceNorm w K L P f Q S h D b c G (F' i)) p (𝓝 0)) (j : ℤ) :
    Tendsto (fun i => ‖F' i j‖) p (𝓝 0) := by
  have hv := hl.const_mul (Q^(discardPower α M b c))
  rw [mul_zero] at hv
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => sourceNorm_mode (H i) hK (hF i) j) hv

theorem sourceNorm_zero_integral (H : ∀ i, DiscardScale L P f Q S h (s' i) D) (hK : 0 ≤ K)
    (hF : ∀ i, (sourcePrices w K L P f Q S h D b c G (F' i)).Nonempty)
    (hl : Tendsto (fun i => sourceNorm w K L P f Q S h D b c G (F' i)) p (𝓝 0)) (j : ℤ) :
    Tendsto (fun i => ∫ t in -(Q^2)..0, ‖extend (F' i j) t‖) p (𝓝 0) := by
  have ha := neg_nonpos.mpr (sq_nonneg Q)
  have hv := (sourceNorm_mode_tendsto H hK hF hl j).const_mul (0 - -(Q^2))
  rw [mul_zero] at hv
  refine squeeze_zero (fun _ => intervalIntegral.integral_nonneg ha (fun _ _ => norm_nonneg _))
    (fun i => ?_) hv
  have hi := (zeroExtend_integrable (F' i j)).norm
  have hb := intervalIntegral.integral_mono_on ha hi.intervalIntegrable
    (intervalIntegrable_const (c := ‖F' i j‖)) (fun t _ => extend_norm (F' i j) t)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hb

theorem sourceNorm_distance_tendsto (H : ∀ i, DiscardScale L P f Q S h (s' i) D) (hK : 0 ≤ K)
    (hu : Tendsto s' p (𝓝 s))
    (hF : ∀ i, (sourcePrices w K L P f Q S h D b c G
      (fun j => align (s' i) (F j) - F' i j)).Nonempty)
    (hl : Tendsto (fun i => sourceNorm w K L P f Q S h D b c G
      (fun j => align (s' i) (F j) - F' i j)) p (𝓝 0)) (j : ℤ) :
    Tendsto (fun i => ∫ t in -(Q^2)..0, ‖extend (F j) t - extend (F' i j) t‖) p (𝓝 0) :=
  zeroExtend_tendsto (neg_nonpos.mpr (sq_nonneg Q)) hu
    (sourceNorm_mode_tendsto H hK hF hl j)

end GsqgSingular.Propagator
