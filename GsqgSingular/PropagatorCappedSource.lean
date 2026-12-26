module

public import GsqgSingular.PropagatorDiscardScale
public import GsqgSingular.PropagatorEmbedding
public import GsqgSingular.Horizontal.LatticeSelect
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-! # The unprojected source at a finite analytic cap

At a frequency above the cap, only the exponential loses the excess
frequency. The polynomial factors still use the full horizontal
frequency, including on the early time interval.
-/

noncomputable section
namespace GsqgSingular.Propagator

open MeasureTheory Set Filter Horizontal Horizontal.VerticalJet
open WeightedStep (price price_nonneg extend extend_on extend_continuousOn)

variable {ε α L K P Q S f h g i k s D : ℝ} {φ : ℝ → ℝ}
    {b c M : ℕ} {J : ℕ → ℝ}

def CappedSource (w : StripProfile α ε φ) (K L P f Q S h : ℝ)
    (b c : ℕ) (k g i : ℝ) (J : ℕ → ℝ) (N : C(Icc s 0,Jet (domain ε) M)) : Prop :=
  let ρ := movingRadius f P Q S
  let ω := Q^b * amplitude (1/L^78) h (-S)
  let W := jetWeight (Q^c) (jetRatio α L) (1/L^78) h S
  (0 ≤ g ∧ 0 ≤ i ∧ ∀ j ≤ M, 0 ≤ J j) ∧
  (∀ᵐ r ∂volume.restrict (Icc s (-S)), Real.exp (ρ r*min |k| K) *
    (∑ j ∈ Finset.range (M+1), horizontal M k j * jetNorm (extend N) j r) ≤ ω*i) ∧
  (∀ᵐ r ∂volume.restrict (Icc (-S) 0), Real.exp (ρ r*min |k| K) * (1+|k|)^M *
    ‖w.embed M (extend N r)‖ ≤ (1/L^78) * amplitude (1/L^78) h r * g) ∧
  (∀ j ≤ M, ∀ᵐ r ∂volume.restrict (Icc (-S) 0), Real.exp (ρ r*min |k| K) *
    horizontal M k j * jetNorm (extend N) j r ≤ 1/L^78 * W j r * J j)

theorem closed_bound {a b C : ℝ} {F : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn F (Icc a b))
    (h : ∀ᵐ r ∂volume.restrict (Icc a b), F r ≤ C) : ∀ r ∈ Icc a b, F r ≤ C := by
  have hm : ContinuousOn (fun r => max (F r) C) (Icc a b) := hf.sup continuousOn_const
  have he : (fun r => max (F r) C) =ᵐ[volume.restrict (Icc a b)] fun _ => C :=
    h.mono fun _ hr => max_eq_right hr
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne he hm continuousOn_const
  exact fun _ hr => (le_max_left _ _).trans (heq hr).le

theorem total_jet_eq {E : Set ℝ} [CompactSpace E] (N : ℝ → Jet E M) (k r : ℝ) :
    A 1 k (N r) = ∑ j ∈ Finset.range (M+1), horizontal M k j * jetNorm N j r := by
  rw [A,← Fin.sum_univ_eq_sum_range (fun j => horizontal M k j * jetNorm N j r)]
  exact Finset.sum_congr rfl (fun _ _ => by rw [horizontal,jetNorm,component_val,Horizontal.P,one_mul])

theorem total_jet_continuous {E : Set ℝ} [CompactSpace E] (N : C(Icc s 0,Jet E M)) (k : ℝ) :
    ContinuousOn (fun r => A 1 k (extend N r)) (Icc s 0) := by
  unfold A
  apply continuousOn_finsetSum
  intro j _
  exact continuousOn_const.mul (((coord E M j).continuous.comp_continuousOn
    (extend_continuousOn N)).norm)

variable {w : StripProfile α ε φ} {N : C(Icc s 0,Jet (domain ε) M)}

theorem CappedSource.price_nonneg (hN : CappedSource w K L P f Q S h b c k g i J N)
    (hL : 0 < L) (hP : 0 ≤ P) (hD : 0 ≤ D) : 0 ≤ price M L P D k g i J :=
  WeightedStep.price_nonneg hL hP hD hN.1.1 hN.1.2.1 hN.1.2.2

theorem CappedSource.total (hN : CappedSource w K L P f Q S h b c k g i J N)
    (hL : 1 ≤ L) (hQ : 2 ≤ Q) (hLQ : L ≤ Q) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hS : 0 < S) (hh : 0 ≤ h) (hs : s ≤ -S) :
    ∀ r ∈ Icc s 0, Real.exp (movingRadius f P Q S r*min |k| K) * A 1 k (extend N r) ≤
      Q^(discardPower α M b c) * price M L P D k g i J := by
  have hq := one_le_two.trans hQ
  have hq₀ := zero_lt_one.trans_le hq
  have hl := zero_lt_one.trans_le hL
  obtain ⟨⟨hg,hi,hj⟩,hI,_,hJ⟩ := hN
  obtain ⟨hp,hp'⟩ := price_parts hl (zero_le_one.trans hP) hD hg hi hj k
  have hb : ∀ᵐ r ∂volume.restrict (Icc (-S) 0), ∀ j ∈ Finset.range (M+1),
      Real.exp (movingRadius f P Q S r*min |k| K) * horizontal M k j * jetNorm (extend N) j r ≤
        1/L^78 * jetWeight (Q^c) (jetRatio α L) (1/L^78) h S j r * J j := by
    apply ae_all_iff.mpr
    intro j
    by_cases hm : j ∈ Finset.range (M+1)
    · exact (hJ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).mono fun _ hu _ => hu
    exact .of_forall fun _ hu => False.elim (hm hu)
  have hc := (movingRadius_continuous f P Q S).continuousOn
    (s := Icc s 0)
  apply closed_bound (hs.trans_lt (neg_neg_of_pos hS))
    ((hc.mul (continuousOn_const (c := min |k| K))).rexp.mul (total_jet_continuous N k))
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hI,
    (ae_restrict_iff' measurableSet_Icc).mp hb] with r h₁ h₂ hr
  change Real.exp (movingRadius f P Q S r*min |k| K) * A 1 k (extend N r) ≤ _
  rw [total_jet_eq]
  rcases le_total r (-S) with h₃ | h₃
  · exact (h₁ ⟨hr.1,h₃⟩).trans (mul_le_mul (discard_early hL hq hS.le hh α M b c)
      hp hi (pow_nonneg hq₀.le _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp' (pow_nonneg hq₀.le _))
  rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj'
  have hm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
  rw [← mul_assoc]
  exact (h₂ ⟨h₃,hr.2⟩ j hj').trans (mul_le_mul_of_nonneg_right
    (discard_late hL hQ hLQ hP hh ⟨h₃,hr.2⟩ hm α b c) (hj j hm))

end GsqgSingular.Propagator
