module

public import GsqgSingular.PropagatorVertical

@[expose] public section

/-! # Polynomial propagation of graph traces in ev:trace

Use the phase estimate in both directions from an arbitrary data time.
The supremum of the energy norm controls the low-order part, and the
same-order term is absorbed before increasing the jet index. The
result applies to the backward homogeneous normal without reversing
the coefficients or changing the absolute continuity convention.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Horizontal.VerticalJet Set MeasureTheory Filter
open scoped RealInnerProductSpace

variable {E : Set ℝ} [CompactSpace E] {M j : ℕ}
    {A : ℝ → Jet E M →L[ℝ] Jet E M} {X F D : ℝ → Jet E M} {x : Jet E M}
    {a b s t u C B I : ℝ}

private theorem jet_speed_sub (hX : Solves A F a b u x X) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hB : 0 ≤ B) (hD : IntervalIntegrable D volume a b) (y : E)
    (h : ∀ᵐ r ∂volume.restrict (Icc a b), ∃ ω : ℝ,
      jetSpeed j y (X r) (A r (X r) + F r) ω ≤ B + ‖D r‖) :
    |‖jetAt E M j y (X t)‖ - ‖jetAt E M j y (X s)‖| ≤ B * (b-a) + ∫ r in a..b, ‖D r‖ := by
  have aux (p q : ℝ) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≤ q) :
      |‖jetAt E M j y (X q)‖ - ‖jetAt E M j y (X p)‖| ≤ B * (b-a) + ∫ r in a..b, ‖D r‖ := by
    have hd : IntervalIntegrable (fun r => ‖D r‖) volume p q :=
      hD.norm.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hp) (Icc_subset_uIcc hq))
    have hi : IntervalIntegrable (fun r => B + ‖D r‖) volume p q :=
      intervalIntegrable_const.add hd
    have hle : (∫ r in p..q, B + ‖D r‖) ≤ B * (b-a) + ∫ r in a..b, ‖D r‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hd,
        intervalIntegral.integral_const,smul_eq_mul,mul_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub hq.2 hp.1) hB)
        (intervalIntegral.integral_mono_interval hp.1 hpq hq.2
          (Eventually.of_forall fun _ => norm_nonneg _) hD.norm)
    refine (phase_norm_sub (jetAt E M j y) hX hp ⟨hpq,hq.2⟩ hi ?_).trans hle
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hp.1 hq.2) h] with r hr
    obtain ⟨ω,hω⟩ := hr
    refine ⟨ω • (Complex.I * jetAt E M j y (X r)),?_,hω⟩
    rw [real_inner_smul_right]
    exact mul_eq_zero_of_right _ (real_inner_I_smul_self ℂ _)
  rcases le_total s t with hst | hts
  · exact aux s t hs ht hst
  rw [abs_sub_comm]
  exact aux t s ht hs hts

private theorem jet_on_window [Nonempty E] (hX : Solves A F a b u x X)
    (hu : u ∈ Icc a b) (hD : IntervalIntegrable D volume a b)
    (hi : jetNorm X j u + (∫ r in a..b, ‖D r‖) ≤ I) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsmall : C * (b-a) ≤ 1/2)
    (h : ∀ y : E, ∀ᵐ r ∂volume.restrict (Icc a b), ∃ ω : ℝ,
      jetSpeed j y (X r) (A r (X r) + F r) ω ≤ C * jetNorm X j r + B + ‖D r‖) :
    ∀ r ∈ Icc a b, jetNorm X j r ≤ 2 * (I + B * (b-a)) := by
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hu⟩
    (jetNorm_continuousOn hX.continuousOn j)
  obtain ⟨y,hy⟩ := (jetNorm_greatest X j v).1
  change ‖jetAt E M j y (X v)‖ = jetNorm X j v at hy
  have hd := jetNorm_nonneg X j v
  have hb := add_nonneg (mul_nonneg hC hd) hB
  have hm : ∀ᵐ r ∂volume.restrict (Icc a b), ∃ ω : ℝ,
      jetSpeed j y (X r) (A r (X r) + F r) ω ≤ C * jetNorm X j v + B + ‖D r‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,h y] with r hr hω
    obtain ⟨ω,hω⟩ := hω
    exact ⟨ω,hω.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hmax hr) hC) le_rfl) le_rfl)⟩
  have hvu := jet_speed_sub hX hu hv hb hD y hm
  rw [hy] at hvu
  have hi' : ‖jetAt E M j y (X u)‖ + (∫ r in a..b, ‖D r‖) ≤ I :=
    (add_le_add ((jetNorm_greatest X j u).2 (mem_range_self y)) le_rfl).trans hi
  intro r hr
  have hvu' := (le_abs_self _).trans hvu
  refine (hmax hr).trans ?_
  linarith only [hi',mul_le_mul_of_nonneg_right hsmall hd,hvu']

theorem jetNorm_sum (X : ℝ → Jet E M) (r : ℝ) :
    ∑ i ∈ Finset.range (M+1), jetNorm X i r = ‖X r‖ := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => jetNorm X i r),norm_eq_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [jetNorm,component_val])

/-- The time data may be at either endpoint, or anywhere in between.
I bounds the data and the lower-order energy and source contributions. -/
theorem jet_trace_integral [Nonempty E] (hX : Solves A F a b u x X)
    (hu : u ∈ Icc a b) (hD : IntervalIntegrable D volume a b)
    (hi : ‖x‖ + (∫ r in a..b, ‖D r‖) ≤ I) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsmall : C * (b-a) ≤ 1/2)
    (h : ∀ j ≤ M, ∀ y : E, ∀ᵐ r ∂volume.restrict (Icc a b), ∃ ω : ℝ,
      jetSpeed j y (X r) (A r (X r) + F r) ω ≤ C * jetNorm X j r +
        B * (I + ∑ i ∈ Finset.range j, jetNorm X i r) + ‖D r‖) :
    ∀ r ∈ Icc a b, ‖X r‖ ≤ (3 + 2*B*(b-a))^(M+1) * I := by
  have hI := (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg
    (hu.1.trans hu.2) (fun _ _ => norm_nonneg _))).trans hi
  have ht := sub_nonneg.mpr (hu.1.trans hu.2)
  have hbase : 1 ≤ 3 + 2*B*(b-a) := by
    linarith only [show 0 ≤ 2*B*(b-a) by positivity]
  have hsum (j : ℕ) : j ≤ M+1 → ∀ r ∈ Icc a b, I + ∑ i ∈ Finset.range j, jetNorm X i r ≤
      (3 + 2*B*(b-a))^j * I := by
    induction j with
    | zero => intro _ r _; simp
    | succ j ih =>
      intro hj r hr
      have hj' := Nat.le_of_succ_le_succ hj
      have hj'' := Nat.le_succ_of_le hj'
      let T := (3 + 2*B*(b-a))^j * I
      have hT : I ≤ T := le_mul_of_one_le_left hI (one_le_pow₀ hbase)
      have hi' : jetNorm X j u + (∫ r in a..b, ‖D r‖) ≤ I := by
        rw [jetNorm,hX.2.1]
        exact (add_le_add (norm_component_le E M j x) le_rfl).trans hi
      have hstep : jetNorm X j r ≤ 2 * (I + (B*T) * (b-a)) := by
        refine jet_on_window hX hu hD hi' (mul_nonneg hB (hI.trans hT)) hC hsmall ?_ r hr
        intro y
        filter_upwards [ae_restrict_mem measurableSet_Icc,h j hj' y] with v hv hw
        obtain ⟨ω,hω⟩ := hw
        exact ⟨ω,hω.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (ih hj'' v hv) hB)) le_rfl)⟩
      rw [Finset.sum_range_succ,← add_assoc,pow_succ']
      calc
        _ ≤ T + 2 * (I + (B*T) * (b-a)) := add_le_add (ih hj'' r hr) hstep
        _ ≤ (3 + 2*B*(b-a)) * T := by linarith only [hT]
        _ = _ := by unfold T; ring
  intro r hr
  have hr' := hsum (M+1) le_rfl r hr
  rw [jetNorm_sum] at hr'
  exact (le_add_of_nonneg_left hI).trans hr'

/-- The homogeneous version uses no separate L¹ contribution. -/
theorem jet_trace [Nonempty E] (hX : Solves A F a b u x X)
    (hu : u ∈ Icc a b) (hi : ‖x‖ ≤ I) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsmall : C * (b-a) ≤ 1/2)
    (h : ∀ j ≤ M, ∀ y : E, ∀ᵐ r ∂volume.restrict (Icc a b), ∃ ω : ℝ,
      jetSpeed j y (X r) (A r (X r) + F r) ω ≤ C * jetNorm X j r +
        B * (I + ∑ i ∈ Finset.range j, jetNorm X i r)) :
    ∀ r ∈ Icc a b, ‖X r‖ ≤ (3 + 2*B*(b-a))^(M+1) * I := by
  refine jet_trace_integral (I := I) (D := fun _ => (0 : Jet E M)) hX hu
    intervalIntegrable_const ?_ hB hC hsmall ?_
  · simp only [norm_zero,intervalIntegral.integral_zero,add_zero]
    exact hi
  · simp only [norm_zero,add_zero]
    exact h

end GsqgSingular.Propagator
