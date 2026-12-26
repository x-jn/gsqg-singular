module

public import GsqgSingular.PropagatorWeighted
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-! # Removal of the real multiplication phase in ev:jets

The evaluation map D can be a vertical jet at a single point. Only its
value space needs an inner product. At a zero of the jet the derivative
of its norm, where it exists, is zero by the minimum principle. This
avoids a positive lower bound for the jet or its norm.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : ℝ → E →L[ℝ] E} {F X : ℝ → E} {x : E} {a b u s t k m W M : ℝ}

/-- A velocity component perpendicular to the current value contributes
nothing to the rate of change of its norm. -/
theorem radial_deriv_le {f : ℝ → H} {v y : H} (hd : HasDerivAt f v t)
    (hy : ⟪f t,y⟫ = 0) : ‖deriv (fun r => ‖f r‖) t‖ ≤ ‖v - y‖ := by
  by_cases hz : f t = 0
  · have hm : IsLocalMin (fun r => ‖f r‖) t :=
      .of_forall fun r => by simp only [hz,norm_zero]; exact norm_nonneg _
    rw [hm.deriv_eq_zero,norm_zero]
    exact norm_nonneg _
  have hn := norm_pos_iff.mpr hz
  have h : HasDerivAt (fun r => ‖f r‖) (⟪f t,v⟫ / ‖f t‖) t := by
    simpa only [Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (two_ne_zero' ℝ)]
      using hd.norm_sq.sqrt (pow_ne_zero 2 hn.ne')
  have he : ⟪f t,v-y⟫ = ⟪f t,v⟫ := by rw [inner_sub_right,hy,sub_zero]
  rw [h.deriv,norm_div,Real.norm_of_nonneg (norm_nonneg _),div_le_iff₀ hn,← he,mul_comm]
  exact norm_inner_le_norm _ _

variable (D : E →L[ℝ] H)

/-- The same integral controls both directions and includes the two
endpoints of the propagation interval. -/
theorem phase_norm_sub {g : ℝ → ℝ}
    (hX : Solves A F a b u x X) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hg : IntervalIntegrable g volume s t)
    (h : ∀ᵐ r ∂volume.restrict (Icc s t), ∃ y,
      ⟪D (X r),y⟫ = 0 ∧ ‖D (A r (X r) + F r) - y‖ ≤ g r) :
    |‖D (X t)‖ - ‖D (X s)‖| ≤ ∫ r in s..t, g r := by
  let m := fun r => ‖D (X r)‖
  have hm : AbsolutelyContinuousOnInterval m a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
      (D.lipschitzWith.comp_absolutelyContinuousOnInterval hX.1)
  have hsub := uIcc_subset_uIcc (Icc_subset_uIcc hs)
    (Icc_subset_uIcc (Icc_subset_Icc_left hs.1 ht))
  change |m t - m s| ≤ _
  rw [← (hm.mono hsub).integral_deriv_eq_sub,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ hg
  filter_upwards [hX.2.2,(ae_restrict_iff' measurableSet_Icc).mp h] with r hr hd hrt
  have hv := Ioc_subset_Icc_self hrt
  obtain ⟨y,hy,hy'⟩ := hd hv
  have hD := D.hasFDerivAt.comp_hasDerivAt r (hr (Icc_subset_Icc hs.1 ht.2 hv))
  exact (radial_deriv_le hD hy).trans hy'

/-- Pointwise complex phases of arbitrary real speed, including the
multiplication by -i κ U_B from ev:equation. -/
theorem complex_phase_bound (D : E →L[ℝ] ℂ) {g ω : ℝ → ℝ}
    (hX : Solves A F a b u x X) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hg : IntervalIntegrable g volume s t)
    (h : ∀ᵐ r ∂volume.restrict (Icc s t),
      ‖D (A r (X r) + F r) - ω r • (Complex.I * D (X r))‖ ≤ g r) :
    |‖D (X t)‖ - ‖D (X s)‖| ≤ ∫ r in s..t, g r := by
  apply phase_norm_sub D hX hs ht hg
  filter_upwards [h] with r hr
  refine ⟨_,?_,hr⟩
  rw [real_inner_smul_right,show ⟪D (X r),Complex.I * D (X r)⟫ = 0 from
    real_inner_I_smul_self ℂ (D (X r)),mul_zero]

/-- Weighted forward estimate after removal of the skew term. The
slope m and the pointwise remainder bound M need only hold on [s,t].
For a jet of order j the factor W is (1 + |k|)^(M-j). -/
theorem weighted_phase {ρ : ℝ → ℝ}
    (hX : Solves A F a b u x X) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hk : 0 ≤ k) (hm : 0 < m) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hρ : ∀ r ∈ Icc s t, m * (t-r) ≤ ρ r - ρ t)
    (h : ∀ᵐ r ∂volume.restrict (Icc s t), ∃ y, ⟪D (X r),y⟫ = 0 ∧
      Real.exp (ρ r * k) * W * ‖D (A r (X r) + F r) - y‖ ≤ M * k) :
    Real.exp (ρ t*k) * W * ‖D (X t)‖ ≤
      Real.exp (ρ s*k) * W * ‖D (X s)‖ + M * (1/m) := by
  let V := Real.exp (ρ t*k) * W
  have hv : 0 ≤ V := mul_nonneg (Real.exp_pos _).le hW
  let g := fun r => M * (k * Real.exp (m * (r-t) * k))
  have hg : Continuous g := by unfold g; fun_prop
  have hb : ∀ᵐ r ∂volume.restrict (Icc s t), ∃ y,
      ⟪(V • D) (X r),y⟫ = 0 ∧ ‖(V • D) (A r (X r) + F r) - y‖ ≤ g r := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,h] with r hr hp
    obtain ⟨y,hy,hb⟩ := hp
    refine ⟨V • y,?_,?_⟩
    · change ⟪V • D (X r),V • y⟫ = 0
      rw [real_inner_smul_left,real_inner_smul_right,hy,mul_zero,mul_zero]
    change ‖V • D (A r (X r) + F r) - V • y‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hv]
    have he : Real.exp (ρ t*k) ≤ Real.exp (ρ r*k) * Real.exp (m*(r-t)*k) := by
      rw [← Real.exp_add,Real.exp_le_exp,← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hρ r hr]) hk
    calc
      _ ≤ (Real.exp (ρ r*k) * Real.exp (m*(r-t)*k)) * W * ‖D (A r (X r) + F r) - y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hW) (norm_nonneg _)
      _ = Real.exp (m*(r-t)*k) *
          (Real.exp (ρ r*k) * W * ‖D (A r (X r) + F r) - y‖) := by ring
      _ ≤ Real.exp (m*(r-t)*k) * (M*k) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = g r := by unfold g; ring
  have hp := phase_norm_sub (V • D) hX hs ht (hg.intervalIntegrable _ _) hb
  change |‖V • D (X t)‖ - ‖V • D (X s)‖| ≤ _ at hp
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hv] at hp
  have he : Real.exp (ρ t*k) ≤ Real.exp (ρ s*k) := by
    have hd := (mul_nonneg hm.le (sub_nonneg.mpr ht.1)).trans
      (hρ _ (left_mem_Icc.mpr ht.1))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_nonneg.mp hd) hk)
  have ha : V * ‖D (X s)‖ ≤ Real.exp (ρ s*k) * W * ‖D (X s)‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hW) (norm_nonneg _)
  have hi : (∫ r in s..t, g r) ≤ M * (1/m) := by
    unfold g
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (exp_gain s t k hm) hM
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hp)).trans (add_le_add ha hi)

end GsqgSingular.Propagator
