/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/GraphDuhamel.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   The time estimates here accept a.e. source bounds, arbitrary frequency
   weights, and the real Banach-space evolution of ev:equation. -/
module

public import GsqgSingular.PropagatorDuhamel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The analytic radius gain and the high-frequency Duhamel estimate

The early propagator bound applies throughout the forward triangle.
The late bound is used only when both times belong to the final interval.
The factor W can include both the frequency weight and the conversion
between the graph and energy norms. All source estimates are a.e.
-/

noncomputable section

namespace GsqgSingular.Propagator

open Set MeasureTheory Filter

section Scalar

variable {u t k m Λ : ℝ}

/-- Direct integration of the analytic-radius gain in ev:absorb. -/
theorem exp_gain (u t k : ℝ) (hm : 0 < m) :
    (∫ r in u..t, k * Real.exp (m * (r-t) * k)) ≤ 1/m := by
  have hi : IntervalIntegrable (fun r => k * Real.exp (m * (r-t) * k)) volume u t :=
    (by fun_prop : Continuous (fun r : ℝ => k * Real.exp (m * (r-t) * k))).intervalIntegrable _ _
  have hd (r : ℝ) : HasDerivAt (fun y => Real.exp (m * (y-t) * k) / m)
      (k * Real.exp (m * (r-t) * k)) r := by
    have h := (((((hasDerivAt_id' r).sub_const t).const_mul m).mul_const k).exp).div_const m
    exact h.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi]
  simp only [sub_self, mul_zero, zero_mul, Real.exp_zero]
  exact sub_le_self _ (by positivity)

/-- The estimate ev:absorb, valid also with an observation radius R
smaller than that at the right endpoint. -/
theorem ev_absorb {ρ lam : ℝ → ℝ} {R : ℝ}
    (hut : u ≤ t) (hk : 0 ≤ k) (hm : 0 < m) (hΛ : 0 ≤ Λ)
    (hl : ContinuousOn lam (Icc u t)) (hc : ContinuousOn ρ (Icc u t))
    (hb : ∀ r ∈ Icc u t, lam r ≤ Λ) (hslope : ∀ r ∈ Icc u t, m * (t-r) ≤ ρ r - R) :
    (∫ r in u..t, lam r * k * Real.exp (-(ρ r - R) * k)) ≤ Λ * (1 / m) := by
  have hi : ContinuousOn (fun r => lam r * k * Real.exp (-(ρ r - R) * k)) (Icc u t) :=
    (hl.mul continuousOn_const).mul
      (((hc.sub continuousOn_const).neg.mul continuousOn_const).rexp)
  have hj : Continuous (fun r => Λ * (k * Real.exp (m * (r-t) * k))) := by fun_prop
  refine (intervalIntegral.integral_mono_on hut
    (hi.intervalIntegrable_of_Icc (μ := volume) hut) (hj.intervalIntegrable _ _) ?_).trans ?_
  · intro r hr
    rw [← mul_assoc Λ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hb _ hr) hk)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hslope r hr]) hk))
      (Real.exp_pos _).le (mul_nonneg hΛ hk)
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (exp_gain u t k hm) hΛ

end Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {a b e u s t k m n W M C D : ℝ}
    {ρ R : ℝ → ℝ} {F X : ℝ → E}
    (hA : ContinuousOn A (Icc a b))

/-- A single time interval in the weighted Duhamel estimate. The
observation time s can be later than the integration endpoint t. -/
theorem weighted_piece (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (ht : t ∈ Icc u b)
    (hF : IntervalIntegrable F volume a b)
    (hk : 0 ≤ k) (hm : 0 < m) (hW : 0 ≤ W) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hP : ∀ r ∈ Icc u t, ‖flow hA r s‖ ≤ D)
    (hρ : ∀ r ∈ Icc u t, m * (t-r) ≤ ρ r - ρ s)
    (hf : ∀ᵐ r ∂volume.restrict (Icc u t), Real.exp (ρ r * k) * W * ‖F r‖ ≤ M * k) :
    Real.exp (ρ s * k) * W * ‖∫ r in u..t, flow hA r s (F r)‖ ≤ D * M * (1/m) := by
  have hti := Icc_subset_Icc_left hu.1 ht
  have hi := (duhamel_integrable hA hs hF).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hti))
  have hc : Continuous (fun r => D * M * (k * Real.exp (m * (r-t) * k))) := by fun_prop
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.1)
    (mul_nonneg (Real.exp_pos _).le hW)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_ae_restrict ht.1 (hi.norm.const_mul _)
    (hc.intervalIntegrable _ _) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc,hf] with r hr hfr
    have he : Real.exp (ρ s*k) ≤ Real.exp (ρ r*k) * Real.exp (m*(r-t)*k) := by
      rw [← Real.exp_add,Real.exp_le_exp,← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hρ r hr]) hk
    calc
      Real.exp (ρ s*k) * W * ‖flow hA r s (F r)‖ ≤
          (Real.exp (ρ r*k) * Real.exp (m*(r-t)*k)) * W * (D * ‖F r‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right he hW)
          ((flow hA r s).le_of_opNorm_le (hP r hr) _) (norm_nonneg _) (by positivity)
      _ = D * Real.exp (m*(r-t)*k) * (Real.exp (ρ r*k) * W * ‖F r‖) := by ring
      _ ≤ D * Real.exp (m*(r-t)*k) * (M*k) :=
        mul_le_mul_of_nonneg_left hfr (by positivity)
      _ = D * M * (k * Real.exp (m * (r-t) * k)) := by ring
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (exp_gain u t k hm) (by positivity)

/-- Two-interval bound for zero initial data, as used for k > 7/2 in
ev:lv. The late source allowance R can depend on the observation time. -/
theorem split_estimate (he : e ∈ Icc a b)
    (hF : IntervalIntegrable F volume a b) (hX : Solves A F a b a 0 X)
    (hk : 0 ≤ k) (hm : 0 < m) (hn : 0 < n) (hW : 0 ≤ W)
    (hM : 0 ≤ M) (hR : ∀ s ∈ Icc e b, 0 ≤ R s) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hI : ∀ u ∈ Icc a b, ∀ s ∈ Icc u b, ‖flow hA u s‖ ≤ D)
    (hJ : ∀ u ∈ Icc e b, ∀ s ∈ Icc u b, ‖flow hA u s‖ ≤ C)
    (hρI : ∀ t ∈ Icc a e, ∀ r ∈ Icc a t, m * (t-r) ≤ ρ r - ρ t)
    (hρJ : ∀ t ∈ Icc e b, ∀ r ∈ Icc e t, n * (t-r) ≤ ρ r - ρ t)
    (hgI : ∀ᵐ r ∂volume.restrict (Icc a e), Real.exp (ρ r * k) * W * ‖F r‖ ≤ M * k)
    (hgJ : ∀ s ∈ Icc e b, ∀ᵐ r ∂volume.restrict (Icc e s),
      Real.exp (ρ r * k) * W * ‖F r‖ ≤ R s * k) :
    (∀ s ∈ Icc a e, Real.exp (ρ s*k) * W * ‖X s‖ ≤ D*M*(1/m)) ∧
    (∀ s ∈ Icc e b, Real.exp (ρ s*k) * W * ‖X s‖ ≤ D*M*(1/m) + C*R s*(1/n)) := by
  have ha := left_mem_Icc.mpr (he.1.trans he.2)
  have heq (s : ℝ) (hs : s ∈ Icc a b) : X s = ∫ t in a..s, flow hA t s (F t) := by
    simpa using duhamel hA ha hs hF hX
  constructor
  · intro s hs
    have hs' := Icc_subset_Icc_right he.2 hs
    rw [heq s hs']
    exact weighted_piece hA hs' ha hs' hF hk hm hW hM hD
      (fun r hr => hI r (Icc_subset_Icc_right hs'.2 hr) s ⟨hr.2,hs'.2⟩)
      (hρI s hs) (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hgI)
  · intro s hs
    have hs' := Icc_subset_Icc_left he.1 hs
    have hi := duhamel_integrable hA hs' hF
    have hρ : ρ s ≤ ρ e := by
      linarith [hρJ s hs e (left_mem_Icc.mpr hs.1), mul_nonneg hn.le (sub_nonneg.mpr hs.1)]
    have hpiece₁ := weighted_piece hA hs' ha he hF hk hm hW hM hD
      (fun r hr => hI r (Icc_subset_Icc_right he.2 hr) s ⟨hr.2.trans hs.1,hs.2⟩)
      (fun r hr => (hρI e (right_mem_Icc.mpr he.1) r hr).trans (sub_le_sub_left hρ _)) hgI
    have hpiece₂ := weighted_piece hA hs' he hs hF hk hn hW (hR s hs) hC
      (fun r hr => hJ r (Icc_subset_Icc_right hs.2 hr) s ⟨hr.2,hs.2⟩)
      (hρJ s hs) (hgJ s hs)
    rw [heq s hs', ← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc he)))
      (hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc he) (Icc_subset_uIcc hs')))]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (mul_nonneg (Real.exp_pos _).le hW)).trans ?_
    rw [mul_add]
    exact add_le_add hpiece₁ hpiece₂

end GsqgSingular.Propagator
