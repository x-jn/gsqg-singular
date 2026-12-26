module

public import GsqgSingular.HyperplaneChoice

@[expose] public section

/-!
# Bounds on the two frozen propagator rows in `ev:short`

Near the principal harmonic the loss is bounded by the largest of one,
window length and frequency divided by the growth threshold. Away from
the principal harmonic it is controlled by the inverse square root of
the distance to the band edge.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set GsqgSingular.Propagator
open scoped RealInnerProductSpace
open Band (Space Scales Profile)

theorem SplitGrowth.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a t κ h C D : ℝ} {L : ℝ → Pair E →L[ℝ] Pair E}
    {hL : ContinuousOn L (Icc a t)} {P : Pair E →L[ℝ] Pair E}
    (w : SplitGrowth hL P κ h C) (hk : 0 < κ) (hCD : C ≤ D) :
    SplitGrowth hL P κ h D := by
  refine ⟨w.coeff.trans hCD, ?_, ?_⟩
  · intro s hs r hr x
    exact (w.forward s hs r hr x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le) (star_nonneg hk _))
  · intro s hs r hr x
    exact (w.backward s hs r hr x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le) (star_nonneg hk _))

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε K k h a t C D : ℝ}
variable {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}

/-- The unstarred weak growth estimate, uniform in every bounded
frequency range. -/
theorem weak_profile (s : Scales q R ε) (p : Profile ε ν) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {k h a t : ℝ}, 0 < k → k ≤ K → 0 < h → Band.sigma ν q k 0 < h →
      ∀ hL : ContinuousOn (fun _ => atFrequency s p k 0) (Icc a t),
        ∀ r ∈ Icc a t, ∀ u ∈ Icc r t, ∀ X,
          ‖flow hL r u X‖ ≤ C * (1 + (u - r)) * Real.exp (h * (u - r)) * ‖X‖ := by
  obtain ⟨A,B,_,hB,hu⟩ := unstable_uniform s p
  obtain ⟨D,hD,hs⟩ := stable_weak s p hK
  have hd := zero_lt_one.trans_le hD
  refine ⟨max (2*B) D,hd.trans_le (le_max_right _ _),?_⟩
  intro k h a t hk hk' hh hl hL r hr u hv X
  have h₀ := sub_nonneg.mpr hv.1
  rcases lt_or_ge k (Band.kc ν q 0) with hb | hb
  · obtain ⟨m,x,y,hm,hx,hmode,_⟩ := Band.growing_mode s p hk le_rfl hb
    rw [mode_sigma s p hk hm hx hmode] at hl
    exact ((hu hk hm hx hmode).weak_exp hL hl.le hr hv X).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (Real.exp_pos _).le) (norm_nonneg _))
  · refine (hs hb hk' hL r hr u hv X).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hh.le h₀)))

/-- Bound individual projections by a multiple of any `T ≥ k/h` on
the projected branch. -/
private theorem projection_near {A T m : ℝ} (hA : 1 ≤ A) (hT : 1 ≤ T)
    (hm : 0 < m) (hk : 0 < k) (hkh : k ≤ T * h) (hhm : h ≤ k * m) :
    projectionCost A m ≤ projectionCost A 1 * T := by
  have ht := zero_lt_one.trans_le hT
  have h₁ : 1 ≤ T * m := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hkh, mul_le_mul_of_nonneg_left hhm ht.le]
  have ha := zero_lt_one.trans_le hA
  have h₂ : A / m ≤ A * T := by
    rw [div_le_iff₀ hm,mul_assoc]
    exact le_mul_of_one_le_right ha.le h₁
  unfold projectionCost
  rw [div_one, mul_assoc _ (1 + A), add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hT h₂) (sq_nonneg _)

theorem near_profile (s : Scales q R ε) (p : Profile ε ν) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {k h a t T : ℝ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν},
      0 < k → k ≤ K → 0 < h → Choice ν q k h P Y → 1 ≤ T → k ≤ T * h → t - a ≤ T →
      ∀ hL : ContinuousOn (fun _ => atFrequency s p k 0) (Icc a t),
        SplitGrowth hL P k h (C * T) := by
  obtain ⟨A,B,hA,hB,hu⟩ := unstable_uniform s p
  obtain ⟨D,hD,hw⟩ := weak_profile s p hK
  let C := max (B + projectionCost A 1) (2 * D)
  have hc : 0 < C := (mul_pos zero_lt_two hD).trans_le (le_max_right _ _)
  refine ⟨C,hc,?_⟩
  intro k h a t T P Y hk hk' hh w hT hkh ht hL
  have ht₀ := zero_lt_one.trans_le hT
  rcases lt_or_ge (Band.sigma ν q k 0) h with hl | hl
  · rw [(w.zero s p hk hl).1]
    refine SplitGrowth.zero hk (by positivity) ?_
    intro u hu r hr X
    refine (hw hk hk' hh hl hL r (Icc_subset_Icc_right hu.2 hr) u ⟨hr.2,hu.2⟩ X).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        (norm_nonneg _))
    have hrow : 1 + (u - r) ≤ 2 * T := by linarith only [hr.1,hu.2,hT,ht]
    have hb : 2 * D ≤ C := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left hrow hD.le,
      mul_le_mul_of_nonneg_right hb ht₀.le]
  · cases w with
    | stable hb =>
      rw [Band.sigma, Band.tauSq_stable s p hk le_rfl hb, Real.sqrt_zero, mul_zero] at hl
      exact (hh.not_ge hl).elim
    | band hm hx hmode =>
      rw [mode_sigma s p hk hm hx hmode] at hl
      rw [bandProjection, ite_eq_left hl]
      refine ((hu hk hm hx hmode).split hL hh.le hl).mono hk ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) ht₀.le)
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right hB hT) (projection_near hA hT hm hk hkh hl)

/-- Off the principal strip the same pairing estimate covers all small
frequencies, including the limit as k decreases to zero. -/
private theorem projection_far {A B c δ : ℝ} (hB : 0 ≤ B)
    (hδ : δ ∈ Ioc (0:ℝ) 1) :
    B + 2 * projectionCost A (c * Real.sqrt δ) ≤
      (B + 2 * projectionCost A c) / Real.sqrt δ := by
  have hd := Real.sqrt_pos.mpr hδ.1
  have hd' : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ.2
  have he : projectionCost A (c * Real.sqrt δ) * Real.sqrt δ ≤ projectionCost A c := by
    unfold projectionCost
    rw [mul_assoc, add_mul, one_mul, div_mul_eq_div_div, div_mul_cancel₀ _ hd.ne']
    exact mul_le_mul_of_nonneg_left (add_le_add hd' le_rfl) (sq_nonneg _)
  rw [le_div_iff₀ hd]
  linarith only [he, mul_le_of_le_one_right hB hd']

theorem far_profile (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {k h a t δ : ℝ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν},
      0 < k → 0 < h → Choice ν q k h P Y → δ ∈ Ioc (0:ℝ) 1 →
      Band.kc ν q 0 + δ ≤ R → δ ≤ |k - Band.kc ν q 0| →
      ∀ hL : ContinuousOn (fun _ => atFrequency s p k 0) (Icc a t),
        SplitGrowth hL P k h (C / Real.sqrt δ) := by
  obtain ⟨A,B,_,hB,hu⟩ := unstable_uniform s p
  obtain ⟨A',_,hd⟩ := mode_line_uniform s p
  obtain ⟨c,hc,hc',hangle⟩ := mode_angle_uniform s p
  obtain ⟨D,hD,hs⟩ := stable_strong s p
  let C := max (B + 2 * projectionCost A' c) D
  have hc₀ : 0 < C := hD.trans_le (le_max_right _ _)
  refine ⟨C,hc₀,?_⟩
  intro k h a t δ P Y hk hh w hδ hR hgap hL
  have hδ₀ := Real.sqrt_pos.mpr hδ.1
  cases w with
  | stable hb =>
    rw [abs_of_nonneg (sub_nonneg.mpr hb)] at hgap
    have hcut : Band.kc ν q 0 + δ ≤ k := by linarith only [hgap]
    refine SplitGrowth.zero hk (by positivity) ?_
    intro u huv r hr X
    refine (flow hL r u).le_of_opNorm_le ?_ X
    have he := Real.one_le_exp (mul_nonneg hh.le (sub_nonneg.mpr hr.2))
    exact (hs δ hδ hR k hcut hL r (Icc_subset_Icc_right huv.2 hr) u ⟨hr.2,huv.2⟩).trans
      ((div_le_div_of_nonneg_right (le_max_right _ _) hδ₀.le).trans
        (le_mul_of_one_le_right (by positivity) he))
  | @band m x y hm hx hmode =>
    have hx' : x ≠ 0 := by intro hz; simp [hz] at hx
    have hcut := Band.mode_in_band s p hk le_rfl hm hx' hmode
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hcut.le)] at hgap
    have hlow := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgap) hc.le).trans
      (hangle hk hm hx hmode)
    have htop : c * Real.sqrt δ ≤ 1 :=
      (mul_le_of_le_one_left hδ₀.le hc').trans (by simpa using Real.sqrt_le_sqrt hδ.2)
    have w' := retune (hd hk hm hx hmode) (hu hk hm hx hmode) (mul_pos hc hδ₀) htop hlow
    have hbound : B + 2 * projectionCost A' (c * Real.sqrt δ) ≤ C / Real.sqrt δ :=
      (projection_far (A := A') (c := c) hB hδ).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hδ₀.le)
    rw [bandProjection]
    split
    · rename_i hle
      exact (w'.split hL hh.le hle).mono hk
        (le_trans (by linarith only [w'.cost]) hbound)
    · rename_i hlt
      exact (w'.unsplit hL (le_of_not_ge hlt)).mono hk hbound

end GsqgSingular.Hyperplane
