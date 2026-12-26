/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ClockContinuous

@[expose] public section

/-!
# The clocked histories are genuine through first contact

These statements apply to the unforced physical equation. No attainment
of the threshold along the clocked history entails smooth survival through
the prescribed terminal time when the initial norm is strictly below threshold.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Clock
open SmoothStability

variable {α b s t T : ℝ} (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) {f : Smooth}

def transported (f : Smooth) : Path := fun t => (state hα hu B f t).val

def physicalVelocity (f : Smooth) : Velocity := fun t x =>
  ((vector hα hu B f t).1.val x, (vector hα hu B f t).2.val x)

theorem transported_eq (f : Smooth) (t : ℝ) :
    transported hα hu B f t = path hα hu f (sigma hα hu B f t) := rfl

theorem velocity_eq (f : Smooth) (t : ℝ) :
    physicalVelocity hα hu B f t = wind hα hu f (sigma hα hu B f t) := by
  have hs := sigma_mem hα hu B f t
  obtain ⟨b, hb, hsb⟩ := later hα hu hs
  exact funext (vector_eq hα hu B (solves hα hu hb (hs.1.trans_lt hsb)) hsb.le)

theorem transported_initial (f : Smooth) : transported hα hu B f 0 = f.val :=
  congrArg Smooth.val (state_initial hα hu B f)

theorem physical_law (f : Smooth) (t : ℝ) :
    VelocityLaw α (transported hα hu B f t) (physicalVelocity hα hu B f t) := by
  have hs := sigma_mem hα hu B f t
  obtain ⟨b, hb, hsb⟩ := later hα hu hs
  rw [transported_eq, velocity_eq]
  exact (solves hα hu hb (hs.1.trans_lt hsb)).law _ ⟨hs.1, hsb.le⟩

theorem continuous_h4_transported :
    Continuous (fun p : Smooth × ℝ => h4 (transported hα hu B p.1 p.2)) :=
  continuous_h4.comp (continuous_state hα hu B)

/-- Derivative of the forward clock, with one-sided derivatives at both ends. -/
theorem elapsed_derivative (hb : b ∈ times α f) (hs : s ∈ Icc 0 b) :
    HasDerivWithinAt (elapsed hα hu B f) (factor B (path hα hu f s)) (Icc 0 b) s := by
  let F (r : ℝ) := factor B (path hα hu f (projIcc 0 b hb.1 r))
  have hc : Continuous F :=
    (factor_continuousOn hα hu B hb).domRestrict.comp (continuous_projIcc (h := hb.1))
  have he (r : ℝ) (hr : r ∈ Icc 0 b) : factor B (path hα hu f r) = F r := by
    unfold F
    rw [projIcc_of_mem hb.1 hr]
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [he s hs]
  refine hd.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) hs
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun r hr => he r ⟨hr.1, hr.2.trans ht.2⟩

theorem sigma_mapsTo (hb : sigma hα hu B f T ≤ b) :
    MapsTo (sigma hα hu B f) (Icc 0 T) (Icc 0 b) := by
  intro r hr
  exact ⟨(sigma_mem hα hu B f r).1, ((sigma_strictMonoOn hα hu B f).monotoneOn
    hr.1 (hr.1.trans hr.2) hr.2).trans hb⟩

/-- Differentiating the inverse by reciprocal slopes also covers time zero.
The derivative is jointly continuous in the datum and the reading. -/
theorem sigma_derivative (f : Smooth) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (sigma hα hu B f) (factor B (transported hα hu B f t))⁻¹
      (Icc 0 T) t := by
  have hm := sigma_mapsTo hα hu B (f := f) (T := T) le_rfl
  have hd := elapsed_derivative hα hu B (sigma_mem hα hu B f T) (hm ht)
  have hc : Continuous (sigma hα hu B f) :=
    Continuous.uncurry_left (f := sigma hα hu B) f (continuous_sigma hα hu B)
  have hdiff : MapsTo (sigma hα hu B f) (Icc 0 T \ {t})
      (Icc 0 (sigma hα hu B f T) \ {sigma hα hu B f t}) := by
    intro r hr
    exact ⟨hm hr.1, fun h => hr.2 ((sigma_strictMonoOn hα hu B f).injOn hr.1.1 ht.1 h)⟩
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd ⊢
  have hp := hd.comp (hc.continuousWithinAt.tendsto_nhdsWithin hdiff)
  refine (hp.inv₀ (zero_lt_one.trans_le (one_le_factor B _)).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Function.comp_apply, slope_def_field, elapsed_sigma hα hu B f hr.1.1,
    elapsed_sigma hα hu B f ht.1, inv_div, slope_def_field]

theorem continuous_speed :
    Continuous (fun q : Smooth × ℝ => (factor B (transported hα hu B q.1 q.2))⁻¹) :=
  ((continuous_factor B).comp (continuous_state hα hu B)).inv₀ fun _ =>
    (zero_lt_one.trans_le (one_le_factor B _)).ne'

/-- The time derivative on the prescribed interval satisfies the transport
equation with velocity divided by the slowdown factor. The unscaled
velocity in `physical_law` remains the true Fourier multiplier. -/
theorem transport (f : Smooth) (ht : t ∈ Icc 0 T) (x : Point) :
    HasDerivWithinAt (fun r => transported hα hu B f r x)
      (-(fderiv ℝ (transported hα hu B f t) x
        ((factor B (transported hα hu B f t))⁻¹ • physicalVelocity hα hu B f t x)))
      (Icc 0 T) t := by
  have ht' := sigma_mem hα hu B f T
  obtain ⟨b, hb, hsb⟩ := later hα hu ht'
  have hm := sigma_mapsTo hα hu B hsb.le
  have h := solves hα hu hb (ht'.1.trans_lt hsb)
  have hd := (h.transport _ (hm ht) x).comp t (sigma_derivative hα hu B f ht) hm
  rw [velocity_eq, map_smul, smul_eq_mul, mul_comm, ← neg_mul]
  exact hd

theorem elapsed_eq (hb : b ∈ times α f)
    (h : ∀ s ∈ Icc 0 b, h4 (path hα hu f s) ≤ B) :
    elapsed hα hu B f b = b := by
  have he : EqOn (fun r => factor B (path hα hu f r)) (fun _ => (1:ℝ)) (uIcc 0 b) := by
    rw [uIcc_of_le hb.1]
    exact fun r hr => factor_eq_one (h r hr)
  rw [elapsed, intervalIntegral.integral_congr he]
  simp

/-- A true solution which stays in the threshold ball is unchanged, including
at both endpoints. -/
theorem agrees {θ : Path} {u : Velocity} (h : Solves α f.val T θ u)
    (hB : ∀ t ∈ Icc 0 T, h4 (θ t) ≤ B) :
    EqOn (sigma hα hu B f) id (Icc 0 T) ∧ EqOn (transported hα hu B f) θ (Icc 0 T) ∧
      EqOn (physicalVelocity hα hu B f) u (Icc 0 T) := by
  have hm := maximal hα hu f
  have hT : T ∈ times α f := ⟨h.positive.le, hm.extendible T ⟨θ, u, h⟩⟩
  obtain ⟨he, hv⟩ := hm.unique _ _ _ h
  have hi : EqOn (sigma hα hu B f) id (Icc 0 T) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hEq := elapsed_eq hα hu B (earlier hT ht) fun s hs => by
      rw [← he (hsub hs)]
      exact hB s (hsub hs)
    exact (congrArg (sigma hα hu B f) hEq.symm).trans (sigma_elapsed hα hu B (earlier hT ht))
  refine ⟨hi, ?_, ?_⟩
  · intro t ht
    rw [transported_eq, hi ht]
    exact (he ht).symm
  · intro t ht
    rw [velocity_eq, hi ht]
    exact (hv ht).symm

/-- To recover the true prefix one need only check the globally defined
transported field. In particular this step does not assume that the datum
is already known to survive up to the requested clock reading. -/
theorem sigma_eq (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, h4 (transported hα hu B f s) ≤ B) :
    sigma hα hu B f t = t := by
  have hb := sigma_mem hα hu B f t
  refine Eq.trans (elapsed_eq hα hu B hb ?_).symm (elapsed_sigma hα hu B f ht)
  intro s hs
  have hv := earlier hb hs
  have hd := ((strictMonoOn hα hu B f).monotoneOn hv hb hs.2).trans_eq
    (elapsed_sigma hα hu B f ht)
  have H := h (elapsed hα hu B f s) ⟨hs.1.trans (le_elapsed hα hu B hv), hd⟩
  rwa [transported_eq, sigma_elapsed hα hu B hv] at H

/-- The literal transport PDE, its Fourier law and joint smoothness all
hold on the original prescribed interval if the clock does not slow down. -/
theorem true_prefix (hT : 0 < T)
    (h : ∀ s ∈ Icc 0 T, h4 (transported hα hu B f s) ≤ B) :
    EqOn (sigma hα hu B f) id (Icc 0 T) ∧ T ∈ times α f ∧
      Solves α f.val T (transported hα hu B f) (physicalVelocity hα hu B f) := by
  have he : EqOn (sigma hα hu B f) id (Icc 0 T) :=
    fun t ht => sigma_eq hα hu B ht.1 fun s hs => h s ⟨hs.1, hs.2.trans ht.2⟩
  have hb : T ∈ times α f := by
    have ht := sigma_mem hα hu B f T
    rwa [he (right_mem_Icc.mpr hT.le)] at ht
  refine ⟨he, hb, Lifetime.congr (solves hα hu hb hT) ?_ ?_⟩
  · intro t ht
    rw [transported_eq, he ht]
    rfl
  · intro t ht
    rw [velocity_eq, he ht]
    rfl

private theorem reaches (hi : h4 f.val < B) (ht : 0 ≤ t)
    (h : B ≤ h4 (transported hα hu B f t)) :
    ∃ s ∈ Icc 0 t, h4 (transported hα hu B f s) = B := by
  have hc : Continuous (fun s => h4 (transported hα hu B f s)) :=
    Continuous.uncurry_left (f := fun g s => h4 (transported hα hu B g s)) f
      (continuous_h4_transported hα hu B)
  have h0 : h4 (transported hα hu B f 0) < B := by rwa [transported_initial]
  exact intermediate_value_Icc ht hc.continuousOn (show B ∈
    Icc (h4 (transported hα hu B f 0)) (h4 (transported hα hu B f t)) from ⟨h0.le, h⟩)

/-- If the threshold is never attained, the prescribed interval is fully
regular and the clocked trajectory itself is the unique physical one. -/
theorem no_contact (hT : 0 < T) (hi : h4 f.val < B)
    (hn : ∀ s ∈ Icc 0 T, h4 (transported hα hu B f s) ≠ B) :
    EqOn (sigma hα hu B f) id (Icc 0 T) ∧ T ∈ times α f ∧
      Solves α f.val T (transported hα hu B f) (physicalVelocity hα hu B f) := by
  refine true_prefix hα hu B hT fun t ht => le_of_not_gt fun h => ?_
  obtain ⟨s, hs, he⟩ := reaches hα hu B hi ht.1 h.le
  exact hn s ⟨hs.1, hs.2.trans ht.2⟩ he

/-- First attainment occurs at a positive physical time and the endpoint
is included. The statement is independent of any hitting-time regularity. -/
theorem first_contact (hi : h4 f.val < B)
    (ha : ∃ s ∈ Icc 0 T, B ≤ h4 (transported hα hu B f s)) :
    ∃ b ∈ Ioc 0 T, h4 (transported hα hu B f b) = B ∧
      (∀ s ∈ Ico 0 b, h4 (transported hα hu B f s) < B) ∧
      EqOn (sigma hα hu B f) id (Icc 0 b) ∧ b ∈ times α f ∧
      Solves α f.val b (transported hα hu B f) (physicalVelocity hα hu B f) := by
  have hc : Continuous (fun s => h4 (transported hα hu B f s)) :=
    Continuous.uncurry_left (f := fun g s => h4 (transported hα hu B g s)) f
      (continuous_h4_transported hα hu B)
  have hk : IsCompact {s ∈ Icc 0 T | B ≤ h4 (transported hα hu B f s)} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const hc.continuousOn) fun _ hs => hs.1
  obtain ⟨b, hb, hleast⟩ := hk.exists_isLeast ha
  have hb₀ : 0 < b := hb.1.1.lt_of_ne (by
    intro he
    have h := hb.2
    rw [← he, transported_initial] at h
    exact hi.not_ge h)
  have hlt (s : ℝ) (hs : s ∈ Ico 0 b) : h4 (transported hα hu B f s) < B :=
    lt_of_not_ge fun h => hs.2.not_ge (hleast ⟨⟨hs.1, hs.2.le.trans hb.1.2⟩, h⟩)
  obtain ⟨s, hs, he⟩ := reaches hα hu B hi hb₀.le hb.2
  have heq : s = b := hs.2.antisymm (hleast ⟨⟨hs.1, hs.2.trans hb.1.2⟩, he.ge⟩)
  subst s
  refine ⟨b, ⟨hb₀, hb.1.2⟩, he, hlt, true_prefix hα hu B hb₀ ?_⟩
  intro t ht
  rcases ht.2.eq_or_lt with rfl | h
  · exact he.le
  · exact (hlt t ⟨ht.1, h⟩).le

/-- Strict survival is witnessed by a single threshold on the clocked
histories. The quantifier on the initial datum is outside the test. -/
theorem survival_iff (f : Smooth) (hT : 0 < T) :
    ENNReal.ofReal T < lifetime α f.val ↔
      ∃ B : ℝ, h4 f.val < B ∧ ∀ t ∈ Icc 0 T, h4 (transported hα hu B f t) < B := by
  constructor
  · intro hs
    have ht : T ∈ times α f := ⟨hT.le, hs⟩
    have h := solves hα hu ht hT
    obtain ⟨b, _, hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
      (h4_continuousOn hα hu ht)
    let M := h4 (path hα hu f b) + 1
    have hm (t : ℝ) (ht : t ∈ Icc 0 T) : h4 (path hα hu f t) < M :=
      (hb ht).trans_lt (lt_add_one _)
    have hi := hm 0 (left_mem_Icc.mpr hT.le)
    rw [h.initial] at hi
    have he := (agrees hα hu M h (fun t ht => (hm t ht).le)).2.1
    refine ⟨M, hi, fun t ht => ?_⟩
    rw [he ht]
    exact hm t ht
  · rintro ⟨M, _, hM⟩
    exact (true_prefix hα hu M hT (fun t ht => (hM t ht).le)).2.1.2

/-- For one fixed datum, failure through a finite horizon is equivalent
to hitting every sufficiently large threshold before or at that horizon.
Each hit is evaluated on an everywhere-defined continuous history. -/
theorem failure_iff (f : Smooth) (hT : 0 < T) :
    lifetime α f.val ≤ ENNReal.ofReal T ↔
      ∀ B : ℝ, h4 f.val < B → ∃ b ∈ Ioc 0 T, h4 (transported hα hu B f b) = B := by
  constructor
  · intro hs M hi
    have ha : ∃ s ∈ Icc 0 T, M ≤ h4 (transported hα hu M f s) := by
      by_contra! hn
      exact hs.not_gt ((survival_iff hα hu f hT).mpr ⟨M, hi, hn⟩)
    obtain ⟨b, hb, he, _⟩ := first_contact hα hu M hi ha
    exact ⟨b, hb, he⟩
  · intro ha
    by_contra! hs
    obtain ⟨M, hi, hm⟩ := (survival_iff hα hu f hT).mp hs
    obtain ⟨b, hb, he⟩ := ha M hi
    exact (hm b (Ioc_subset_Icc_self hb)).ne he

end GsqgSingular.Clock
