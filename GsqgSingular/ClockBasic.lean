/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothDomain
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# An inverse H⁴ clock on every maximal gSQG trajectory

The slowdown factor is continuous and equal to one on the closed threshold ball.
No finite terminal lifetime can obstruct the inverse. The proof uses divergence
of the time integral of the true H⁴ norm, including at arbitrarily short lifetimes.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology lp

namespace GsqgSingular.Clock
open SmoothStability

variable {α s t b T : ℝ}

def h4 (f : Field) : ℝ := Real.sqrt (hsEnergy 4 (fourier f))

theorem h4_nonneg (f : Field) : 0 ≤ h4 f := Real.sqrt_nonneg _

theorem h4_eq_norm (f : Smooth) : h4 f.val = ‖observe f 4‖ := by
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (observe f 4)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  have h : ‖observe f 4‖ ^ 2 = hsEnergy 4 (fourier f.val) := by
    refine he.trans (tsum_congr fun k => ?_)
    exact weighted_norm 4 k (fourier f.val k)
  rw [h4, ← h, Real.sqrt_sq (norm_nonneg _)]

theorem continuous_h4 : Continuous (fun f : Smooth => h4 f.val) := by
  simp_rw [h4_eq_norm]
  exact (continuous_observe 4).norm

def factor (B : ℝ) (f : Field) : ℝ := 1 + max 0 (h4 f - B)

theorem one_le_factor (B : ℝ) (f : Field) : 1 ≤ factor B f :=
  le_add_of_nonneg_right (le_max_left _ _)

theorem factor_eq_one {B : ℝ} {f : Field} (h : h4 f ≤ B) : factor B f = 1 := by
  rw [factor, max_eq_left (sub_nonpos.mpr h), add_zero]

theorem h4_le (B : ℝ) (f : Field) : h4 f ≤ factor B f + |B| := by
  unfold factor
  linarith [le_abs_self B, le_max_right (0:ℝ) (h4 f - B)]

theorem continuous_factor (B : ℝ) : Continuous (fun f : Smooth => factor B f.val) :=
  continuous_const.add (continuous_const.max (continuous_h4.sub continuous_const))

/-- Admissible physical times. Every member has a strictly later regular endpoint. -/
def times (α : ℝ) (f : Smooth) : Set ℝ :=
  {s | 0 ≤ s ∧ ENNReal.ofReal s < lifetime α f.val}

theorem earlier {f : Smooth} (hb : b ∈ times α f) (hs : s ∈ Icc 0 b) : s ∈ times α f :=
  ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hb.2⟩

variable (hα : 1 < α) (hu : α ≤ 2)

def path (f : Smooth) : Path := (localTheory hα hu f.val f.regular).choose

def wind (f : Smooth) : Velocity := (localTheory hα hu f.val f.regular).choose_spec.choose

theorem maximal (f : Smooth) : Maximal α f.val (path hα hu f) (wind hα hu f) :=
  (localTheory hα hu f.val f.regular).choose_spec.choose_spec.1

theorem diverges (f : Smooth) (hT : lifetime α f.val = ENNReal.ofReal T) :
    Diverges α (path hα hu f) T :=
  (localTheory hα hu f.val f.regular).choose_spec.choose_spec.2 T hT

include hα hu in
theorem zero_mem (f : Smooth) : 0 ∈ times α f :=
  ⟨le_rfl, by simpa using (maximal hα hu f).positive⟩

include hα hu in
theorem later {f : Smooth} (hs : s ∈ times α f) : ∃ b ∈ times α f, s < b := by
  obtain ⟨b, hsb, hb⟩ := Lifetime.lt_lifetime_iff.mp hs.2
  exact ⟨b, ⟨hs.1.trans hsb.le, (maximal hα hu f).extendible b hb⟩, hsb⟩

theorem solves {f : Smooth} (hb : b ∈ times α f) (hb₀ : 0 < b) :
    Solves α f.val b (path hα hu f) (wind hα hu f) :=
  (maximal hα hu f).solves b hb₀ hb.2

theorem slice {f : Smooth} (hs : s ∈ times α f) :
    SmoothPeriodic (path hα hu f s) := by
  obtain ⟨b, hb, hsb⟩ := later hα hu hs
  exact Lifetime.slice (solves hα hu hb (hs.1.trans_lt hsb)) ⟨hs.1, hsb.le⟩

theorem h4_continuousOn {f : Smooth} (hb : b ∈ times α f) :
    ContinuousOn (fun s => h4 (path hα hu f s)) (Icc 0 b) := by
  obtain ⟨c, hc, hbc⟩ := later hα hu hb
  exact (((solves hα hu hc (hb.1.trans_lt hbc)).hs_continuous 4).sqrt).mono
    (Icc_subset_Icc_right hbc.le)

variable (B : ℝ)

/-- The integral is used only on `times α f`, where its integrand is continuous. -/
def elapsed (f : Smooth) (s : ℝ) : ℝ := ∫ r in (0:ℝ)..s, factor B (path hα hu f r)

theorem factor_continuousOn {f : Smooth} (hb : b ∈ times α f) :
    ContinuousOn (fun s => factor B (path hα hu f s)) (Icc 0 b) :=
  continuousOn_const.add (continuousOn_const.sup ((h4_continuousOn hα hu hb).sub
    continuousOn_const))

theorem integrable {f : Smooth} (hb : b ∈ times α f) :
    IntervalIntegrable (fun s => factor B (path hα hu f s)) volume 0 b :=
  (factor_continuousOn hα hu B hb).intervalIntegrable_of_Icc hb.1

theorem elapsed_zero (f : Smooth) : elapsed hα hu B f 0 = 0 := by simp [elapsed]

theorem elapsed_continuousOn {f : Smooth} (hb : b ∈ times α f) :
    ContinuousOn (elapsed hα hu B f) (Icc 0 b) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (integrable hα hu B hb)
    left_mem_uIcc
  rwa [uIcc_of_le hb.1] at h

theorem expanding {f : Smooth} (hb : b ∈ times α f) (hs : s ∈ Icc 0 b) :
    b - s ≤ elapsed hα hu B f b - elapsed hα hu B f s := by
  have hi := ((factor_continuousOn hα hu B hb).mono
    (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc (μ := volume) hs.2
  have h := intervalIntegral.integral_mono_on hs.2
    (intervalIntegrable_const (c := (1:ℝ))) hi (fun _ _ => one_le_factor B _)
  rw [elapsed, elapsed, ← intervalIntegral.integral_add_adjacent_intervals
    (integrable hα hu B (earlier hb hs)) hi, add_sub_cancel_left]
  simpa using h

theorem le_elapsed {f : Smooth} (hs : s ∈ times α f) : s ≤ elapsed hα hu B f s := by
  simpa only [sub_zero, elapsed_zero] using expanding hα hu B hs (left_mem_Icc.mpr hs.1)

theorem strictMonoOn (f : Smooth) : StrictMonoOn (elapsed hα hu B f) (times α f) := by
  intro s hs b hb hsb
  exact sub_pos.mp ((sub_pos.mpr hsb).trans_le (expanding hα hu B hb ⟨hs.1, hsb.le⟩))

theorem dist_le {f : Smooth} (hs : s ∈ times α f) (ht : t ∈ times α f) :
    dist s t ≤ dist (elapsed hα hu B f s) (elapsed hα hu B f t) := by
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (expanding hα hu B hs ⟨ht.1, h⟩).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_sub_comm (elapsed _ _ _ _ _), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (expanding hα hu B ht ⟨hs.1, h⟩).trans (le_abs_self _)

private theorem integral_h4_bound {f : Smooth} (hb : b ∈ times α f) :
    (∫ s in Ioc 0 b, ‖h4 (path hα hu f s)‖) ≤ elapsed hα hu B f b + b * |B| := by
  have hi := integrable hα hu B hb
  have hc : IntervalIntegrable (fun _ => |B|) volume 0 b := intervalIntegrable_const
  have hn := ((h4_continuousOn hα hu hb).norm).intervalIntegrable_of_Icc
    (μ := volume) hb.1
  rw [← intervalIntegral.integral_of_le hb.1]
  refine (intervalIntegral.integral_mono_on hb.1 hn (hi.add hc) ?_).trans ?_
  · intro s _
    rw [Real.norm_of_nonneg (h4_nonneg _)]
    exact h4_le B _
  · simp only [intervalIntegral.integral_add hi hc, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, elapsed, le_refl]

/-- Surjectivity does not require a global solution at this datum. -/
theorem unbounded (f : Smooth) (M : ℝ) : ∃ b ∈ times α f, M < elapsed hα hu B f b := by
  by_contra! h
  have hm := maximal hα hu f
  have htop : lifetime α f.val ≠ ⊤ := by
    intro he
    have hb : |M| + 1 ∈ times α f :=
      ⟨by positivity, by rw [he]; exact ENNReal.ofReal_lt_top⟩
    exact (lt_add_one |M|).not_ge (((le_elapsed hα hu B hb).trans (h _ hb)).trans (le_abs_self M))
  let R := (lifetime α f.val).toReal
  have hr : 0 < R := ENNReal.toReal_pos hm.positive.ne' htop
  have he : ENNReal.ofReal R = lifetime α f.val := ENNReal.ofReal_toReal htop
  have hv (x : ℝ) (hx : x ∈ Ico 0 R) : x ∈ times α f :=
    ⟨hx.1, ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hx.2).trans_eq he⟩
  obtain ⟨b, _, hb, hlim⟩ := exists_seq_strictMono_tendsto' hr
  have hvb (n : ℕ) := hv _ (Ioo_subset_Ico_self (hb n))
  have hi : IntegrableOn (fun s => h4 (path hα hu f s)) (Ioc 0 R) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
      (I := M + R * |B|) (fun n => ?_) hlim (Eventually.of_forall fun n => ?_)
    · exact ((h4_continuousOn hα hu (hvb n)).intervalIntegrable_of_Icc (hb n).1.le).1
    · exact (integral_h4_bound hα hu B (hvb n)).trans (add_le_add (h _ (hvb n))
        (mul_le_mul_of_nonneg_right (hb n).2.le (abs_nonneg _)))
  have hd := Wiener.h4_divergence hα hu (fun s hs => slice hα hu (hv s hs))
    (diverges hα hu f he.symm)
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc] at hd
  exact hi.lintegral_lt_top.ne hd

theorem onto (f : Smooth) (ht : 0 ≤ t) : ∃ s ∈ times α f, elapsed hα hu B f s = t := by
  obtain ⟨b, hb, hbt⟩ := unbounded hα hu B f t
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hb.1 (elapsed_continuousOn hα hu B hb)
    (show t ∈ Icc (elapsed hα hu B f 0) (elapsed hα hu B f b) from
      ⟨(elapsed_zero hα hu B f).trans_le ht, hbt.le⟩)
  exact ⟨s, earlier hb hs, he⟩

/-- Physical time at a prescribed clock reading. For negative readings this
is the constant zero extension, used only to express joint continuity. -/
def sigma (f : Smooth) (t : ℝ) : ℝ := (onto hα hu B f (le_max_left 0 t)).choose

theorem sigma_mem (f : Smooth) (t : ℝ) : sigma hα hu B f t ∈ times α f :=
  (onto hα hu B f (le_max_left 0 t)).choose_spec.1

theorem elapsed_sigma_max (f : Smooth) (t : ℝ) :
    elapsed hα hu B f (sigma hα hu B f t) = max 0 t :=
  (onto hα hu B f (le_max_left 0 t)).choose_spec.2

theorem elapsed_sigma (f : Smooth) (ht : 0 ≤ t) :
    elapsed hα hu B f (sigma hα hu B f t) = t :=
  (elapsed_sigma_max hα hu B f t).trans (max_eq_right ht)

theorem sigma_elapsed {f : Smooth} (hs : s ∈ times α f) :
    sigma hα hu B f (elapsed hα hu B f s) = s :=
  (strictMonoOn hα hu B f).injOn (sigma_mem hα hu B f _) hs
    (elapsed_sigma hα hu B f (hs.1.trans (le_elapsed hα hu B hs)))

theorem sigma_zero (f : Smooth) : sigma hα hu B f 0 = 0 := by
  simpa only [elapsed_zero] using sigma_elapsed hα hu B (zero_mem hα hu f)

theorem sigma_le (f : Smooth) (ht : 0 ≤ t) : sigma hα hu B f t ≤ t :=
  (le_elapsed hα hu B (sigma_mem hα hu B f t)).trans_eq (elapsed_sigma hα hu B f ht)

theorem sigma_strictMonoOn (f : Smooth) : StrictMonoOn (sigma hα hu B f) (Ici 0) := by
  intro s hs t ht hst
  rw [← (strictMonoOn hα hu B f).lt_iff_lt (sigma_mem hα hu B f s)
    (sigma_mem hα hu B f t), elapsed_sigma hα hu B f hs, elapsed_sigma hα hu B f ht]
  exact hst

theorem sigma_dist_le (f : Smooth) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (sigma hα hu B f s) (sigma hα hu B f t) ≤ dist s t := by
  simpa only [elapsed_sigma hα hu B f hs, elapsed_sigma hα hu B f ht] using
    dist_le hα hu B (sigma_mem hα hu B f s) (sigma_mem hα hu B f t)

end GsqgSingular.Clock
