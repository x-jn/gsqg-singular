/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SharpTrainCritical

@[expose] public section

/-!
# Weighted critical moments at finite maximal time

The density is ((T−t)√X‖θ‖_{H^(1+α)})^p dX/X, with X = log(1/(T−t)).
All moments have the same explicit lower bound after taking the p-th
root of their logarithmic average.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology ENNReal
namespace GsqgSingular.SharpTrain

variable {α T a b t p : ℝ} {f : Field} {θ : Path} {u : Velocity}

def momentDensity (α p T : ℝ) (θ : Path) (t : ℝ) :=
  (critical α (θ t) * √(logTime T t) / (1/(T-t))) ^ p * ((1/(T-t))/logTime T t)

def momentIntegral (α p T a : ℝ) (θ : Path) (t : ℝ) :=
  ∫ r in a..t, momentDensity α p T θ r

private theorem logTime_mono (hat : a ≤ t) (ht : t < T) :
    logTime T a ≤ logTime T t :=
  log_le_log (one_div_pos.mpr (sub_pos.mpr (hat.trans_lt ht)))
    (one_div_le_one_div_of_le (sub_pos.mpr ht) (sub_le_sub_left hat T))

theorem moment_continuous (hu : α ≤ 2) (hp : 1 ≤ p)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (ha : a ∈ Ico 0 T) (hx : 1 ≤ logTime T a) (hb : b ∈ Ioo a T) :
    ContinuousOn (momentDensity α p T θ) (Icc a b) := by
  have hc := (critical_regular hu hm hT
    (show b ∈ Ioo 0 T from ⟨ha.1.trans_lt hb.1,hb.2⟩)).2.1.mono (Icc_subset_Icc_left ha.1)
  have h₁ (t : ℝ) (ht : t ∈ Icc a b) : 0 < T-t := sub_pos.mpr (ht.2.trans_lt hb.2)
  have h₂ (t : ℝ) (ht : t ∈ Icc a b) : 0 < logTime T t :=
    zero_lt_one.trans_le (hx.trans (logTime_mono ht.1 (ht.2.trans_lt hb.2)))
  have hw : ContinuousOn (fun t => 1/(T-t)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun t ht => (h₁ t ht).ne')
  have hl : ContinuousOn (logTime T) (Icc a b) := hw.log
    (fun t ht => (one_div_pos.mpr (h₁ t ht)).ne')
  exact (((hc.mul hl.sqrt).div hw (fun t ht => (one_div_pos.mpr (h₁ t ht)).ne')).rpow_const
    (fun _ _ => Or.inr (zero_lt_one.trans_le hp).le)).mul (hw.div hl (fun t ht => (h₂ t ht).ne'))

theorem moment_regular (hu : α ≤ 2) (hp : 1 ≤ p)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (ha : a ∈ Ico 0 T) (hx : 1 ≤ logTime T a) (ht : t ∈ Ioo a T) :
    IntervalIntegrable (momentDensity α p T θ) volume a t ∧
    HasDerivAt (momentIntegral α p T a θ) (momentDensity α p T θ t) t := by
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have hc := moment_continuous hu hp hm hT ha hx (show b ∈ Ioo a T from ⟨ht.1.trans htb,hb⟩)
  have hi : IntervalIntegrable (momentDensity α p T θ) volume a t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact hc.mono (Icc_subset_Icc_right htb.le)
  exact ⟨hi,intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht.1,htb⟩)
    (hc.continuousAt (Icc_mem_nhds ht.1 htb))⟩

private theorem moment_tangent {c z : ℝ} (hc : 0 < c) (hp : 1 ≤ p) (hz : 0 ≤ z) :
    c^p + (p*c^p/c)*(z-c) ≤ z^p := by
  have h := one_add_mul_self_le_rpow_one_add (s := z/c-1)
    (by linarith only [div_nonneg hz hc.le]) hp
  rw [show 1+(z/c-1) = z/c by ring, Real.div_rpow hz hc.le,le_div_iff₀
    (rpow_pos_of_pos hc _)] at h
  exact le_trans (le_of_eq (by field_simp)) h

private theorem weighted_comparison {c x w y d : ℝ} (hc : 0 < c) (hp : 1 ≤ p)
    (hx : 0 < x) (hw : 0 < w) (hy : 0 ≤ y) (hd : d ≤ y/√x - c*(w/x)) :
    (p*c^p/c)*d + c^p*(w/x) - (y*√x/w)^p * (w/x) ≤ 0 := by
  have hp' := zero_lt_one.trans_le hp
  have h := moment_tangent hc hp (show 0 ≤ y*√x/w by positivity)
  have hs := sqrt_pos.2 hx
  have he : y/√x = (y*√x/w)*(w/x) := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hw.ne']
    field_simp
    simp [sq_sqrt hx.le]
  rw [he] at hd
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ w/x by positivity),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ p*c^p/c by positivity)]

/-- There are admissible positive starting times for the weighted moments. -/
theorem moment_start (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) :
    ∃ a ∈ Ioo 0 T, 1 ≤ logTime T a :=
  ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T from Ioo_mem_nhdsLT
    (ENNReal.ofReal_pos.mp (hm.positive.trans_eq hT))).and
      ((logTime_tendsto T).eventually_ge_atTop 1)).exists

/-- Logarithmic lower bound for every finite real moment p ≥ 1.
For p = 1 this is the integral of the critical norm divided by √X. -/
theorem critical_moment (ha : 1 < α) (hu : α < 2) (hp : 1 ≤ p)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (h₀ : a ∈ Ico 0 T) (hx : 1 ≤ logTime T a) :
    ∃ C, ∀ᶠ t in 𝓝[<] T, IntervalIntegrable (momentDensity α p T θ) volume a t ∧
      criticalConstant α ^ p * log (logTime T t) ≤ momentIntegral α p T a θ t + C := by
  obtain ⟨H,D,hD,hd⟩ := root_motion ha hu hm hT
  obtain ⟨g,hg⟩ := terminal_envelope (H := H) (Y := fun t => critical α (θ t))
    (criticalSlope_pos ha) (criticalFactor_pos hu) hD hd
  let c := criticalConstant α
  have hc : 0 < c := criticalConstant_pos ha hu
  have hp' := zero_lt_one.trans_le hp
  let m := p*c^p/c
  have hm' : 0 < m := by unfold m; positivity
  let G (t) := m*g t + c^p * log (logTime T t) - momentIntegral α p T a θ t
  have h : ∀ᶠ t in 𝓝[<] T, ∃ d, HasDerivAt G d t ∧ d ≤ 0 := by
    filter_upwards [hg,Ioo_mem_nhdsLT h₀.2] with t ht hi
    obtain ⟨d,hg',hb⟩ := ht.2
    have hi' := (moment_regular hu.le hp hm hT h₀ hx hi).2
    have hX := zero_lt_one.trans_le (hx.trans (logTime_mono hi.1.le hi.2))
    have hl := (logTime_derivative hi.2).log hX.ne'
    exact ⟨_,((hg'.const_mul m).add (hl.const_mul (c^p))).sub hi',
      weighted_comparison hc hp hX (one_div_pos.mpr (sub_pos.mpr hi.2))
        (critical_nonneg α (θ t)) hb⟩
  obtain ⟨C,hC⟩ := terminal_cap h
  refine ⟨C,?_⟩
  filter_upwards [hC,hg,Ioo_mem_nhdsLT h₀.2] with t ht hg₀ hi
  refine ⟨(moment_regular hu.le hp hm hT h₀ hx hi).1,?_⟩
  unfold G at ht
  change c^p * log (logTime T t) ≤ _
  linarith only [ht,mul_nonneg hm'.le hg₀.1]

theorem critical_moment_limit (ha : 1 < α) (hu : α < 2) (hp : 1 ≤ p)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (h₀ : a ∈ Ico 0 T) (hx : 1 ≤ logTime T a) :
    ENNReal.ofReal (criticalConstant α ^ p) ≤
      liminf (fun t => ENNReal.ofReal (momentIntegral α p T a θ t / log (logTime T t)))
        (𝓝[<] T) := by
  obtain ⟨C,hC⟩ := critical_moment ha hu hp hm hT h₀ hx
  have ht : Tendsto (fun t => log (logTime T t)) (𝓝[<] T) atTop :=
    tendsto_log_atTop.comp (logTime_tendsto T)
  exact ratio_liminf (U := momentIntegral α p T a θ)
    (rpow_pos_of_pos (criticalConstant_pos ha hu) p) ht ⟨C,hC.mono (fun _ h => h.2)⟩

end GsqgSingular.SharpTrain
