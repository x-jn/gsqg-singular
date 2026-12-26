/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.FlowH3
public import GsqgSingular.Local
public import GsqgSingular.SharpSeries
@[expose] public section

/-!
# A logarithmic lower bound on every singular trajectory

The reciprocal order-three bound fixes a universal coefficient in the
Wiener peak and in the integrated growth estimate. Dependence on the
exponent and the datum only enters through the additive constant.
-/

noncomputable section
open Set Real MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Wiener

variable {α t T p s : ℝ} {θ : Path} {f : Field} {u : Velocity}

private theorem energy₃_nonneg (f : Field) :
    0 ≤ hsEnergy 3 (fourier f) :=
  tsum_nonneg fun _ => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _)

theorem h3_rate_sharp (hα : 1 < α) (hu : α < 2) {u : Velocity} {t : ℝ}
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hD : Diverges α θ T) (ht : t ∈ Ico 0 T) :
    1 ≤ 3 * embedding3 α / 2 * (T - t) * Real.sqrt (hsEnergy 3 (fourier (θ t))) := by
  have hp := ht.1.trans_lt ht.2
  have hs (b : ℝ) (hb : 0 < b) (hbT : b < T) : Solves α f b θ u :=
    hm.solves b hb (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hbT).trans_eq hT.symm)
  have hr (b : ℝ) (hb : 0 < b) (hbT : b < T) : UniformDecay.Regular b θ := by
    have h := hs b hb hbT
    exact ⟨hb,h.smooth,h.periodic⟩
  have hn (r : ℝ) (_ : r ∈ Ico 0 T) : 0 ≤ hsEnergy 3 (fourier (θ r)) :=
    tsum_nonneg fun k => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _)
  refine RateLower.scalar (mul_nonneg (by norm_num) (embedding3_nonneg _))
    (fun b hb hbT => (hs b hb hbT).hs_continuous 3) hn ?_ ?_ ht
  · intro r hr'
    obtain ⟨b,hrb,hbT⟩ := exists_between hr'.2
    have h := hs b (hr'.1.trans hrb) hbT
    have hmem : r ∈ Icc 0 b := ⟨hr'.1.le,hrb.le⟩
    refine ⟨_, (h.hs_derivative 3 hmem).hasDerivAt (Icc_mem_nhds hr'.1 hrb),
      ((le_abs_self _).trans (h.hs_rate_three hα hu.le hmem)).trans
      (mul_le_mul_of_nonneg_right ?_ (hn r ⟨hr'.1.le,hr'.2⟩))⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_h3_of_smooth hα hu (Lifetime.slice h hmem)) (by norm_num)
  · intro r hr' M
    obtain ⟨b,hb,hM⟩ := arbitrarily_large hα hu.le hp hr hD hr'.2 (embedding3 α * M)
    rw [max_eq_right hr'.1] at hb
    have h := hs b (hr'.1.trans_lt hb.1) hb.2
    have hsb := Lifetime.slice h (right_mem_Icc.mpr h.positive.le)
    exact ⟨b,hb,lt_of_mul_lt_mul_left (hM.trans_le (le_h3_of_smooth hα hu hsb))
      (embedding3_nonneg _)⟩

theorem h3_peak (hα : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hD : Diverges α θ T) (hp : p < 2 / 3) (hs : s ∈ Ico 0 T) :
    ∃ t ∈ Ioo s T, p < (T-t) * (wiener α (θ t)).toReal := by
  have hpos := hs.1.trans_lt hs.2
  have hsol (b : ℝ) (hb : 0 < b) (hbT : b < T) : Solves α f b θ u :=
    hm.solves b hb (((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hbT).trans_eq hT.symm)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 T) :
      ∃ d, HasDerivAt (fun t => hsEnergy 3 (fourier (θ t))) d r ∧
        d ≤ (3 * (wiener α (θ r)).toReal) * hsEnergy 3 (fourier (θ r)) := by
    obtain ⟨b, hrb, hbT⟩ := exists_between hr.2
    have h := hsol b (hr.1.trans hrb) hbT
    have hr' : r ∈ Icc 0 b := ⟨hr.1.le, hrb.le⟩
    exact ⟨_, (h.hs_derivative 3 hr').hasDerivAt (Icc_mem_nhds hr.1 hrb),
      (le_abs_self _).trans (h.hs_rate_three hα hu.le hr')⟩
  obtain ⟨r, hr, h⟩ := RateLower.peak_scalar (A := fun r => 3 * (wiener α (θ r)).toReal)
    (fun b hb hbT => (hsol b hb hbT).hs_continuous 3)
    (fun _ _ => energy₃_nonneg _) hd
    (fun _ ht => h3_rate_sharp hα hu hm hT hD ht) (show 3 * p < 2 by linarith) hs
  exact ⟨r, hr, by linarith only [h]⟩

theorem h3_integral (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f t θ u) :
    hsEnergy 3 (fourier (θ t)) ≤ hsEnergy 3 (fourier f) *
      exp (3 * ∫ r in (0:ℝ)..t, (wiener α (θ r)).toReal) := by
  have hc := continuousOn hα hu (show UniformDecay.Regular t θ from
    ⟨h.positive, h.smooth, h.periodic⟩)
  have hg := Lifetime.gronwall h.positive.le (h.hs_continuous 3)
    ((continuousOn_const (c := (3:ℝ))).mul hc) (by
      intro r hr
      have hr' := Ioo_subset_Icc_self hr
      exact ⟨_, (h.hs_derivative 3 hr').hasDerivAt (Icc_mem_nhds hr.1 hr.2),
        (le_abs_self _).trans (h.hs_rate_three hα hu hr')⟩)
  simp only [Pi.mul_apply,h.initial,intervalIntegral.integral_const_mul] at hg
  exact hg

private theorem charge_scalar {K y A E I : ℝ}
    (hK : 0 ≤ K) (hy : 0 < y) (hA : 0 ≤ A)
    (h₁ : 1 ≤ K * y * Real.sqrt E) (h₂ : E ≤ A * exp (3 * I)) :
    0 < K * Real.sqrt A ∧ log (1/y) ≤ log (K * Real.sqrt A) + (3/2)*I := by
  have hr : Real.sqrt E ≤ Real.sqrt A * exp ((3/2)*I) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hA, sq (exp _), ← exp_add]
    exact h₂.trans_eq (by congr 2; ring)
  have h : 1/y ≤ K * Real.sqrt A * exp ((3/2)*I) := by
    rw [div_le_iff₀ hy]
    exact (h₁.trans (mul_le_mul_of_nonneg_left hr (by positivity))).trans_eq (by ring)
  have hp := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h) (exp_pos _).le
  refine ⟨hp,?_⟩
  have hh := log_le_log (by positivity) h
  rwa [log_mul hp.ne' (exp_pos _).ne',log_exp] at hh

/-- The time integral is an ordinary interval integral of a finite
continuous function on every closed interval strictly before T. -/
theorem log_charge (hα : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hD : Diverges α θ T) (ht : t ∈ Ioo 0 T) :
    let A := 3 * embedding3 α / 2 * Real.sqrt (hsEnergy 3 (fourier f))
    0 < A ∧
    (∀ r ∈ Icc 0 t, wiener α (θ r) ≠ ⊤) ∧
    IntervalIntegrable (fun r => (wiener α (θ r)).toReal) volume 0 t ∧
    log (1/(T-t)) ≤ log A + (3/2) * ∫ r in (0:ℝ)..t, (wiener α (θ r)).toReal := by
  have h := hm.solves t ht.1 (((ENNReal.ofReal_lt_ofReal_iff
    (ht.1.trans ht.2)).mpr ht.2).trans_eq hT.symm)
  have hk : 0 ≤ 3 * embedding3 α / 2 := by
    have := embedding3_nonneg α
    positivity
  obtain ⟨hp,he⟩ := charge_scalar hk (sub_pos.mpr ht.2) (energy₃_nonneg f)
    (h3_rate_sharp hα hu hm hT hD (show t ∈ Ico 0 T from ⟨ht.1.le,ht.2⟩))
    (h3_integral hα hu.le h)
  have hc := continuousOn hα hu.le (show UniformDecay.Regular t θ from
    ⟨h.positive,h.smooth,h.periodic⟩)
  refine ⟨hp,fun _ hr => finite hα hu.le (Lifetime.slice h hr),?_,he⟩
  exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht.1.le])

end GsqgSingular.Wiener
