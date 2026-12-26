module

public import GsqgSingular.HyperplaneLarge
public import GsqgSingular.TimeChange
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Passing from the physical clock to the Hamiltonian schedule

The coefficient estimates from the stretching-frame clock are a.e.
The shear increment is integrated on closed subintervals, and continuity
gives the bound on the two coefficients at all points, including s₀.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Filter Set GsqgSingular.Propagator
open Band (Scales Profile)
open FirstScale (growth duration)

variable {a Q S l E L k e c₀ : ℝ} {lam B : ℝ → ℝ}

/-- No differentiation of the operator family is used here. -/
def clockSchedule (h : TimeChange.Evolution a Q S l E lam B) (hQ : 0 < Q) :
    Schedule a 0 ((Q ^ 3)⁻¹) where
  lam := lam
  shear := B
  lam_nonneg _ hr := (h.pos _ hr).1.le
  shear_nonneg _ hr := (h.pos _ hr).2.le
  cont_lam := by
    obtain ⟨_,_,hc,_⟩ := h.lip
    exact hc.continuousOn
  cont_shear := by
    obtain ⟨_,_,_,hc⟩ := h.lip
    exact hc.continuousOn
  antitone := h.monotone.1
  rate := by positivity
  drop := by
    obtain ⟨_,_,_,hB⟩ := h.lip
    have hd : ∀ᵐ r ∂volume, r ∈ Icc a 0 → ∃ d : ℝ,
        HasDerivWithinAt B d (Icc a 0) r ∧ d ≤ -((Q ^ 3)⁻¹) := by
      filter_upwards [h.bounds] with r hr
      intro hr'
      obtain ⟨_,d,_,hd,_,hle,_⟩ := hr hr'
      rw [Real.rpow_neg hQ.le, show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at hle
      exact ⟨d,hd,by linarith only [hle]⟩
    intro r hr u hu hru
    linarith only [ShearRegularity.increment_of_ae hB hd hr hu hru]

theorem clock_bound (h : TimeChange.Evolution a Q S l E lam B) (hQ : 1 ≤ Q)
    (hS : 0 ≤ S) (r : ℝ) (hr : r ∈ Icc a 0) : lam r + B r ≤ Q ^ ⌈E⌉₊ := by
  have ha : a < 0 := by linarith only [hS,h.start]
  obtain ⟨_,_,hl,hb⟩ := h.lip
  have hc : ContinuousOn (fun r => lam r + B r) (Icc a 0) := hl.continuousOn.add hb.continuousOn
  have heq : (fun r => max (lam r + B r) (Q ^ E)) =ᵐ[volume.restrict (Icc a 0)]
      (fun _ => Q ^ E) := by
    filter_upwards [ae_restrict_of_ae h.bounds,ae_restrict_mem measurableSet_Icc] with u hu hu'
    obtain ⟨x,y,_,_,_,_,hxy⟩ := hu hu'
    exact max_eq_right (by linarith only [hxy,abs_nonneg x,abs_nonneg y])
  have he := Measure.eqOn_Icc_of_ae_eq volume ha.ne heq
    (hc.sup (continuousOn_const (c := Q ^ E))) continuousOn_const hr
  refine (le_max_left _ _).trans (he.trans_le ?_)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hQ (Nat.le_ceil _)

theorem clock_close (h : TimeChange.Evolution a Q S l E lam B) (hQ : 0 < Q)
    (r : ℝ) (hr : r ∈ Icc (-2*S) 0) :
    |lam r - l| + B r ≤ (Real.sqrt Q)⁻¹ := by
  have hc := h.terminal r hr
  rwa [Real.rpow_neg hQ.le,← Real.sqrt_eq_rpow] at hc

theorem scaleQ_ge_one (L : ℝ) : 1 ≤ scaleQ L := Real.one_le_exp (sq_nonneg _)

theorem growth_eq (l L : ℝ) : growth l L = l * scaleMu L := div_eq_mul_inv _ _

theorem scale_duration (hl : 0 < l) (hL : 1 ≤ L) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    0 < duration c₀ l L ∧ duration c₀ l L ≤ L / (l * scaleMu L) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hc₀ := hc.1
  rw [duration,growth_eq]
  unfold scaleMu
  exact ⟨by positivity,div_le_div_of_nonneg_right (mul_le_of_le_one_left hL₀.le hc.2)
    (by positivity)⟩

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}
variable {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}

/-- The short interval may start anywhere on the last double window.
The value `e = -duration c₀ l L` gives the prescribed point sₑ. -/
theorem clock_window (s : Scales q R ε) (p : Profile ε ν)
    (v : Tuned ν q R (scaleMu L) l) (hL : 1 ≤ L) (hc : c₀ ∈ Ioc (0:ℝ) 1)
    (h : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B)
    (he : e ∈ Icc (-2 * duration c₀ l L) 0)
    (hk : k ∈ Ioc (0:ℝ) (7/2)) (hw : Choice ν q (l*k) (l*scaleMu L) P Y) :
    Window ν q R L (scaleMu L) l k (Real.sqrt (scaleQ L))⁻¹ ((L ^ 78)⁻¹) e
      (clockSchedule h (scaleQ_pos L)) P Y := by
  have hL₀ := zero_lt_one.trans_le hL
  have hQ := scaleQ_pos L
  refine ⟨v,hL,hk,hw,by positivity,⟨h.start.le.trans he.1,he.2⟩,?_,h.final,
    ⟨by positivity, inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (scaleQ_ge_one L))⟩,?_⟩
  · rw [mul_div_assoc]
    linarith only [he.1,(scale_duration (v.pos s p) hL hc).2]
  · exact fun r hr => clock_close h hQ r (Icc_subset_Icc_left he.1 hr)

theorem clock_join (hl : 0 < l) (hL : 1 ≤ L) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    -duration c₀ l L ∈ Icc (-2 * duration c₀ l L) 0 := by
  have hd := (scale_duration hl hL hc).1
  constructor <;> linarith only [hd]

/-- `ev:I` and `ev:J` from the actual coefficients of `ev:clock`. The
choice of frozen projection and normal is made before the clock is given. -/
theorem clock_select (s : Scales q R ε) (p : Profile ε ν) (E : ℝ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      ∀ {l k : ℝ}, Tuned ν q R (scaleMu L) l → k ∈ Ioc (0:ℝ) (7/2) →
      ∃ P Y, Choice ν q (l*k) (l*scaleMu L) P Y ∧
        ∀ {a c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
        ∀ h : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B,
        ∃ v : Window ν q R L (scaleMu L) l k (Real.sqrt (scaleQ L))⁻¹ ((L ^ 78)⁻¹)
            (-duration c₀ l L) (clockSchedule h (scaleQ_pos L)) P Y,
          ∀ {F : ℝ → Graph ν} {I J : ℝ} (hF : IntervalIntegrable F volume a 0),
            0 ≤ I → 0 ≤ J → (∀ᵐ r, r ∈ Icc a (-duration c₀ l L) → ‖F r‖ ≤ I) →
            StarSource (l*k) (radius (growth l L) ((L ^ 78)⁻¹)) (-duration c₀ l L) 0 J F →
            TwoBounds a (-duration c₀ l L) 0 (C * cost L (scaleMu L) k)
              (scaleQ L ^ (30*⌈E⌉₊+200)) I J (radius (growth l L) ((L ^ 78)⁻¹)) (v.path s p hF) := by
  obtain ⟨C,hC,hs⟩ := select_large s p ⌈E⌉₊
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hs] with L hL hsel
  intro l k v hk
  obtain ⟨P,Y,hw⟩ := choice_exists s p (mul_pos (v.pos s p) hk.1) (l * scaleMu L)
  refine ⟨P,Y,hw,?_⟩
  intro a c₀ lam B hc h
  have hd := (scale_duration (v.pos s p) hL hc).1
  have he := clock_join (v.pos s p) hL hc
  have z := clock_window s p v hL hc h he hk hw
  refine ⟨z,?_⟩
  intro F I J hF hi hj hI hJ
  have hlen : 0 - a ≤ scaleQ L ^ 2 := by
    rw [zero_sub]
    exact (neg_le_abs a).trans h.length
  rw [growth_eq] at hJ ⊢
  exact hsel z hlen (clock_bound h (scaleQ_ge_one L) hd.le) hF hi hj hI hJ

/-- Both high-frequency forward bounds on the intervals fixed by the clock. -/
theorem clock_high (s : Scales q R ε) (p : Profile ε ν) (E : ℝ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {a c₀ l k : ℝ} {lam B : ℝ → ℝ},
      Tuned ν q R (scaleMu L) l → c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ (h : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B) (hk : 0 ≤ k),
      7 / 2 < k →
      let A := ((clockSchedule h (scaleQ_pos L)).evolution s p hk).contA
      (∀ r ∈ Icc a 0, ∀ u ∈ Icc r 0, ‖flow A r u‖ ≤ scaleQ L ^ (⌈E⌉₊+1)) ∧
      (∀ r ∈ Icc (-duration c₀ l L) 0, ∀ u ∈ Icc r 0, ‖flow A r u‖ ≤ C) := by
  obtain ⟨C,hC,hs⟩ := high_large s p ⌈E⌉₊
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hs] with L hL hsel
  intro a c₀ l k lam B v hc h hk hhigh
  have hd := (scale_duration (v.pos s p) hL hc).1
  have he := clock_join (v.pos s p) hL hc
  have he' : -duration c₀ l L ∈ Icc a 0 := ⟨h.start.le.trans he.1,he.2⟩
  have ha := left_mem_Icc.mpr (he'.1.trans he'.2)
  refine hsel (clockSchedule h (scaleQ_pos L)) hk hhigh (v.lower.trans_eq h.final.symm) he' ?_ ?_
  · exact (le_add_of_nonneg_left (h.pos _ ha).1.le).trans
      (clock_bound h (scaleQ_ge_one L) hd.le a ha)
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((clock_close h (scaleQ_pos L) _ he).trans
        (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (scaleQ_ge_one L))))

end GsqgSingular.Hyperplane
