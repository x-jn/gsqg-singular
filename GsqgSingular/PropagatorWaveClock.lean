module

public import GsqgSingular.PropagatorWaveLift
public import GsqgSingular.HyperplaneClock

@[expose] public section

/-! # Principal-wave bounds at the physical time scale

The large parameter is chosen before the tuning frequency, the clock
and its starting time. The constants below do not depend on the
solution of the time-change problem.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal.VerticalJet
open Band (Scales density kc)
open Hyperplane (Schedule Tuned FullGraph WaveBounds scaleQ scaleMu scaleQ_pos scaleQ_ge_one
  scaleQ_tendsto radius wave_tail clockSchedule clock_bound clock_close clock_join scale_duration)
open FirstScale (duration)

variable {α ε a R c₀ l L : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)] (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

include σ w in
private theorem duration_pay (hl : Tuned (density φ) (α-1) R (scaleMu L) l)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hL : 1 ≤ L)
    (hb : 2*c₀/(3/4*kc (density φ) (α-1) 0) ≤ L) :
    0 - -2*duration c₀ l L ≤ L^42 := by
  have h₀ := zero_lt_one.trans_le hL
  have hk := Band.kc_pos σ w.bump.profile le_rfl (Band.Bstar_pos σ w.bump.profile)
  have hd := (FirstScale.duration_bounds h₀ hc.1 (by positivity) hl.lower hl.upper).2
  have hp := mul_le_mul_of_nonneg_right hb (pow_nonneg h₀.le 41)
  rw [div_mul_eq_mul_div,mul_assoc 2 c₀,mul_div_assoc,← pow_succ'] at hp
  linarith only [hd,hp]

include σ in
theorem wave_clock (M : ℕ) (E G : ℝ) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ L : ℝ in atTop, ∀ {l : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) l →
      ∀ {a : ℝ} {lam B : ℝ → ℝ}
        (v : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B),
        let S := clockSchedule v (scaleQ_pos L)
        let T := duration c₀ l L
        let Q := scaleQ L
        let ρ := radius (l*scaleMu L) ((L^78)⁻¹)
        ∀ {x₀ g : Jet (domain ε) M} {X : ℝ → Jet (domain ε) M}
          {Y : ℝ → FullGraph (density φ)},
        Solves (w.jetField S M 1) 0 a 0 a x₀ X →
        w.graphMatrix M (l,0) g = (l*scaleMu L) • g →
        ‖g‖ ≤ G → ‖w.embed M g‖ ≤ Real.sqrt 2 →
        WaveBounds a (-2*T) (-T) Q (Q^(30*⌈E⌉₊+200)) ρ (w.embed M g) Y →
        (∀ t ∈ Icc a 0, w.embed M (X t) = Y t) →
        ‖x₀‖ ≤ Q^(traceDegree α M ⌈E⌉₊) * ‖Y a‖ →
        WaveJetBounds a (-2*T) (-T) Q (waveDegree α M ⌈E⌉₊) ρ g X := by
  let k₀ := kc (density φ) (α-1) 0
  have hk : 0 < k₀ := Band.kc_pos σ w.bump.profile le_rfl (Band.Bstar_pos σ w.bump.profile)
  obtain ⟨C,hC,hres⟩ := w.speed_estimate M
  obtain ⟨D,hD,hslope⟩ := w.wave_slope M
    (show 0 ≤ k₀+1 by positivity) zero_le_one
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop C,eventually_ge_atTop (k₀+1),
    eventually_ge_atTop (2*c₀/(3/4*k₀)),scaleQ_tendsto.eventually_ge_atTop 4,
    scaleQ_tendsto.eventually_ge_atTop C,scaleQ_tendsto.eventually_ge_atTop (1+G),
    wave_pay_source D G,wave_pay_jet (jetPower α M 1 42),
    wave_tail (waveDegree α M ⌈E⌉₊+1) hc.1] with L hL hCL hKL hb hq hcq hgq hs hj ht
  intro l hl a lam B v S T Q ρ x₀ g X Y hsol he hg hgn henergy hXY hi
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hL₀ := zero_lt_one.trans_le hL₁
  have hl₀ := hl.pos σ w.bump.profile
  have hT : 0 < T := (scale_duration hl₀ hL₁ hc).1
  have hr : 0 < (L^78)⁻¹ := by positivity
  have hη : 0 ≤ (Real.sqrt Q)⁻¹ := by positivity
  have hη' : (Real.sqrt Q)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (scaleQ_ge_one L))
  have hp : -2*T ∈ Icc a 0 := ⟨v.start.le,by linarith only [hT]⟩
  have hclose (r : ℝ) (hr' : r ∈ Icc (-2*T) 0) :
      |S.lam r-l| + S.shear r ≤ (Real.sqrt Q)⁻¹ := clock_close v (scaleQ_pos L) r hr'
  have hw (r : ℝ) (hr' : r ∈ Icc (-2*T) 0) : S.lam r ≤ k₀+1 ∧ S.shear r ≤ 1 := by
    have h₁ := (hclose r hr').trans hη'
    have h₂ := S.shear_nonneg _ (Icc_subset_Icc_left hp.1 hr')
    have h₃ : l ≤ k₀ := hl.upper
    exact ⟨by linarith only [h₁,h₂,h₃,le_abs_self (S.lam r-l)],
      (le_add_of_nonneg_left (abs_nonneg _)).trans h₁⟩
  have hlong : 0-a ≤ Q^2 := by rw [zero_sub]; exact (neg_le_abs a).trans v.length
  have hpay : D*(Real.sqrt Q)⁻¹*‖g‖*L^42 ≤ Q^(-(1/3):ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
      (mul_nonneg hD.le hη)) (pow_nonneg hL₀.le 42)).trans hs
  exact w.wave_jets ⌈E⌉₊ hres hslope hq hL ⟨hC.le,hCL⟩ hcq hD.le hη hKL
    ⟨hl₀.le,hl.upper.trans (le_add_of_nonneg_right zero_le_one)⟩
    (mul_nonneg hl₀.le hl.small.1.le) hr hp (clock_join hl₀ hL₁ hc)
    (w.duration_pay σ hl hc hL₁ hb) hw hclose hlong
    (clock_bound v (scaleQ_ge_one L) hT.le) hsol he
    ((add_le_add le_rfl hg).trans hgq) hgn henergy hXY hi hpay hj (ht hl₀ hr)

end GsqgSingular.Propagator.StripProfile
