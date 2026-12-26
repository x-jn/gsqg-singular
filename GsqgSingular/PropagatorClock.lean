module

public import GsqgSingular.PropagatorLowWindow
public import GsqgSingular.PropagatorHighBand
public import GsqgSingular.HyperplaneClock

@[expose] public section

/-! # Motion from the physical clock to the two energy estimates

The low-frequency choice is made before seeing the clock and the source.
The constants and the large-L thresholds are uniform over all the
allowed exterior fields, positive harmonics and radius divisors.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory Hyperplane
open Band (Scales Profile)
open FirstScale (growth duration)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)

include σ p in
theorem motion_windows (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {s₀ c₀ f : ℝ} {lam B : ℝ → ℝ},
      Tuned ν q R (scaleMu L) f → c₀ ∈ Ioc (0:ℝ) 1 →
      TimeChange.Evolution s₀ (scaleQ L) (duration c₀ f L) f E lam B →
      let S := duration c₀ f L
      let Q := scaleQ L;
      -S ∈ Icc s₀ 0 ∧ -(Q^2) ≤ s₀ ∧ 0 < S ∧ S ≤ L^41 / (3/4 * Band.kc ν q 0) ∧
      (∀ r ∈ Icc s₀ (-S), lam r ∈ Icc 0 (Q^⌈E⌉₊)) ∧
      (∀ r ∈ Icc (-S) 0, lam r ∈ Icc 0 (2*f)) := by
  let c := 3/4 * Band.kc ν q 0
  have hkc := Band.kc_pos σ p le_rfl (Band.Bstar_pos σ p)
  have hcp : 0 < c := by unfold c; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),scaleQ_tendsto.eventually_ge_atTop ((c⁻¹)^2)]
    with L hL hQ
  intro s₀ c₀ f lam B v hc h S Q
  have hf := v.pos σ p
  have hlo : c ≤ f := v.lower
  have hq : 0 < Q := scaleQ_pos _
  have hsmall : (Real.sqrt Q)⁻¹ ≤ c := by
    have h₀ : c⁻¹ ≤ Real.sqrt Q :=
      (Real.sqrt_sq (inv_nonneg.mpr hcp.le)).symm.le.trans (Real.sqrt_le_sqrt hQ)
    exact (inv_anti₀ (inv_pos.mpr hcp) h₀).trans_eq (inv_inv c)
  obtain ⟨hd,hS⟩ := scale_duration hf hL hc
  have he : -S ∈ Icc s₀ 0 := ⟨h.start.le.trans (clock_join hf hL hc).1,
    neg_nonpos.mpr hd.le⟩
  refine ⟨he,by linarith only [(neg_le_abs s₀).trans h.length],hd,hS.trans ?_,?_,?_⟩
  · calc
      L / (f * scaleMu L) = L^41 / f := by
        have hL₀ := zero_lt_one.trans_le hL
        unfold scaleMu
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg (zero_le_one.trans hL) _) hcp hlo
  · intro r hr
    have hr' := Icc_subset_Icc_right he.2 hr
    exact ⟨(h.pos r hr').1.le,(le_add_of_nonneg_right (h.pos r hr').2.le).trans
      (clock_bound h (scaleQ_ge_one L) hd.le r hr')⟩
  · intro r hr
    have hr' := Icc_subset_Icc_left he.1 hr
    have hclose := clock_close h hq r (Icc_subset_Icc_left (clock_join hf hL hc).1 hr)
    exact ⟨(h.pos r hr').1.le,by linarith only [le_abs_self (lam r - f),hclose,
      (h.pos r hr').2,hsmall,hlo]⟩

/-- The actual low-frequency estimate. Take any integral exponent b
for C₆ above the early loss. The returned choice works for all clocks,
all radius divisors and all Bochner integrable sources. -/
theorem moving_low_clock (M : ℕ) (E : ℝ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      ∀ {f k : ℝ}, Tuned ν q R (scaleMu L) f → k ∈ Ioc (0:ℝ) (7/2) →
      ∃ U Y, Choice ν q (f*k) (f * scaleMu L) U Y ∧
        ∀ {s₀ c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
        ∀ h : TimeChange.Evolution s₀ (scaleQ L) (duration c₀ f L) f E lam B,
        ∃ v : Window ν q R L (scaleMu L) f k (Real.sqrt (scaleQ L))⁻¹ ((L^78)⁻¹)
          (-duration c₀ f L) (clockSchedule h (scaleQ_pos L)) U Y,
        ∀ {G : ℝ → Graph ν} {P a aI : ℝ} {b : ℕ},
          1 ≤ P → 0 ≤ a → 0 ≤ aI → 30*⌈E⌉₊+200 ≤ b →
          ∀ hG : IntervalIntegrable G volume s₀ 0,
          let S := duration c₀ f L
          let Q := scaleQ L
          let ω := Q^b * amplitude (1/L^78) (growth f L) (-S)
          (∀ᵐ r ∂volume.restrict (Icc s₀ (-S)),
            Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
              (Real.sqrt 2 * ‖G r‖) ≤ 2 * ω * aI) →
          (∀ᵐ r ∂volume.restrict (Icc (-S) 0),
            Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
              (Real.sqrt 2 * ‖G r‖) ≤ (1/L^78) * amplitude (1/L^78) (growth f L) r * a) →
          let hi := scaled_integrable (clockSchedule h (scaleQ_pos L)) k (v.join.1.trans v.join.2) hG
          let X := v.path σ p hi
          let V := vSup (-(Q^2)) (movingRadius f P Q S) (energyWeight ω (1/L^78) (growth f L) S)
            M k (fun t => X (max s₀ t))
          0 ≤ V ∧ V ≤ C * linearCost L P k * (1/L^78) * a +
            Q^(30*⌈E⌉₊+200+⌈E⌉₊+b+1) * aI := by
  obtain ⟨D,hD,hsel⟩ := clock_select σ p E
  let F := Band.kc ν q 0
  have hF : 0 < F := Band.kc_pos σ p le_rfl (Band.Bstar_pos σ p)
  have hlow : 0 < lowFactor M F := by unfold lowFactor; positivity
  refine ⟨lowFactor M F * (D+1) * (14*F+2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hsel,motion_windows σ p E,
    scaleQ_tendsto.eventually_ge_atTop (7 * lowFactor M F)] with L hL hsel' hwin hQF
  intro f k hw hk
  obtain ⟨U,Y,hy,hall⟩ := hsel' hw hk
  refine ⟨U,Y,hy,?_⟩
  intro s₀ c₀ lam B hc h
  obtain ⟨v,hv⟩ := hall hc h
  refine ⟨v,?_⟩
  intro G P a aI b hp ha haI hb hG S Q ω hgI hgJ hi X V
  obtain ⟨he,hs,hS,_,hlI,hlJ⟩ := hwin hw hc h
  have hL₀ := zero_lt_one.trans_le hL
  have hq : 0 < Q := scaleQ_pos _
  have hQ : 1 ≤ Q := scaleQ_ge_one _
  have hb' : Q^(30*⌈E⌉₊+200) ≤ Q^b := pow_le_pow_right₀ hQ hb
  have hcore := moving_low (X := X) hk (hw.pos σ p) hw.upper hL hp hq hS he hs
    (by positivity : 0 < 1/L^78) (one_le_pow₀ hQ (n := b)) (by positivity) hb' hD.le
    (by positivity : 0 ≤ Q^⌈E⌉₊) haI ha hlI hlJ hi hgI hgJ
  have hbound : 0 ≤ V ∧ V ≤ lowFactor M F * (D+1) * (14*F+2) * linearCost L P k *
      (1/L^78) * a + lowFactor M F * Q^(30*⌈E⌉₊+200) * (7*Q^⌈E⌉₊) * Q^b * aI := by
    apply hcore
    intro I J hI hJ h₁ h₂
    rw [one_div (L^78)] at h₂ ⊢
    rw [one_div (L^40)]
    exact hv hi hI hJ h₁ h₂
  exact ⟨hbound.1,hbound.2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (moving_low_power hQ hQF) haI))⟩

private theorem clock_high_power {n : ℕ} {L P Q f c : ℝ}
    (hL : 1 ≤ L) (hlq : L ≤ Q) (hp : P ∈ Icc 1 (L^20))
    (hc : 0 < c) (hf : c ≤ f) (hq : 128 / c ≤ Q) :
    128 * P * Q^2 / f * Q^(n+1) * Q^n ≤ Q^(24+2*n) := by
  have hP := zero_lt_one.trans_le hp.1
  have hQ := (zero_lt_one.trans_le hL).trans_le hlq
  have hP' := hp.2.trans (pow_le_pow_left₀ (zero_le_one.trans hL) hlq 20)
  calc
    _ ≤ 128 * P * Q^2 / c * Q^(n+1) * Q^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hc hf) (by positivity)) (by positivity)
    _ = 128 / c * P * Q^2 * Q^(n+1) * Q^n := by ring
    _ ≤ Q * Q^20 * Q^2 * Q^(n+1) * Q^n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hq hP' hP.le hQ.le)
          (by positivity)) (by positivity)) (by positivity)
    _ = _ := by
      rw [show 24+2*n = 23+(n+1)+n by omega,pow_add Q (23+(n+1)) n,pow_add Q 23 (n+1)]
      ring

/-- The high-frequency estimate before using P ≤ L^20 in the late
term. This form supplies exactly the energy row of LinearEstimates. -/
theorem moving_high_clock (M : ℕ) (E : ℝ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      ∀ {s₀ c₀ f : ℝ} {lam B : ℝ → ℝ},
      Tuned ν q R (scaleMu L) f → c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ h : TimeChange.Evolution s₀ (scaleQ L) (duration c₀ f L) f E lam B,
      ∃ hs : s₀ ≤ 0, ∀ {G : ℝ → Graph ν} {k P a aI ω : ℝ},
        P ∈ Icc 1 (L^20) → 0 ≤ a → 0 ≤ aI → 0 < ω →
        ∀ (hk : 7/2 < k) (hG : IntervalIntegrable G volume s₀ 0),
        let S := duration c₀ f L
        let Q := scaleQ L
        (∀ᵐ r ∂volume.restrict (Icc s₀ (-S)),
          Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
            (Real.sqrt 2 * ‖G r‖) ≤ 2 * ω * aI) →
        (∀ᵐ r ∂volume.restrict (Icc (-S) 0),
          Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
            (Real.sqrt 2 * ‖G r‖) ≤ (1/L^78) * amplitude (1/L^78) (growth f L) r * a) →
        let w := clockSchedule h (scaleQ_pos L)
        let X := highPath σ p w (by linarith only [hk] : 0 ≤ k) hs hG
        let V := vSup (-(Q^2)) (movingRadius f P Q S) (energyWeight ω (1/L^78) (growth f L) S)
          M k (fun t => X (max s₀ t))
        X s₀ = 0 ∧ 0 ≤ V ∧ V ≤ C * linearCost L P k * (1/L^78) * a +
          Q^(24+2*⌈E⌉₊) * aI := by
  obtain ⟨D,hD,hsel⟩ := clock_high σ p E
  let c := 3/4 * Band.kc ν q 0
  have hkc := Band.kc_pos σ p le_rfl (Band.Bstar_pos σ p)
  have hcp : 0 < c := by unfold c; positivity
  refine ⟨128 * D / c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hsel,motion_windows σ p E,
    scaleQ_tendsto.eventually_ge_atTop (128 / c),scaleQ_large 1]
    with L hL hsel' hwin hqc hlq
  intro s₀ c₀ f lam B hw hc h
  obtain ⟨he,_,hS,hS',hlI,hlJ⟩ := hwin hw hc h
  have hs := he.1.trans he.2
  refine ⟨hs,?_⟩
  intro G k P a aI ω hp ha haI hω hk hG S Q hgI hgJ w X V
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hf := hw.pos σ p
  have hL₀ := zero_lt_one.trans_le hL
  have hq : 0 < Q := scaleQ_pos _
  have hP := zero_lt_one.trans_le hp.1
  have hg : 0 ≤ growth f L := by unfold growth; positivity
  have hsrc : ∀ᵐ r ∂volume.restrict (Icc s₀ 0),
      Real.sqrt 2 * ‖(w.lam r * k) • G r‖ ≤ w.lam r * k * (Real.sqrt 2 * ‖G r‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (scaled_norm (w.lam_nonneg _ hr) hk₀ (G r)).le
  obtain ⟨hI,hJ⟩ := hsel' hw hc h hk₀ hk
  obtain ⟨h₀,h₁,h₂⟩ := ev_lv_moving (N := fun r => Real.sqrt 2 * ‖G r‖) M hf hP hq hS
    hk hω (by positivity : 0 ≤ 1/L^78) hg (by positivity : 0 ≤ Q^⌈E⌉₊)
    (by positivity : 0 ≤ Q^(⌈E⌉₊+1)) hD.le haI ha he (w.evolution σ p hk₀).contA
    (scaled_integrable w k hs hG) (highPath_solves σ p w hk₀ hs hG) hI hJ hlI hlJ hsrc hgI hgJ
  refine ⟨h₀,h₁,h₂.trans ?_⟩
  rw [add_comm,linearCost_high hL P (by rw [abs_of_nonneg hk₀]; exact hk)]
  rw [pow_one] at hlq
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (clock_high_power hL hlq hp hcp hw.lower hqc) haI)
  calc
    _ ≤ 128 * P * (L^41 / c) * D * (1/L^78) * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS' (by positivity)) hD.le) (by positivity)) ha
    _ = _ := by ring

end GsqgSingular.Propagator
