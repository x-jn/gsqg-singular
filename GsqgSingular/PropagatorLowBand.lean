module

public import GsqgSingular.PropagatorLow
public import GsqgSingular.PropagatorWeights
public import GsqgSingular.HyperplaneShort

@[expose] public section

/-! # Low-frequency source estimates and the first periodic strip

For the real graph G of i ι N the actual forcing is λ k • G. Multiplying
by k cancels the inverse low frequency in the starred norm, including
along arbitrarily fine frequency lattices. On the first strip the
amplitude loss is at most exp(κ₀), since λ_f μ T = λ_f ≤ κ₀.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Hyperplane
open Band (Scales Profile)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k f F L P Q S T r₀ h a s₀ ω aI Λ : ℝ} {M : ℕ}
    {G : ℝ → Pair E} {lam : ℝ → ℝ}

theorem cost_eq (hL : 0 < L) (P : ℝ) (hk : |k| ≤ 7/2) :
    cost L (1/L^40) k = linearCost L P k := by
  rw [cost,ite_eq_left hk,linearCost_low hL P hk]

theorem moving_early_source (hk : k ∈ Ioc 0 (7/2)) (hf : 0 < f) (hp : 0 < P)
    (hQ : 0 < Q) (hS : 0 < S) (he : -S ∈ Icc s₀ 0) (hs : -(Q^2) ≤ s₀)
    (hl : ∀ r ∈ Icc s₀ (-S), lam r ∈ Icc 0 Λ)
    (hg : ∀ᵐ r ∂volume.restrict (Icc s₀ (-S)),
      Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
        (Real.sqrt 2 * ‖G r‖) ≤ 2 * ω * aI) :
    ∀ᵐ r, r ∈ Icc s₀ (-S) → ‖(lam r * k) • G r‖ ≤ (7 * Λ) * ω * aI := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg] with r hgr hr
  have hρ := (movingRadius_bounds hf hp hQ hS (hs.trans he.1)
    (Icc_subset_Icc hs he.2 hr)).1
  have hr₀ : 0 ≤ baseRadius f P / 2 := by unfold baseRadius; positivity
  exact low_source_early (hr₀.trans hρ) ⟨hk.1.le,hk.2⟩ (hl r hr) (hgr hr)

theorem moving_late_source (hk : k ∈ Ioc 0 (7/2)) (hf : 0 < f) (hF : f ≤ F)
    (hp : 0 < P) (hQ : 0 < Q) (hS : 0 < S) (he : -S ∈ Icc s₀ 0) (hs : -(Q^2) ≤ s₀)
    (hl : ∀ r ∈ Icc (-S) 0, lam r ∈ Icc 0 (2*f))
    (hi : IntervalIntegrable (fun r => (lam r * k) • G r) volume s₀ 0)
    (hg : ∀ᵐ r ∂volume.restrict (Icc (-S) 0),
      Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
        (Real.sqrt 2 * ‖G r‖) ≤ r₀ * amplitude r₀ h r * a) :
    StarSource (f*k) (radius h r₀) (-S) 0 ((14*F+2) * r₀ * a)
      (fun r => (lam r * k) • G r) := by
  refine ⟨hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc he) right_mem_uIcc),?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg] with r hgr hr
  have hρ := (movingRadius_bounds hf hp hQ hS (hs.trans he.1)
    (Icc_subset_Icc_left (hs.trans he.1) hr)).1
  have hr₀ : 0 ≤ baseRadius f P / 2 := by unfold baseRadius; positivity
  exact (star_le (mul_pos hf hk.1) _).trans
    (low_source_late (hr₀.trans hρ) hk (hl r hr) hf hF (hgr hr))

/-- The frozen weight can decrease by at most exp(F) on the first strip. -/
theorem first_amplitude {t : ℝ} (hL : 0 < L) (hf : 0 < f) (hF : f ≤ F)
    (hr : 0 < r₀) (ht : t ∈ Icc (-(L^40)) 0) :
    r₀ ≤ Real.exp F * radius (f * (1/L^40)) r₀ t ∧
      radius (f * (1/L^40)) r₀ t ≤ r₀ := by
  have hmin : -(f * (1/L^40) * t) ≤ F := by
    calc
      _ ≤ -(f * (1/L^40) * (-(L^40))) := neg_le_neg
        (mul_le_mul_of_nonneg_left ht.1 (by positivity))
      _ = f := by field_simp
      _ ≤ _ := hF
  refine ⟨?_,amplitude_le hr.le (by positivity : 0 ≤ f * (1/L^40)) ht.2⟩
  rw [radius,mul_left_comm,← Real.exp_add]
  exact le_mul_of_one_le_right hr.le (Real.one_le_exp (by linarith only [hmin]))

theorem first_star (hk : k ∈ Ioc 0 (7/2)) (hf : 0 < f) (hF : f ≤ F)
    (hL : 0 < L) (hp : 0 < P) (hr : 0 < r₀) (ha : 0 ≤ a)
    (hG : IntervalIntegrable G volume (-(L^40)) 0)
    (hg : ∀ᵐ r ∂volume.restrict (Icc (-(L^40)) 0),
      Real.exp (firstRadius f P (L^40) r * k) * (1 + |k|)^M *
        (Real.sqrt 2 * ‖G r‖) ≤ r₀^2 * a) :
    StarSource (f*k) (radius (f*(1/L^40)) r₀) (-(L^40)) 0
      ((14*F+2) * r₀ * a * Real.exp F) (fun r => (f * k) • G r) := by
  refine ⟨hG.smul (f*k),?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg] with r hgr hr'
  have hρ := (firstRadius_bounds hf hp (pow_pos hL _) hr').1
  have hr₀ : 0 ≤ baseRadius f P / 2 := by unfold baseRadius; positivity
  have hfr := hgr hr'
  rw [sq] at hfr
  have hF₀ := hf.trans_le hF
  refine (star_le (mul_pos hf hk.1) _).trans
    ((low_source_late (hr₀.trans hρ) hk ⟨hf.le,by linarith only [hf]⟩ hf hF hfr).trans ?_)
  rw [mul_assoc _ (Real.exp F)]
  exact mul_le_mul_of_nonneg_left (first_amplitude hL hf hF hr hr').1 (by positivity)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}

/-- The first low-frequency branch of ev:lv for the actual frozen
solution. The bound holds for every choice from the spectral construction.
The constant is independent of L, k, the lattice, f and the source. -/
theorem first_low (σ : Scales q R ε) (p : Profile ε ν) (M : ℕ) :
    ∃ C > 0, ∀ {L P f k a : ℝ} {U : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
      {G : ℝ → Graph ν},
      1 ≤ L → Band.kc ν q 0 ≤ L → 1 ≤ P → 0 ≤ a →
      Tuned ν q R (1/L^40) f → k ∈ Ioc (0:ℝ) (7/2) →
      Choice ν q (f*k) (f*(1/L^40)) U Y →
      ∀ hG : IntervalIntegrable G volume (-(L^40)) 0,
        (∀ᵐ r ∂volume.restrict (Icc (-(L^40)) 0),
          Real.exp (firstRadius f P (L^40) r * k) * (1 + |k|)^M *
            (Real.sqrt 2 * ‖G r‖) ≤ (1/L^78)^2 * a) →
        let hA : ContinuousOn (fun _ => atFrequency σ p (f*k) 0) (Icc (-(L^40)) 0) :=
          continuousOn_const
        let X := frozen hA U (hG.smul (f*k))
        let V := vSup (-(L^40)) (firstRadius f P (L^40)) (fun _ => 1/L^78) M k X
        0 ≤ V ∧ V ≤ C * linearCost L P k * (1/L^78) * a := by
  obtain ⟨D,hD,hshort⟩ := short_inverse σ p
  let F := Band.kc ν q 0
  have hF₀ : 0 < F := Band.kc_pos σ p le_rfl (Band.Bstar_pos σ p)
  let K := D * (14*F+2) * Real.exp F
  have hK : 0 < K := by unfold K; positivity
  have hlow : 0 < lowFactor M F := by unfold lowFactor; positivity
  refine ⟨lowFactor M F * K,mul_pos hlow hK,?_⟩
  intro L P f k a U Y G hL hmax hp ha hw hk hU hG hg
  have hL₀ := zero_lt_one.trans_le hL
  have hf := hw.pos σ p
  have hF : f ≤ F := hw.upper
  have hlen : 0 - (-(L^40)) ≤ 2*L / (f*(1/L^40)) := by
    rw [zero_sub,neg_neg,le_div_iff₀ (by positivity)]
    calc
      _ = f := by field_simp
      _ ≤ _ := by linarith only [hF.trans hmax,hL]
  have hr : 0 < 1/L^78 := by positivity
  have ht := pow_pos hL₀ 40
  have hA : ContinuousOn (fun _ => atFrequency σ p (f*k) 0) (Icc (-(L^40)) 0) :=
    continuousOn_const
  have hstar := first_star hk hf hF hL₀ (zero_lt_one.trans_le hp) hr ha hG hg
  have hest := hshort hw hL hk hU hlen hr hA
  rw [cost_eq hL₀ P (by rw [abs_of_pos hk.1]; exact hk.2)] at hest
  refine ev_lv_first_low (X := frozen hA U (hG.smul (f*k))) (C := K) M ⟨hk.1.le,hk.2⟩
    hf hF hp ht hr ?_
  intro r hr'
  have hcost := linearCost_one hL hp k
  have hcost₀ := zero_le_one.trans hcost
  have hN : 0 ≤ (14*F+2) * (1/L^78) * a * Real.exp F := by positivity
  refine (hest _ hN _ hstar r hr').trans ?_
  refine (mul_le_mul_of_nonneg_left (first_amplitude hL₀ hf hF hr hr').2
    (mul_nonneg (mul_nonneg hD.le hcost₀) hN)).trans_eq ?_
  unfold K
  ring

end GsqgSingular.Propagator
