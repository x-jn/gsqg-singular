module

public import GsqgSingular.HyperplaneScale

@[expose] public section

/-!
# `ev:select` at the large parameter L

The constants multiplying the near-window forcing and the high-frequency
late data are profile constants. The exponent of Q can be chosen explicitly
from a natural-number upper bound on the coefficient exponent.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Filter Set GsqgSingular.Propagator
open Band (Scales Profile)

theorem TwoBounds.mono {E : Type*} [NormedAddCommGroup E] {a e t V D D' I J : ℝ}
    {ρ : ℝ → ℝ} {X : ℝ → Pair E} (h : TwoBounds a e t V D I J ρ X)
    (hi : 0 ≤ I) (hj : 0 ≤ J) (hρ : ∀ r, 0 < ρ r) (hd : D ≤ D') :
    TwoBounds a e t V D' I J ρ X := by
  constructor
  · intro r hr
    have := hρ e
    exact (h.early r hr).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  · intro r hr
    have := hρ e
    have := hρ r
    exact (h.late r hr).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (by positivity)))

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε : ℝ}

/-- The two bounds of the proposition for every positive low harmonic.
The perturbation inequality and the simultaneous A and H bounds have
both been discharged. -/
theorem select_large (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      let Q := scaleQ L
      let μ := scaleMu L
      ∀ {a e t l k r₀ I J : ℝ}
        {w : Schedule a t ((Q ^ 3)⁻¹)} {P : Graph ν →L[ℝ] Graph ν}
        {Y : Graph ν} {F : ℝ → Graph ν}
        (v : Window ν q R L μ l k (Real.sqrt Q)⁻¹ r₀ e w P Y),
        t - a ≤ Q ^ 2 → (∀ r ∈ Icc a t, w.lam r + w.shear r ≤ Q ^ n) →
        ∀ hF : IntervalIntegrable F volume a t, 0 ≤ I → 0 ≤ J →
          (∀ᵐ r, r ∈ Icc a e → ‖F r‖ ≤ I) →
          StarSource (l*k) (radius (l*μ) r₀) e t J F →
          TwoBounds a e t (C * cost L μ k) (Q ^ (30*n+200))
            I J (radius (l*μ) r₀) (v.path s p hF) := by
  obtain ⟨C,D,G,hC,_,hG,hsel⟩ := select s p
  obtain ⟨M,hM,hu⟩ := uniform_bounds s p
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [scaleQ_tendsto.eventually_ge_atTop 6,scaleQ_tendsto.eventually_ge_atTop M,
    scaleQ_tendsto.eventually_ge_atTop G,scaleQ_tendsto.eventually_ge_atTop C,
    scaleQ_large 82,cost_small C D] with L hQ hm hg hc hpow hsmall
  intro Q μ a e t l k r₀ I J w P Y F v hlen hw hF hi hj hI hJ
  have hQ₀ : 0 < Q := scaleQ_pos L
  have hδ : 0 < (Q ^ 3)⁻¹ := by positivity
  have hB := hu w v.freq.1.le hδ (4 * Q ^ n) (Q ^ n) (by positivity) (by positivity)
    (fun r hr => by
      rw [mul_comm (4:ℝ)]
      exact mul_le_mul ((le_add_of_nonneg_right (w.shear_nonneg _ hr)).trans (hw _ hr))
        (v.freq.2.trans (by norm_num)) v.freq.1.le (by positivity))
    (fun r hr => (le_add_of_nonneg_left (w.lam_nonneg _ hr)).trans (hw _ hr))
  have h := hsel v hB (hsmall k) hF hi hj hI hJ
  have hv : cost L μ k ∈ Icc (0:ℝ) Q :=
    ⟨(cost_pos (zero_lt_one.trans_le v.large) v.tuned.small.1 k).le,
      (cost_scale v.large k).trans hpow⟩
  have htr := transfer_power hQ ⟨zero_le_one.trans hM,hm⟩ ⟨hG.le,hg⟩ ⟨hC.le,hc⟩ hv
    v.join hlen n
  exact h.mono hi hj (radius_pos v.pos _) htr

/-- The selected-scale hypotheses are satisfiable at all sufficiently large L. -/
theorem wave_large (s : Scales q R ε) (p : Profile ε ν) :
    ∀ᶠ L : ℝ in atTop, ∃ l, Tuned ν q R (scaleMu L) l ∧
      Band.tauSq ν q l 0 = scaleMu L ^ 2 ∧ Band.sigma ν q l 0 = l * scaleMu L ∧
      ∃ x y : Band.Space ν, inner ℝ (Band.e ν) x = 1 ∧ Band.Mode ν q l 0 (scaleMu L) x y := by
  obtain ⟨μ₀,hμ₀,h⟩ := tuned_wave s p
  filter_upwards [scaleMu_small.eventually (Ioo_mem_nhdsGT hμ₀)] with L hL
  exact h _ hL

/-- The two high-frequency operator bounds on the whole interval and on
the late interval. These are the two inputs of `Propagator.split_estimate`. -/
theorem high_large (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {a e t δ k : ℝ} (w : Schedule a t δ)
      (hk : 0 ≤ k), 7 / 2 < k → 3 / 4 * Band.kc ν q 0 ≤ w.lam t →
      e ∈ Icc a t → w.shear a ≤ scaleQ L ^ n → w.shear e ≤ 1 →
      (∀ r ∈ Icc a t, ∀ u ∈ Icc r t,
        ‖flow (w.evolution s p hk).contA r u‖ ≤ scaleQ L ^ (n+1)) ∧
      (∀ r ∈ Icc e t, ∀ u ∈ Icc r t, ‖flow (w.evolution s p hk).contA r u‖ ≤ C) := by
  obtain ⟨c,C,hc,hC,h⟩ := high_windows s p
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨Real.sqrt ((C + 5/4 * 1) / c),by positivity,?_⟩
  filter_upwards [scaleQ_tendsto.eventually_ge_atTop 1,
    scaleQ_tendsto.eventually_ge_atTop ((C + 5 / 4) / c)] with L hQ hq
  intro a e t δ k w hk hhigh hl he ha ht
  refine ⟨?_, h w hk hhigh hl _ he 1 ht⟩
  have hp : 1 ≤ scaleQ L ^ n := one_le_pow₀ hQ
  have hratio : (C + 5 / 4 * scaleQ L ^ n) / c ≤ scaleQ L ^ (n+1) := by
    rw [pow_succ,mul_comm (scaleQ L ^ n)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (zero_le_one.trans hp))
    conv_rhs => rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hc.le
    linarith only [le_mul_of_one_le_right hC₀.le hp]
  intro r hr u hu
  refine (h w hk hhigh hl _ (left_mem_Icc.mpr (he.1.trans he.2)) _ ha r hr u hu).trans
    ((Real.sqrt_le_sqrt hratio).trans ?_)
  exact Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ hQ))

end GsqgSingular.Hyperplane
