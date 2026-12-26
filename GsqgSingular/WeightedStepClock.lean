/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepWindow
public import GsqgSingular.HyperplaneLarge
public import GsqgSingular.HyperplaneClock

@[expose] public section

/-!
# A nonempty family of physical frequency and clock data

For every singular exponent the frozen profile has a positive mode
at the selected rate. The clock in the example has a strictly
decreasing shear. It verifies the hypotheses of the moving inverse
independently of the construction of clocks from an exterior flow.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane
open Band (Scales density)
open FirstScale (growth duration)
open scoped NNReal

variable {α ε R f Q S E : ℝ} {φ : ℝ → ℝ}

def affineShear (Q t : ℝ) : ℝ := Q^(-3:ℝ) * (1-t)

theorem affine_bounds (hQ : 4 ≤ Q) (hS : 3*S ≤ Q) {t : ℝ}
    (ht : t ∈ Icc (-3*S) 0) :
    0 < affineShear Q t ∧ affineShear Q t ≤ Q⁻¹ := by
  have hQ₀ : 0 < Q := by linarith
  have h3 : Q^(-3:ℝ) = (Q^3)⁻¹ := by
    rw [Real.rpow_neg hQ₀.le,Real.rpow_ofNat]
  have h₁ : 0 < 1-t := by linarith only [ht.2]
  rw [affineShear,h3]
  refine ⟨by positivity,?_⟩
  rw [inv_mul_le_iff₀ (by positivity : 0 < Q^3),
    show Q^3 * Q⁻¹ = Q^2 by field_simp]
  nlinarith only [hS,ht.1,hQ,sq_nonneg (Q-2)]

theorem affine_evolution (hE : 3 ≤ E) (hQ : 4 ≤ Q) (hS : 0 < S) (hSQ : 3*S ≤ Q)
    (hf : 0 < f) (hfQ : f ≤ Q) :
    TimeChange.Evolution (-3*S) Q S f E (fun _ => f) (affineShear Q) := by
  have hQ₁ : 1 ≤ Q := by linarith
  have hQ₀ := zero_lt_one.trans_le hQ₁
  have hq : 0 < Q^(-3:ℝ) := by positivity
  have hh : Q^(-3:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ₁ (by norm_num)
  have h₃ : Q^3 ≤ Q^E := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hQ₁ hE
  refine ⟨hE,by linarith only [hS],?_,rfl,?_,?_,?_,?_,?_⟩
  · rw [abs_of_nonpos (by linarith : -3*S ≤ 0)]
    nlinarith only [hSQ,hQ,sq_nonneg (Q-1)]
  · exact fun _ ht => ⟨hf,(affine_bounds hQ hSQ ht).1⟩
  · refine ⟨0,⟨_,hq.le⟩,LipschitzOnWith.of_dist_le_mul (fun _ _ _ _ => by simp),
      LipschitzOnWith.of_dist_le_mul ?_⟩
    intro u _ v _
    change dist (affineShear Q u) (affineShear Q v) ≤ Q^(-3:ℝ) * dist u v
    rw [Real.dist_eq,Real.dist_eq,affineShear,affineShear,← mul_sub,abs_mul,
      abs_of_pos hq,show (1-u)-(1-v) = v-u by ring,abs_sub_comm]
  · refine ⟨fun _ _ _ _ _ => le_rfl,?_⟩
    exact fun _ _ _ _ h => mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hq.le
  · filter_upwards with u hu
    have hd : HasDerivAt (affineShear Q) (-(Q^(-3:ℝ))) u := by
      change HasDerivAt (fun t : ℝ => Q^(-3:ℝ)*(1-t)) _ _
      simpa only [mul_neg,mul_one] using
        (((hasDerivAt_id' u).const_sub (1:ℝ)).const_mul (Q^(-3:ℝ)))
    refine ⟨0,-Q^(-3:ℝ),hasDerivWithinAt_const _ _ _,hd.hasDerivWithinAt,le_rfl,
      le_of_eq (neg_neg _).symm,?_⟩
    have hb : affineShear Q u ≤ 1 :=
      (affine_bounds hQ hSQ hu).2.trans (inv_le_one_of_one_le₀ hQ₁)
    rw [abs_zero,abs_neg,abs_of_pos hq]
    refine le_trans ?_ h₃
    have hs : Q^2 ≤ Q^3 := pow_le_pow_right₀ hQ₁ (by decide)
    nlinarith only [hfQ,hh,hb,hQ,hs,sq_nonneg (Q-2)]
  · intro u hu
    rw [sub_self,abs_zero,zero_add]
    have hv : u ∈ Icc (-3*S) 0 := ⟨by linarith only [hS,hu.1],hu.2⟩
    refine (affine_bounds hQ hSQ hv).2.trans ?_
    have he : Q⁻¹ = Q^(-(1:ℝ)) := by rw [Real.rpow_neg hQ₀.le,Real.rpow_one]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hQ₁ (by norm_num)

theorem affine_large {q : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (σ : Scales q R ε) (p : Band.Profile ε ν) (hE : 3 ≤ E) :
    ∀ᶠ L : ℝ in atTop, ∀ {f c₀ : ℝ}, Tuned ν q R (scaleMu L) f → c₀ ∈ Ioc (0:ℝ) 1 →
      let S := duration c₀ f L
      TimeChange.Evolution (-3*S) (scaleQ L) S f E (fun _ => f) (affineShear (scaleQ L)) := by
  let F := (3/4) * Band.kc ν q 0
  have hκ := Band.kc_pos σ p le_rfl (Band.Bstar_pos σ p)
  have hF : 0 < F := by unfold F; positivity
  filter_upwards [scaleQ_tendsto.eventually_ge_atTop 4,
      scaleQ_tendsto.eventually_ge_atTop (Band.kc ν q 0),scaleQ_large 42,
      eventually_ge_atTop 1,eventually_ge_atTop (3/F)] with L hQ hκQ hq hL hF'
  intro f c₀ hf hc S
  have hf₀ := hf.pos σ p
  have hL₀ := zero_lt_one.trans_le hL
  have hS := scale_duration hf₀ hL hc
  refine affine_evolution hE hQ hS.1 ?_ hf₀ (hf.upper.trans hκQ)
  have hd : 3/f ≤ L := (div_le_div_of_nonneg_left (by norm_num) hF hf.lower).trans hF'
  calc
    3*S ≤ 3*(L/(f*scaleMu L)) := mul_le_mul_of_nonneg_left hS.2 (by norm_num)
    _ = (3/f)*L^41 := by unfold scaleMu; field_simp
    _ ≤ L*L^41 := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = L^42 := (pow_succ' L 41).symm
    _ ≤ scaleQ L := hq

theorem affine_wave {q : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (σ : Scales q R ε) (p : Band.Profile ε ν) (hE : 3 ≤ E) :
    ∀ᶠ L : ℝ in atTop,
      ∃ (f : ℝ) (x y : Band.Space ν),
        Tuned ν q R (scaleMu L) f ∧ inner ℝ (Band.e ν) x = 1 ∧
        Band.Mode ν q f 0 (scaleMu L) x y ∧ Band.sigma ν q f 0 = f * scaleMu L ∧
        ∀ c₀ ∈ Ioc (0:ℝ) 1, let S := duration c₀ f L
          TimeChange.Evolution (-3*S) (scaleQ L) S f E (fun _ => f) (affineShear (scaleQ L)) := by
  filter_upwards [wave_large σ p,affine_large σ p hE] with L hw ha
  obtain ⟨f,hf,_,hs,x,y,hx,hm⟩ := hw
  exact ⟨f,x,y,hf,hx,hm,hs,fun _ hc => ha hf hc⟩

end GsqgSingular.WeightedStep

