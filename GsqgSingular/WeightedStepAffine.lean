/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepClock

@[expose] public section

/-!
# Affine shear clocks with a prescribed duration ratio

The additive unit in the starting time keeps the strict inequality at
the limiting ratio two. Bounds on the terminal interval follow from
the stronger shear bound on the entire new interval.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane
open Band (Scales Profile)
open FirstScale (duration)

variable {a f S Q γ E q R ε : ℝ}

theorem affine_interval (hE : 3 ≤ E) (hQ : 4 ≤ Q)
    (hS : 0 < S) (ha : a < -2*S) (ht : -a ≤ Q) (hf : 0 < f) (hfQ : f ≤ Q) :
    TimeChange.Evolution a Q S f E (fun _ => f) (affineShear Q) := by
  have ha₀ : a < 0 := by linarith only [hS,ha]
  have he := affine_evolution hE hQ
    (show 0 < -a/3 by linarith only [ha₀]) (by linarith only [ht]) hf hfQ
  rw [show -3*(-a/3) = a by ring] at he
  refine ⟨hE,ha,he.length,rfl,he.pos,he.lip,he.monotone,he.bounds,?_⟩
  intro t htt
  rw [sub_self,abs_zero,zero_add]
  have hb := affine_bounds (S := -a/3) hQ (by linarith only [ht])
    (show t ∈ Icc (-3*(-a/3)) 0 from ⟨by linarith only [ha,htt.1],htt.2⟩)
  have hq : 1 ≤ Q := by linarith only [hQ]
  refine hb.2.trans ?_
  rw [show Q⁻¹ = Q^(-(1:ℝ)) by
    rw [Real.rpow_neg (zero_le_one.trans hq),Real.rpow_one]]
  exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem affine_time (σ : Scales q R ε) (p : Profile ε ν)
    (hE : 3 ≤ E) (hγ : 2 ≤ γ) :
    ∀ᶠ L : ℝ in atTop, ∀ {f c₀ : ℝ}, Tuned ν q R (scaleMu L) f → c₀ ∈ Ioc (0:ℝ) 1 →
      let S := duration c₀ f L
      let a := -γ*S - 1
      a < 0 ∧ 1-a ≤ L^43 ∧
      TimeChange.Evolution a (scaleQ L) S f E (fun _ => f) (affineShear (scaleQ L)) := by
  let F := (3/4) * Band.kc ν q 0
  have hκ := Band.kc_pos σ p le_rfl (Band.Bstar_pos σ p)
  have hF : 0 < F := by unfold F; positivity
  filter_upwards [scaleQ_tendsto.eventually_ge_atTop 4,
    scaleQ_tendsto.eventually_ge_atTop (Band.kc ν q 0),scaleQ_large 43,
    eventually_ge_atTop 1,eventually_ge_atTop (1/F),
    eventually_ge_atTop (γ+2)] with L hQ hκQ hq hL hF' hγ'
  intro f c₀ hf hc S a
  have hf₀ := hf.pos σ p
  have hL₀ := zero_lt_one.trans_le hL
  have hS := scale_duration hf₀ hL hc
  have hd : 1/f ≤ L := (div_le_div_of_nonneg_left zero_le_one hF hf.lower).trans hF'
  have hs : S ≤ L^42 := by
    calc
      _ ≤ L/(f*scaleMu L) := hS.2
      _ = (1/f)*L^41 := by unfold scaleMu; field_simp
      _ ≤ L*L^41 := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = L^42 := (pow_succ' L 41).symm
  have hg : 2*S ≤ γ*S := mul_le_mul_of_nonneg_right hγ hS.1.le
  have ha : a < -2*S := by unfold a; linarith only [hg]
  have hb : 1-a ≤ L^43 := by
    rw [pow_succ' L 42]
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ γ by linarith only [hγ]),
      mul_le_mul_of_nonneg_right hγ' (pow_nonneg hL₀.le 42),
      show 1 ≤ L^42 from one_le_pow₀ hL]
  exact ⟨by linarith only [hS.1,ha],hb,
    affine_interval hE hQ hS.1 ha (by linarith only [hb,hq]) hf₀ (hf.upper.trans hκQ)⟩

end GsqgSingular.WeightedStep
