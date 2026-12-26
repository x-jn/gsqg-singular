/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepGainBudget
public import GsqgSingular.WeightedStepVariation
public import GsqgSingular.LateGraphMotion

@[expose] public section

/-!
# The normal along a family of affine clocks

This is the backward estimate in Corollary ev:gain. The terminal
vector is the decaying frozen eigenvector. The entire reweighted path
has relative error at most Q⁻² at every fixed duration ratio, including
the limiting ratio two.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane
open Band (Scales Profile)
open LateGraph (Motion)
open FirstScale (duration)
open scoped RealInnerProductSpace

set_option maxHeartbeats 1000000

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε E γ : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)

theorem affine_vector (hE : 3 ≤ E) (hγ : 2 ≤ γ) :
    ∀ᶠ L : ℝ in atTop, ∀ {f c₀ : ℝ} {x y : Band.Space ν},
      Tuned ν q R (scaleMu L) f → ⟪Band.e ν,x⟫ = 1 →
      Band.Mode ν q f 0 (scaleMu L) x y → c₀ ∈ Ioc (0:ℝ) 1 →
      ∃ A : Motion L E, A.s = -γ*duration c₀ f L - 1 ∧ A.f = f ∧ A.c₀ = c₀ ∧
        A.lam = (fun _ => f) ∧ A.B = affineShear (scaleQ L) ∧
        let T := A.schedule.evolution σ p zero_le_one
        let Y := modeTerminal x y
        ∀ t ∈ Icc A.s 0,
          ‖Real.exp ((f*scaleMu L)*t) • T.auxiliary Y t - Y‖ ≤ (scaleQ L^2)⁻¹ * ‖Y‖ := by
  obtain ⟨_,C,_,hC,hu⟩ := unstable_uniform σ p
  have hκ := Band.kc_pos σ p le_rfl (Band.Bstar_pos σ p)
  filter_upwards [affine_time σ p hE hγ,gain_budget hC hκ.le,eventually_ge_atTop 1]
    with L hclock hcost hL
  intro f c₀ x y hf hx hm hc
  obtain ⟨ha,ht,hT⟩ := hclock hf hc
  let a := -γ*duration c₀ f L - 1
  have hQ := scaleQ_pos L
  have hf₀ := hf.pos σ p
  let A : Motion L E := ⟨a,c₀,f,(fun _ => f),affineShear (scaleQ L),hL,hc,hf₀,hT⟩
  refine ⟨A,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro T Y
  have hw := hu hf₀ hf.small.1 hx hm
  have hF : ContinuousOn (fun _ => atFrequency σ p f 0) (Icc a (0:ℝ)) := continuousOn_const
  have hb (r : ℝ) (hr : r ∈ Icc a 0) :
      ‖atFrequency σ p f 0 - T.A r‖ ≤ affineError (Band.kc ν q 0) (scaleQ L) a := by
    change ‖atFrequency σ p f 0 - atFrequency σ p (f*1) (affineShear (scaleQ L) r)‖ ≤ _
    rw [mul_one]
    exact affine_difference σ p hQ hr hf₀ hf.upper
  have hK : 0 ≤ 2*C*(1-a) :=
    mul_nonneg (mul_nonneg zero_le_two hC) (sub_nonneg.mpr (ha.le.trans zero_le_one))
  have hθ : (scaleQ L^2)⁻¹ ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ (scaleQ_ge_one L))⟩
  intro t h₁
  exact backward_vector hF T.contA hK (affineError_nonneg hκ.le hQ ha.le)
    (fun {_ _} hr hu' => frozen_reverse hw hF hr hu') hb ha.le hw.decay hθ
    (hcost ha.le ht) t h₁

theorem affine_gain (hE : 3 ≤ E) (hγ : 2 ≤ γ) :
    ∀ᶠ L : ℝ in atTop, ∀ {f c₀ : ℝ} {x y : Band.Space ν},
      Tuned ν q R (scaleMu L) f → ⟪Band.e ν,x⟫ = 1 →
      Band.Mode ν q f 0 (scaleMu L) x y → c₀ ∈ Ioc (0:ℝ) 1 →
      ∃ A : Motion L E, A.s = -γ*duration c₀ f L - 1 ∧ A.f = f ∧ A.c₀ = c₀ ∧
        A.lam = (fun _ => f) ∧ A.B = affineShear (scaleQ L) ∧
        let T := A.schedule.evolution σ p zero_le_one
        let Y := modeTerminal x y
        let e := Real.exp ((f*scaleMu L)*|A.s|) * ‖Y‖
        (1-(scaleQ L^2)⁻¹)*e ≤ ‖T.auxiliary Y A.s‖ ∧
          ‖T.auxiliary Y A.s‖ ≤ (1+(scaleQ L^2)⁻¹)*e := by
  filter_upwards [affine_vector σ p hE hγ] with L ht
  intro f c₀ x y hf hx hm hc
  obtain ⟨A,ha,hf',hc',hl,hB,hv⟩ := ht hf hx hm hc
  exact ⟨A,ha,hf',hc',hl,hB,weighted_norm A.negative.le
    (hv A.s (left_mem_Icc.mpr A.negative.le))⟩

end GsqgSingular.WeightedStep
