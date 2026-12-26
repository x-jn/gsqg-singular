/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepUniformLine
public import GsqgSingular.WeightedStepEmbed
public import GsqgSingular.PropagatorCompatibility
public import GsqgSingular.HyperplanePrincipalGraph

@[expose] public section

/-!
# All-order principal traces from a single energy or jet bound

The principal frequency is exactly at the threshold in the endpoint
rule. The line therefore ends at zero. No high-order bound on the
solution at later times is used.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (value)
open Band (Scales density)
open FirstScale (duration)
open scoped RealInnerProductSpace

variable {α ε R : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

private theorem normal_final {a t b δ : ℝ} (S : Schedule a t δ)
    (Y : Graph (density φ)) (hb : b ≤ t) (he : b = t) :
    (S.restrict le_rfl hb).normalGraph σ w.bump.profile zero_le_one Y =
      S.normalGraph σ w.bump.profile zero_le_one Y := by
  subst b
  rfl

theorem principal_uniform_trace (E : ℝ) :
    ∃ d : ℕ → ℕ, ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
      ∀ {f : ℝ} {x y : Band.Space (density φ)},
      Tuned (density φ) (α-1) R (scaleMu L) f → ⟪Band.e (density φ),x⟫ = 1 →
      Band.Mode (density φ) (α-1) f 0 (scaleMu L) x y →
      ∀ {a c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →

      ∀ (v : TimeChange.Evolution a (scaleQ L) (duration c₀ f L) f E lam B)
        {g : FullGraph (density φ)} {r₀ : ℝ} {X : ℝ → FullGraph (density φ)},
      (clockSchedule v (scaleQ_pos L)).GraphPrincipal σ w.bump.profile zero_le_one
        (principalProjection x y) (modeTerminal x y) g r₀ X →
      ∃ z : Jet (domain ε) n, w.embed n z = X a ∧ ‖z‖ ≤ scaleQ L^(d n) * ‖X a‖ := by
  obtain ⟨d,hd⟩ := ev_trace_uniform w σ ⌈E⌉₊
  refine ⟨d,?_⟩
  filter_upwards [hd,eventually_ge_atTop 1] with L ht hL
  intro n f x y hf hx hm a c₀ lam B hc v g r₀ X hX
  have hf₀ := hf.pos σ w.bump.profile
  have hT := (scale_duration hf₀ hL hc).1
  have hlen : 0-a ≤ scaleQ L^2 := by rw [zero_sub]; exact (neg_le_abs a).trans v.length
  have hb := clock_bound v (scaleQ_ge_one L) hT.le
  have W := clock_window σ w.bump.profile hf hL hc v (clock_join hf₀ hL hc)
    (by constructor <;> norm_num : (1:ℝ) ∈ Ioc (0:ℝ) (7/2)) (principal_choice hf.small.1 hx hm)
  have hσ : f*scaleMu L ≤ Band.sigma (density φ) (α-1) (f*1) 0 := by
    rw [mul_one,mode_sigma σ w.bump.profile hf₀ hf.small.1 hx hm]
  have he : W.ending = 0 := ite_eq_left hσ

  obtain ⟨c,hc'⟩ := hX.line
  have heq : W.normalPath σ w.bump.profile =
      (clockSchedule v (scaleQ_pos L)).normalGraph σ w.bump.profile zero_le_one
        (modeTerminal x y) :=
    normal_final w σ _ _ W.ending_mem.2 he
  rw [← heq] at hc'
  rw [hc']
  exact ht n W hlen hb c

include σ in
omit [IsProbabilityMeasure (density φ)] in
theorem embed_jet_bound {M : ℕ} (z : Jet (domain ε) M) :
    ‖w.embed M z‖ ≤ 2 * ‖z‖ := by
  rw [← sqrt_energyMap w σ]
  exact mul_le_mul (show Real.sqrt 2 ≤ 2 by norm_num [Real.sqrt_le_iff])
    ((energyMap_bound w σ z).trans (norm_component_le _ _ _ _))
    (norm_nonneg _) zero_le_two

theorem principal_uniform_lift (M i : ℕ) (E : ℝ) :
    ∃ d : ℕ → ℕ, ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
      ∀ {f : ℝ} {x y : Band.Space (density φ)},
      Tuned (density φ) (α-1) R (scaleMu L) f → ⟪Band.e (density φ),x⟫ = 1 →
      Band.Mode (density φ) (α-1) f 0 (scaleMu L) x y →
      ∀ {a c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ (v : TimeChange.Evolution a (scaleQ L) (duration c₀ f L) f E lam B)
        {g : FullGraph (density φ)} {r₀ : ℝ} {X : ℝ → FullGraph (density φ)},
      (clockSchedule v (scaleQ_pos L)).GraphPrincipal σ w.bump.profile zero_le_one
        (principalProjection x y) (modeTerminal x y) g r₀ X →

      ∀ {u : Jet (domain ε) M} {r : ℝ}, w.embed M u = X a →
        ‖u‖ ≤ scaleQ L^i * r →
        ∃ z : Jet (domain ε) n, w.embed n z = X a ∧ value 0 z = value 0 u ∧
          ‖z‖ ≤ scaleQ L^(d n) * r := by
  obtain ⟨d,hd⟩ := principal_uniform_trace w σ E
  refine ⟨fun n => d n + (i+1),?_⟩
  filter_upwards [hd,scaleQ_tendsto.eventually_ge_atTop 2] with L ht hQ
  intro n f x y hf hx hm a c₀ lam B hc v g r₀ X hX u r he hu
  obtain ⟨z,hz,hb⟩ := ht n hf hx hm hc v hX
  refine ⟨z,hz,w.embed_value_eq (hz.trans he.symm),?_⟩
  rw [← he] at hb
  have hp := scaleQ_pos L
  refine hb.trans ?_
  rw [pow_add,mul_assoc,pow_succ' _ i,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((embed_jet_bound w σ u).trans
    (mul_le_mul hQ hu (norm_nonneg _) hp.le)) (pow_nonneg hp.le _)

end GsqgSingular.WeightedStep

