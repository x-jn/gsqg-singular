/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepWavePair
public import GsqgSingular.StripTimes

@[expose] public section

/-!
# Uniform principal and primitive traces at the prescribed scale

The input is one fixed-order bound on the positive coefficient at the
initial time. The conclusion covers both signed modes and every higher
vertical order. The dimension of the horizontal lattice is unrestricted.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (value)
open Horizontal.Capped (Grid)
open Band (Scales density)
open FirstScale (duration)
open StripTimes (nextScale q)
open scoped RealInnerProductSpace

variable {α ε R : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem principal_pair_trace (M i : ℕ) (E : ℝ) :
    ∃ d : ℕ → ℕ, ∀ᶠ l : ℝ in atTop, ∀ n : ℕ, let L := nextScale l
      ∀ {f : ℝ} {x y : Band.Space (density φ)},
      Tuned (density φ) (α-1) R (scaleMu L) f → ⟪Band.e (density φ),x⟫ = 1 →
      Band.Mode (density φ) (α-1) f 0 (scaleMu L) x y →
      ∀ {a c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ (T : TimeChange.Evolution a (scaleQ L) (duration c₀ f L) f E lam B)
        {g : FullGraph (density φ)} {r₀ : ℝ} {X : ℝ → FullGraph (density φ)},

      (clockSchedule T (scaleQ_pos L)).GraphPrincipal σ w.bump.profile zero_le_one
        (principalProjection x y) (modeTerminal x y) g r₀ X →
      ∀ {u : Jet (domain ε) M} {r : ℝ}, w.embed M u = X a → ‖u‖ ≤ q l^i * r →
      ∀ G : Grid, ∃ v v' : ℤ → Jet (domain ε) n,
        (∀ j, value 0 (v j) = value 0 (pairCoeff G u j) ∧
          value 0 (v' j) = value 0 (pairCoeff G ((-Complex.I) • u) j)) ∧
        (∀ j, |G.freq j| ≠ 1 → v j = 0 ∧ v' j = 0) ∧
        Summable (fun j => ‖v j‖+‖v' j‖) ∧
        (∑' j, (‖v j‖+‖v' j‖)) ≤ q l^(d n) * r := by
  obtain ⟨d,hd⟩ := principal_uniform_lift w σ M i E
  refine ⟨fun n => d n + 1,?_⟩
  have ht : Tendsto nextScale atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/4)
  filter_upwards [ht.eventually hd,ht.eventually (scaleQ_tendsto.eventually_ge_atTop 4)]
    with l hs hq
  intro n L f x y hf hx hm a c₀ lam B hc T g r₀ X hX u r he hu G
  obtain ⟨z,_,hv,hb⟩ := hs n hf hx hm hc T hX he hu
  refine ⟨pairCoeff G z,pairCoeff G ((-Complex.I) • z),pair_both G hv,
    fun _ hj => ⟨pair_support _ _ hj,pair_support _ _ hj⟩,(pair_sum G z).1,?_⟩

  rw [(pair_sum G z).2,pow_succ' _ (d n),mul_assoc]
  exact mul_le_mul hq hb (norm_nonneg _) (StripTimes.q_pos l).le

end GsqgSingular.WeightedStep

