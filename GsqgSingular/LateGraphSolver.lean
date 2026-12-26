/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphMovingSource
public import GsqgSingular.WeightedStepInitial
public import GsqgSingular.WeightedStepContinuity

@[expose] public section

/-!
# One signed selection for all horizontal modes

The preselected U and Y do not depend on the exterior motion. The
solution family may be used for any source and any lattice.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1050000
open Set MeasureTheory Real Filter
namespace GsqgSingular.LateGraph.Motion
open Horizontal VerticalJet Propagator Hyperplane WeightedStep
open Band (density Scales)
open FirstScale (growth duration)

variable {L E α ε R k K C : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  (w : StripProfile α ε φ) (σ : Scales (α-1) R ε) (m b c : ℕ)

def durationPrice (φ : ℝ → ℝ) (α : ℝ) :=
  (3/4 * Band.kc (density φ) (α-1) 0)⁻¹

def price (φ : ℝ → ℝ) (α : ℝ) (m : ℕ) (C : ℝ) :=
  WeightedStep.cost m C (durationPrice φ α)

theorem price_nonneg (φ : ℝ → ℝ) (α : ℝ) (m : ℕ) (C : ℝ) : 0 ≤ price φ α m C :=
  WeightedStep.cost_nonneg ..

structure Solver (A : Motion L E) (C : ℝ)
    (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)) (Y : ℝ → Graph (density φ))
    (F : Family ε m A.s) : Prop where
  large : 2 ≤ L
  order : (m:ℝ)+1 ≤ L
  duration_le : duration A.c₀ A.f L ≤ durationPrice φ α * L^41
  nonneg : 0 ≤ C
  chosen : SelectedAt w σ A.schedule U Y L A.f (duration A.c₀ A.f L) F
  difference : ∀ k X X', F k (X-X') = F k X - F k X'
  odd : ∀ k N, EvenPotential N → OddCoefficient (F k N)
  high : ∀ k N, 7/2 < |k| → extend (F k N) A.s = 0
  smooth : ∀ k N, SmoothTrace w (initialPrice α m L E) m (extend (F k N) A.s)
  tiny : ∀ k (N : Course ε m A.s) K, 0 ≤ K → |k| ≤ K → |k| ≤ (scaleQ L)⁻¹ →
    ‖w.embed m (extend (F k N) A.s)‖ ≤ tinyPrice L E * |k| *
      earlyWeight L (scaleQ L) (growth A.f L) (duration A.c₀ A.f L) b *
        (A.clock α b c).sourceEarly K k N
  bound : ∀ k (N : Course ε m A.s) K, 0 ≤ K → |k| ≤ K →
    let P := A.clock α b c
    let O := observation w σ m
    MovingEstimates w σ L 1 A.f (scaleQ L) (duration A.c₀ A.f L) (growth A.f L)
      b c C P.D k (P.A0 O K k N) (P.sourceEarly K k N) (P.Aj K k N) (F k N)

theorem solver_eventually (E : ℝ) (hb : 30*⌈E⌉₊+200 ≤ b) (hc : movingFloor α E m b ≤ c) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f →
      ∃ (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)) (Y : ℝ → Graph (density φ)),
        ∀ A : Motion L E, A.f = f → ∃ F, A.Solver w σ m b c C U Y F := by
  obtain ⟨C,hC,hF⟩ := moving_jet w σ m E b hb
  refine ⟨C,hC,?_⟩
  filter_upwards [hF,moving_smooth_trace w σ m m E,moving_tiny_energy w σ m E,
    motion_windows σ w.bump.profile E,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop ((m:ℝ)+1)] with L hv hs ht hd hL hm
  intro f hf
  obtain ⟨U,Y,hu⟩ := hv hf
  refine ⟨U,Y,?_⟩
  intro A hA
  subst f
  obtain ⟨F,he,hi,hsub,hbar,hodd,h₀,hhi,hbnd⟩ := hu A.rate A.law
  have htime := (hd hf A.rate A.law).2.2.2.1
  rw [div_eq_mul_inv,mul_comm] at htime
  refine ⟨F,hL,hm,htime,hC.le,⟨he,hi,hbar,h₀⟩,hsub,hodd,hhi,?_,?_,?_⟩
  · exact hs A.time_pos A.law hi hbar h₀
  · intro k N K hK hk hsmall
    exact ht A.time_pos A.law hi hbar h₀ zero_lt_one hsmall
      (A.moving_source w σ b c hK hk N)
  · intro k N K hK hk
    exact hbnd k N ⟨le_rfl,one_le_pow₀ A.large⟩ hc (A.moving_source w σ b c hK hk N)

end GsqgSingular.LateGraph.Motion
