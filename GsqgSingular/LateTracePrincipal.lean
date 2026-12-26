/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceSeed
public import GsqgSingular.LateProfileLattice
public import GsqgSingular.WeightedStepMotionWave

@[expose] public section

/-!
# High-order initial estimates for the principal primitive

The derivative order is arbitrary. The amplitude is measured at
the start of the chosen clock.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.LateProfile.Initial
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open GraphLevel GraphLevel.ErrorMode


open Filter Hyperplane WeightedStep LateGraph StripTimes
open GsqgSingular.LateProfile.Lattice (Realizes)
open Band (Scales density)
open Carrier.Principal (primitive)
open scoped RealInnerProductSpace

variable {α ε R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    (M i : ℕ) (E : ℝ)

def SeedBudget (n : ℕ) (a l : ℝ) : Prop :=
  ∀ (D : Motion (nextScale l) E) (b c : ℕ) (x y : Band.Space (density φ)),
    let P := D.clock α b c
    Tuned (density φ) (α-1) R (scaleMu (nextScale l)) D.f →
    ⟪Band.e (density φ),x⟫ = 1 →
    Band.Mode (density φ) (α-1) D.f 0 (scaleMu (nextScale l)) x y →
    ∀ {g : FullGraph (density φ)} {r₀ : ℝ} {X : ℝ → FullGraph (density φ)},
    D.schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection x y) (modeTerminal x y) g r₀ X →
    ∀ U : Course ε M D.s, w.embed M (U P.left) = X D.s → ‖U P.left‖ ≤ q l^i * P.re →
    ∀ (G : Grid) (K : ℝ≥0∞) (W : Weights P.Time) (f : Field) (A : ℝ), a ≤ A →
    Realizes (primitive G K W w.width w.thin U) P.left f →
    Estimates.Bounded (Estimates.domain ε) (n+2) (q l^A * P.re) f

theorem principal :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ᶠ l : ℝ in atTop,
      ∀ n, SeedBudget w σ M i E n (a n) l := by
  obtain ⟨d,hd⟩ := motion_wave_trace w σ M i E
  refine ⟨fun n => orderCost (d (n+2)) n,fun n => orderCost_pos _ _,?_⟩
  filter_upwards [hd,tendsto_q.eventually_ge_atTop 8] with l ht hq
  intro n D b c x y P hT he hm g r₀ X hX U hv hu G K W f A hA hrep
  obtain ⟨v,v',hw,ho,hs,hb⟩ := ht (n+2) D b c x y hT he hm hX U hv hu G K W
  refine (seed_bound (X := primitive G K W w.width w.thin U) (t := P.left)
    (v := v) (g := v') w.width w.thin hrep
    (fun j z => congrFun (hw j).2 z) (fun j hj => (ho j hj).2) hs hb).enlarge ?_
  exact absorb_unit hq (by norm_num) hA P.re_pos.le

end GsqgSingular.LateProfile.Initial
