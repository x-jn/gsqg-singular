/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceUniform
public import GsqgSingular.LateTraceLower
public import GsqgSingular.LateTraceControlled
public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# Simultaneous choice of the moving selector and its trace exponents

The price and the order table are fixed before specifying the
principal frequency or any of the exterior motions. The frequency
set is nonempty at every sufficiently large scale.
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


open Filter LateGraph StripTimes Hyperplane WeightedStep
open Band (Scales density)
open PacketBudget (tendsto_next)
open scoped RealInnerProductSpace

variable {α ε R E : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    {m b c : ℕ}

theorem selected_table (M i : ℕ) (hm : 0 < m)
    (hb : 30*⌈E⌉₊+200 ≤ b) (hc : movingFloor α E m b ≤ c) :
    ∃ (Q : ℝ) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (C : ℝ) (a : ℕ → ℝ),
      0 < C ∧ (∀ n, 0 < a n) ∧ ∀ᶠ l : ℝ in atTop,
        (∀ n, SeedBudget w σ M i E n (a n) l ∧ StepBudget w σ m b c E C hm hp n (a n) l) ∧
        (∃ f x y, Tuned (density φ) (α-1) R (scaleMu (nextScale l)) f ∧
          ⟪Band.e (density φ),x⟫ = 1 ∧
          Band.Mode (density φ) (α-1) f 0 (scaleMu (nextScale l)) x y) ∧
        ∀ {f}, Tuned (density φ) (α-1) R (scaleMu (nextScale l)) f →
          ∃ (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ))
            (Y : ℝ → Graph (density φ)),
            ∀ D : Motion (nextScale l) E, D.f = f →
            ∃ F, D.Solver w σ m b c C U Y F := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump m
  have hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q := hQ
  obtain ⟨C,hC,hsolve⟩ := Motion.solver_eventually w σ m b c E hb hc
  obtain ⟨a,ha,hbudget⟩ := table_uniform w σ m b c E C hm hp M i
  obtain ⟨μ,hμ,hw⟩ := tuned_wave σ w.bump.profile
  refine ⟨Q,hp,C,a,hC,ha,?_⟩
  filter_upwards [hbudget,tendsto_next.eventually hsolve,
    tendsto_next.eventually (scaleMu_small.eventually (Ioo_mem_nhdsGT hμ))] with l ht hs hk
  obtain ⟨f,hf,_,_,x,y,hx,hy⟩ := hw _ hk
  exact ⟨ht,⟨f,x,y,hf,hx,hy⟩,hs⟩

end GsqgSingular.LateProfile.Initial
