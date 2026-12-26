/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTracePrincipal
public import GsqgSingular.CarrierPrincipalOrder

@[expose] public section

/-!
# Reading the principal harmonic after lowering the working order

The initial estimate uses the original high lift of the trajectory.
Writing the primitive in a space of lower working order leaves all
its actual values at the initial time unchanged.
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
open Carrier.Principal (primitive down down_primitive down_value InTime)
open scoped RealInnerProductSpace

variable {α ε R : ℝ} {φ : ℝ → ℝ}
    {m n M i : ℕ} {T : Type*} [TopologicalSpace T] [CompactSpace T]

theorem realizes_lower {G : Grid} {K : ℝ≥0∞} {W : Weights T} {t : T}
    (hε : 0 < ε) (hε' : ε ≤ 1/10)
    {U : C(T,Jet (domain ε) M)} {f : Field} (h : 0+m ≤ M)
    (hr : Realizes (primitive G K W hε hε' (down h U)) t f) :
    Realizes (primitive G K W hε hε' U) t f := by
  have he (j : ℤ) (y : domain ε) :
      value 0 (coeff (primitive G K W hε hε' (down h U)) j t) y =
      value 0 (coeff (primitive G K W hε hε' U) j t) y := by
    rw [down_primitive,down_value]
  intro z hz
  exact (congrArg Complex.re (same_value he z.1 ⟨_,hz⟩)).symm.trans (hr z hz)

variable [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε} {E a l : ℝ}

theorem SeedBudget.of_clock (h : SeedBudget w σ M i E n a l)
    (D : Motion (nextScale l) E) (b c : ℕ) {x y : Band.Space (density φ)}
    (hT : Tuned (density φ) (α-1) R (scaleMu (nextScale l)) D.f)
    (he : ⟪Band.e (density φ),x⟫ = 1)
    (hm : Band.Mode (density φ) (α-1) D.f 0 (scaleMu (nextScale l)) x y)
    {g : FullGraph (density φ)} {r₀ : ℝ} {X : ℝ → FullGraph (density φ)}
    (hX : D.schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection x y) (modeTerminal x y) g r₀ X)
    {U : Course ε M D.s} (hv : ∀ t, w.embed M (U t) = X t)
    {u : Jet (domain ε) M} (hu : InTime (D.clock α b c) i u U)
    {G : Grid} {K : ℝ≥0∞} {W : Weights (D.clock α b c).Time} {f : Field} {A : ℝ}
    (ha : a ≤ A) (hl : 0+m ≤ M)
    (hr : Realizes (primitive G K W w.width w.thin (down hl U)) (D.clock α b c).left f) :
    Estimates.Bounded (Estimates.domain ε) (n+2) (q l^A * (D.clock α b c).re) f := by
  let P := D.clock α b c
  exact h D b c x y hT he hm hX U (hv P.left) (hu.1 P.left (left_mem_Icc.mpr P.early))
    G K W f A ha (realizes_lower w.width w.thin hl hr)

end GsqgSingular.LateProfile.Initial
