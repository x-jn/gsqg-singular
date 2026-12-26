/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceModulus
public import GsqgSingular.LateTraceLower
public import GsqgSingular.CarrierPrincipalTracked

@[expose] public section

/-!
# Stability of high-order initial data of the selected principal family

The tracked interval can be longer than all the individual lifetimes.
There is no assumption that the left endpoints agree.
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
open GraphLevel

open LateIteration LateGraph Filter StripTimes Hyperplane WeightedStep
open GsqgSingular.LateProfile.Lattice (Realizes)
open Carrier.Principal (InTime primitive down)
open Band (Scales density)
open scoped RealInnerProductSpace

variable {X : Type*} [TopologicalSpace X]
    {G : Grid} {m M i n : ℕ} {α ε R E l K a : ℝ} {φ : ℝ → ℝ}
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    [IsProbabilityMeasure (density φ)]

theorem SeedBudget.dependence (h : SeedBudget w σ M i E n a l)
    (D : X → Motion (nextScale l) E) (b c : ℕ)
    {x y : Band.Space (density φ)}
    (hT : ∀ z, Tuned (density φ) (α-1) R (scaleMu (nextScale l)) (D z).f)
    (he : ⟪Band.e (density φ),x⟫ = 1)
    (hmode : ∀ z, Band.Mode (density φ) (α-1) (D z).f 0 (scaleMu (nextScale l)) x y)
    {g : FullGraph (density φ)} {r₀ : ℝ} {Z : X → ℝ → FullGraph (density φ)}
    (hX : ∀ z, (D z).schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection x y) (modeTerminal x y) g r₀ (Z z))
    {U : ∀ z, Course ε M (D z).s} (hv : ∀ z t, w.embed M (U z t) = Z z t)
    {u : Jet (domain ε) M} (hu : ∀ z, InTime ((D z).clock α b c) i u (U z))
    {F : X → Field}
    (hc : Continuous (fun z => (U z).comp (clamp (Icc (-(q l ^ 2)) 0) ((D z).clock α b c))))
    (hl : 0+m ≤ M)
    (hr : ∀ z, let P := (D z).clock α b c
      Realizes (primitive G (ENNReal.ofReal K) P.W w.width w.thin (down hl (U z)))
        P.left (F z)) :
    Varies ε n F ∧ ∀ x, ∃ δ : X → ℝ, Continuous δ ∧ δ x = 0 ∧
      ∀ y, Estimates.Bounded (Estimates.domain ε) n (δ y) (F y - F x) := by
  let Q := fun z => (D z).clock α b c
  have ht := Carrier.Principal.tracked_primitive w.width w.thin G
    (Icc (-(q l ^ 2)) 0) K (Q := Q) (U := U) hc
  suffices hb : ∀ z, Estimates.Bounded (Estimates.domain ε) (n+1)
      (q l^a * (1 / (nextScale l)^78)) (F z) by
    have hvar := varies_of_tracked ht (fun z => (D z).start)
      (fun z => realizes_lower w.width w.thin hl (hr z)) w.width hb
    exact ⟨hvar,hvar.modulus w.width (fun z => ⟨_,(hb z).truncate (Nat.le_succ _)⟩)⟩
  intro z
  have h₁ := h.of_clock (D z) b c (hT z) he (hmode z) (hX z) (hv z) (hu z) le_rfl hl (hr z)
  have h₂ := allowance_bound (Q z) (Q z).left
  change (Q z).allowance (Q z).a ≤ (Q z).r₀ at h₂
  rw [(Q z).allowance_early (Q z).early] at h₂
  exact (h₁.truncate (show n+1 ≤ n+2 by omega)).enlarge
    (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg (q_pos l).le _))

end GsqgSingular.LateProfile.Initial
