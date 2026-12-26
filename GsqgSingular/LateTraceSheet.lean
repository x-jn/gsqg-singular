/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceControlled
public import GsqgSingular.LateTraceLower
public import GsqgSingular.LateProfileSheet

@[expose] public section

/-!
# High-order initial estimates for the physical sheets

The clock at the joining time is exactly the left endpoint. Both the
principal primitive and the correction sheets are read there, with
the operation of lowering the working order applied to the former.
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


open Filter LateGraph StripTimes LateIteration
open PacketBudget (cap mass rounds)
open GsqgSingular.LateProfile.Lattice (Realizes sheet slice_sheet realizes_field)
open Band (Scales density)
open Carrier.Principal (primitive down InTime)
open Hyperplane WeightedStep
open scoped RealInnerProductSpace

variable {α ε R Q E C a l A H M β B t : ℝ} {φ τ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {m b c n M₀ i : ℕ} {hm : 0 < m}
    {hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q}

theorem read_left {G : Grid} {P : Moving} {K : ℝ}
    (u : P.Paths G K (domain ε) m) (ht : τ t = P.a) :
    Realizes u P.left (slice (sheet τ u) t) := by
  have hs : τ t ∈ Icc P.a 0 := by rw [ht]; exact left_mem_Icc.mpr P.interval
  have he : (⟨τ t,hs⟩ : P.Time) = P.left := Subtype.ext ht
  rw [slice_sheet u hs,he]
  exact realizes_field _ _

theorem StepBudget.sheets (h : StepBudget w σ m b c E C hm hp n a l)
    (D : Motion (nextScale l) E)
    (hD : D.f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi)
    {U Y F} (p : D.Solver w σ m b c C U Y F)
    (S : Scheme (D.clock α b c) (grid H l) (domain ε) m (cap_nonneg M l) (PacketBudget.radius α 30 l))
    (hS : ∀ f, S.V f = p.pick hm hp (cap_nonneg M l) f)
    (r : InitialRow α ε m b c D H M) (ht : τ t = D.s)
    (ha : a ≤ A) (hβ : 0 ≤ β) (hc : Controlled S (observation w σ m) r β B) :
    ∀ j < rounds (mass M l), Estimates.Bounded (Estimates.domain ε) (n+2)
      (q l^A * (D.clock α b c).re * (1/2:ℝ)^j)
      (slice (sheet τ (S.V (S.run r j).f)) t) :=
  h.of_controlled D hD p S hS r (fun j => sheet τ (S.V (S.run r j).f)) t ha hβ hc
    (fun _ _ => read_left _ ht)

theorem SeedBudget.initial_sheet (h : SeedBudget w σ M₀ i E n a l)
    (D : Motion (nextScale l) E) (b c : ℕ) {x y : Band.Space (density φ)}
    (hT : Tuned (density φ) (α-1) R (scaleMu (nextScale l)) D.f)
    (he : ⟪Band.e (density φ),x⟫ = 1)
    (hmode : Band.Mode (density φ) (α-1) D.f 0 (scaleMu (nextScale l)) x y)
    {g : FullGraph (density φ)} {r₀ : ℝ} {X : ℝ → FullGraph (density φ)}
    (hX : D.schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection x y) (modeTerminal x y) g r₀ X)
    {U : Course ε M₀ D.s} (hv : ∀ s, w.embed M₀ (U s) = X s)
    {u : Jet (domain ε) M₀} (hu : InTime (D.clock α b c) i u U)
    (G : Grid) (K : ℝ) (ht : τ t = D.s)
    (ha : a ≤ A) (hl : 0+m ≤ M₀) :
    let P := D.clock α b c
    let V := primitive G (ENNReal.ofReal K) P.W w.width w.thin (down hl U)
    Estimates.Bounded (Estimates.domain ε) (n+2) (q l^A * P.re) (slice (sheet τ V) t) := by
  intro P V
  exact h.of_clock D b c hT he hmode hX hv hu ha hl
    (read_left (P := P) (K := K) V ht)

end GsqgSingular.LateProfile.Initial
