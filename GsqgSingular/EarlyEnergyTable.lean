/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyCarrier
public import GsqgSingular.LateTraceUniform
public import GsqgSingular.LateTraceLower
public import GsqgSingular.LateTraceControlled

@[expose] public section

/-!
# A uniform set of trace estimates before choosing projection constants

The exponents depend on the two orders of the fixed backward solvers.
They do not depend on the input size of the projected exterior data,
the trial point, the graph order requested later, or the row count.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace GsqgSingular.EarlyEnergy.Stream.Joining
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open Hyperplane WeightedStep LateGraph StripTimes LateIteration
open Band (Scales density)
open GraphLevel (slice)
open LateProfile.Initial (SeedBudget StepBudget table_uniform)
open LateProfile.Lattice (Realizes)
open Carrier.Principal (primitive down InTime)
open PacketBudget (cap mass rounds)

variable {α e R Q K H C c E l β B : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {m b d M i : ℕ} {w : StripProfile α e φ} {σ : Scales (α-1) R e}
  {hm : 0 < m} {hp : GraphKernel.ProfileJet e m (signedProfile φ) Q} {A : ℕ → ℝ}

def Table (w : StripProfile α e φ) (σ : Scales (α-1) R e)
    (m b d : ℕ) (E K : ℝ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet e m (signedProfile φ) Q)
    (M i : ℕ) (A : ℕ → ℝ) (l : ℝ) : Prop :=
  ∀ k, SeedBudget w σ M i E (order k) (A k) l ∧
    StepBudget w σ m b d E K hm hp (order k) (A k) l

theorem table (w : StripProfile α e φ) (σ : Scales (α-1) R e)
    (m b d : ℕ) (E K : ℝ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet e m (signedProfile φ) Q) (M i : ℕ) :
    ∃ A : ℕ → ℝ, (∀ k, exponent α ≤ A k) ∧
      ∀ᶠ l : ℝ in atTop, Table w σ m b d E K hm hp M i A l := by
  obtain ⟨s,_,hs⟩ := table_uniform w σ m b d E K hm hp M i
  refine ⟨fun k => max (exponent α) (s (order k)),fun _ => le_max_left _ _,?_⟩
  filter_upwards [hs] with l ht k
  exact ⟨(ht (order k)).1.mono (le_max_right _ _),(ht (order k)).2.mono (le_max_right _ _)⟩

/-- The left endpoint of the full principal lift is read at the working
order of the finite iteration. Its value in the real plane is F. -/
def Leading (w : StripProfile α e φ) (σ : Scales (α-1) R e)
    (m b d M i : ℕ) (D : Motion (nextScale l) E) (H C : ℝ) (F : Field) : Prop :=
  let P := D.clock α b d
  Tuned (density φ) (α-1) R (scaleMu (nextScale l)) D.f ∧
  ∃ x y : Band.Space (density φ), ⟪Band.e (density φ),x⟫ = 1 ∧
    Band.Mode (density φ) (α-1) D.f 0 (scaleMu (nextScale l)) x y ∧
    ∃ (g : FullGraph (density φ)) (r₀ : ℝ) (X : ℝ → FullGraph (density φ)),
      D.schedule.GraphPrincipal σ w.bump.profile zero_le_one
        (principalProjection x y) (modeTerminal x y) g r₀ X ∧
      ∃ (U : Course e M D.s) (u : Jet (domain e) M) (hl : 0+m ≤ M),
        (∀ t, w.embed M (U t) = X t) ∧ InTime P i u U ∧
        Realizes (primitive (grid H l) (ENNReal.ofReal (cap C l)) P.W w.width w.thin
          (down hl U)) P.left F

theorem Table.pair (h : Table w σ m b d E K hm hp M i A l)
    (z : Initial α C H c e l φ) (D : Motion (nextScale l) E)
    (hre : z.re = (D.clock α b d).re)
    (hD : D.f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi)
    (hF : Leading w σ m b d M i D H C z.F)
    {U Y F} (p : D.Solver w σ m b d K U Y F)
    (S : Scheme (D.clock α b d) (grid H l) (domain e) m (cap_nonneg C l) (PacketBudget.radius α 30 l))
    (hS : ∀ f, S.V f = p.pick hm hp (cap_nonneg C l) f)
    (r : InitialRow α e m b d D H C)
    (hβ : 0 ≤ β) (hc : Controlled S (observation w σ m) r β B)
    (hv : ∀ j < rounds (mass C l), Realizes (S.V (S.run r j).f)
      (D.clock α b d).left (slice (z.v j) z.t)) :
    PairJets z A := by
  obtain ⟨ht,x,y,he,hmode,g,r₀,X,hX,u,f,hl,hu,hi,hf⟩ := hF
  intro k
  rw [hre]
  exact ⟨(h k).1.of_clock D b d ht he hmode hX hu hi le_rfl hl hf,
    (h k).2.of_controlled D hD p S hS r z.v z.t le_rfl hβ hc hv⟩

end GsqgSingular.EarlyEnergy.Stream.Joining
