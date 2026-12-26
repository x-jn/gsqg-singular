/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyRaw
public import GsqgSingular.MovingProfileLatticeRows
public import GsqgSingular.LateIterationDynamics

@[expose] public section

/-!
# Reading the physical time endpoints of a selected run

The parameter-dependent time change is used on the full late interval.
The reflection of the intermediate rows gives symmetry of the corrections
one by one before applying the next spatial cutoff.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace GsqgSingular.MovingProfile

open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open LateGraph LateIteration
open StripTimes (q nextScale)
open Band (density)
open PacketBudget (cap mass rounds radius coefficientData)
open EarlyEnergy (Parameters)
open EarlyEnergy.Stream.Joining (Run)
open TimeChange (clock Change)

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

variable {a : Parameters} {e R Q K E l τ T δ gain : ℝ}
  {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {m b d p n : ℕ} {w : StripProfile a.α e φ} {σ : Band.Scales (a.α-1) R e}
  {hm : 0 < m} {hp : GraphKernel.ProfileJet e m (signedProfile φ) Q}
  {B : ℕ → ℝ} {v : ℝ → ℝ}

theorem read (D : Motion (nextScale l) E)
    {U Y F} (p₀ : D.Solver w σ m b d K U Y F)
    (s : Run a.α e a.C a.H l (D.clock a.α b d) m p)
    (ht : Change τ T v) (hs : D.s = clock T v τ)
    (hc : s.clock = clock T v)
    (hS : ∀ f, s.scheme.V f = p₀.pick hm hp (cap_nonneg a.C l) f)
    (hstd : D.Standard w hm hp b d a.H a.C (Motion.price φ a.α m K) B δ n)
    (hr : ∀ j ≤ rounds (mass a.C l), (s.scheme.run s.row j).Reflects)
    (hrow : s.row.u = PreparedYoung.Packet.primitive
      ((D.clock a.α b d).admissible (cap_nonneg a.C l)) (radius a.α 30 l) p s.lead s.tail)
    (hlift : ∀ j ∈ Finset.Icc 2 p, ∀ x, ∀ y : domain e,
      YoungStrip.eval (grid a.H l) (ENNReal.ofReal (cap a.C l)) (D.clock a.α b d).W m x
        (D.clock a.α b d).left y (s.tail j) =
        ((D.clock a.α b d).r D.s : ℂ)^j * Carrier.synth s.coeff j x y) :
    s.Reads (Icc τ T) τ := by
  refine Run.reads D p₀ s hS hstd hr (left_mem_Icc.mpr ht.start) ?_ ?_ hrow hlift
  · rw [hc,hs]
    intro t h
    change clock T v t ∈ TimeChange.span τ T v
    rw [← ht.onto]
    exact mem_image_of_mem _ h
  · rw [hc,hs]

theorem dynamics_tests {X : Type*} [TopologicalSpace X]
    (D : X → Motion (nextScale l) E)
    (s : ∀ x, Run a.α e a.C a.H l ((D x).clock a.α b d) m p)
    (z : ∀ x, Packet a.α e m b d (D x) a.H a.C)
    (h : ∀ j ≤ rounds (mass a.C l),
      TrackedRows (Icc (-(q l^2)) 0) (Q := fun x => (D x).clock a.α b d) (fun x => (s x).scheme.run (s x).row j) ∧
      ∀ x, ((s x).scheme.run (s x).row j).Reflects ∧
        ((s x).scheme.run (s x).row j).Derivatives ∧
        LateAnalytic.Safe ((D x).stretch a.α b d)
          (z x + ((s x).scheme.run (s x).row j).v)) :
    Tracked (Icc (-(q l^2)) 0) (Q := fun x => (D x).clock a.α b d) (fun x => (atEnd (s x)).v) ∧
      ∀ x, (atEnd (s x)).Derivatives ∧
        (∀ j ≤ rounds (mass a.C l), ((s x).scheme.run (s x).row j).Reflects) ∧
        (∀ j ≤ rounds (mass a.C l), ((s x).scheme.run (s x).row j).Derivatives) ∧
        ∀ j ≤ rounds (mass a.C l), LateAnalytic.Safe ((D x).stretch a.α b d)
          (z x + ((s x).scheme.run (s x).row j).v) := by
  refine ⟨(h _ le_rfl).1.2.1,fun x =>
    ⟨((h _ le_rfl).2 x).2.1,fun j hj => ((h j hj).2 x).1,?_,?_⟩⟩
  · exact fun j hj => ((h j hj).2 x).2.1
  · exact fun j hj => ((h j hj).2 x).2.2

end GsqgSingular.MovingProfile
end
