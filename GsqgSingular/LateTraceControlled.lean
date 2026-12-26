/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceSteps
public import GsqgSingular.LateIterationScale

@[expose] public section

/-!
# The traces read from a controlled finite iteration

The primitive is the selected function before applying the spatial
window of the next row. The number of available corrections can
grow with the parameters.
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
open GsqgSingular.LateProfile.Lattice (Realizes)
open Band (Scales density)

variable {α ε R Q E C a l A H M β B : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {m b c n : ℕ} {hm : 0 < m}
    {hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q}

theorem StepBudget.of_controlled (h : StepBudget w σ m b c E C hm hp n a l)
    (D : Motion (nextScale l) E)
    (hD : D.f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi)
    {U Y F} (p : D.Solver w σ m b c C U Y F)
    (S : Scheme (D.clock α b c) (grid H l) (domain ε) m (cap_nonneg M l) (PacketBudget.radius α 30 l))
    (hS : ∀ f, S.V f = p.pick hm hp (cap_nonneg M l) f)
    (r : InitialRow α ε m b c D H M)
    (v : ℕ → Event → ℝ) (t : ℝ) (ha : a ≤ A)
    (hβ : 0 ≤ β) (hc : Controlled S (observation w σ m) r β B)
    (hv : ∀ i < rounds (mass M l), Realizes (S.V (S.run r i).f)
      (D.clock α b c).left (slice (v i) t)) :
    ∀ i < rounds (mass M l), Estimates.Bounded (Estimates.domain ε) (n+2)
      (q l^A * (D.clock α b c).re * (1/2:ℝ)^i) (slice (v i) t) := by
  refine h D hD p (cap_nonneg M l) (fun i => (S.run r i).f) v t A ha ?_ ?_
  · intro i hi
    exact (hc i hi.le).2.1.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos D.large (by linarith only [hβ])))
  intro i hi
  rw [← hS]
  exact hv i hi

end GsqgSingular.LateProfile.Initial
