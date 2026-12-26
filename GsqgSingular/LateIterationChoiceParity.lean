/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationChoice
public import GsqgSingular.LateIterationBand
public import GsqgSingular.LateIterationPrimitive
public import GsqgSingular.LateGraphParity

@[expose] public section

/-!
# Parity of the selected primitive

The terminal condition and the real zero mode have the same reflection law.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateGraph.Motion.Solver
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open Propagator Hyperplane WeightedStep LateIteration MeasureTheory
open Band (density Scales)

variable {L E α ε R Q K C : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile α ε φ} {σ : Scales (α-1) R ε} {m b c : ℕ}
  {A : Motion L E} {G : Grid}
  {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
  {F : Family ε m A.s} (p : A.Solver w σ m b c C U Y F)
  (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hK : 0 ≤ K)
  (N : (A.clock α b c).Paths G K (domain ε) m)

theorem pick_parity (hn : Parity 1 N) :
    Parity 1 (p.pick hm hp hK N) ∧ Parity (-1) (p.pickGraph hm hp hK N) ∧
      Parity 1 (p.pickVelocity hm hp hK N) := by
  have hx : Parity (-1) (p.pickGraph hm hp hK N) :=
    p.parity (p.pick_coeff hm hp hK N) hn.1 hn.2
  have hd : Parity 1 (p.pickVelocity hm hp hK N) :=
    ((A.full_parity w hm hp b c hx).add hn.low).real_clock
      (A.stretch α b c).scalar (fun t => Complex.conj_ofReal _)
  exact ⟨parity_primitive hx hd (p.picked hm hp hK N).formula,hx,hd⟩

end GsqgSingular.LateGraph.Motion.Solver

