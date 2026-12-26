/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphSelectedMode

@[expose] public section

/-!
# Lifting the frozen selection to a real primitive

Fix the selectors before consulting the right hand side. The same
selected graph is used for the quantitative inverse, the real-even
primitive and the continuous family of paths.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateGraph.Motion.Solver
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open Propagator Hyperplane WeightedStep MeasureTheory
open Band (density Scales)

variable {L E α ε R Q K C : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile α ε φ} {σ : Scales (α-1) R ε} {m b c : ℕ}
  {A : Motion L E} {G : Grid}
  {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
  {F : Family ε m A.s} (p : A.Solver w σ m b c C U Y F)
  (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hK : 0 ≤ K)
  (N : (A.clock α b c).Paths G K (domain ε) m)

def pick := Classical.choose (p.solve hm hp hK N)

def pickGraph := Classical.choose (Classical.choose_spec (p.solve hm hp hK N))

def pickVelocity :=
  A.right w hm hp b c N (p.pickGraph hm hp hK N)

theorem picked :
    A.Solution w hm hp b c (observation w σ m) N (p.pick hm hp hK N)
      (p.pickGraph hm hp hK N) (Motion.price φ α m C) :=
  (Classical.choose_spec (Classical.choose_spec (p.solve hm hp hK N))).1

theorem pick_coeff :
    coeff (p.pickGraph hm hp hK N) = projected G K F (coeff N) :=
  (Classical.choose_spec (Classical.choose_spec (p.solve hm hp hK N))).2

theorem pick_off (j : ℤ) (hj : j ∉ active G K) :
    coeff (p.pickGraph hm hp hK N) j = 0 := by
  exact (congrFun (p.pick_coeff hm hp hK N) j).trans (projected_out G K _ _ hj)

theorem pickVelocity_off (j : ℤ) (hj : j ∉ band G K) :
    coeff (p.pickVelocity hm hp hK N) j = 0 :=
  (A.stretch α b c).velocity_off (A.full w hm hp b c) N (p.pickGraph hm hp hK N)
    (p.pick_off hm hp hK N) hj

end GsqgSingular.LateGraph.Motion.Solver
