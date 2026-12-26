/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationInitial
public import GsqgSingular.LateIterationScale
public import GsqgSingular.LateIterationChoiceParity

@[expose] public section

/-!
# Selected iteration on a fixed moving lattice

All inverse prices, projections, cutoffs, and observation norms in
these statements belong to the same physical motion.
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
open StripTimes PacketBudget
open Band (density Scales)

variable {E α ε R Q C l : ℝ} {φ χ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile α ε φ} {σ : Scales (α-1) R ε} {m b c : ℕ}
  {A : Motion (nextScale l) E}
  {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
  {F : Family ε m A.s} (p : A.Solver w σ m b c C U Y F)
  (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
  (hχ : GraphKernel.Window χ) (H M : ℝ)
  (N : Packet α ε m b c A H M → Packet α ε m b c A H M)

def scheme :=
  physical w hm hp b c hχ A H M N (p.pick hm hp (cap_nonneg M l))
    (p.pickGraph hm hp (cap_nonneg M l))

theorem solutions (f : Packet α ε m b c A H M) :
    A.Solution w hm hp b c (observation w σ m) f
      ((p.scheme hm hp hχ H M N).V f) ((p.scheme hm hp hχ H M N).X f)
      (Motion.price φ α m C) := p.picked hm hp (cap_nonneg M l) f

variable {H M} {B : ℕ → ℝ} {t β Lf gain : ℝ} {n : ℕ}
  (s : A.Standard w hm hp b c H M (Motion.price φ α m C) B t n)
  (r : InitialRow α ε m b c A H M)

include s

theorem selected_bound
    (hF : 0 ≤ Lf) (hL : 1 ≤ nextScale l)
    (hroom : 2 * updateCost M (Motion.factor (B m) (Motion.price φ α m C)) l *
        (nextScale l)^(-2*β) ≤ (nextScale l)^(-β))
    (hsmall : q l ^ n * remote α l + (Lf / nextScale l) *
      updateCost M (Motion.factor (B m) (Motion.price φ α m C)) l ≤ 1/2)
    (hinit : (A.clock α b c).Y (observation w σ m) r.f ≤ (nextScale l)^(-2*β))
    (hNL : (p.scheme hm hp hχ H M N).LipschitzOnBall
      (observation w σ m) r (Lf / nextScale l) ((nextScale l)^(-β))) :
    Controlled (p.scheme hm hp hχ H M N) (observation w σ m) r β
      (updateCost M (Motion.factor (B m) (Motion.price φ α m C)) l) :=
  physical_bound (N := N) hχ s (p.picked hm hp (cap_nonneg M l))
    hF hL hroom hsmall r hinit hNL

theorem selected_derivatives (hinit : r.Derivatives) :
    ∀ i ≤ rounds (mass M l), ((p.scheme hm hp hχ H M N).run r i).Derivatives := by
  apply Scheme.derivatives _ _ hinit (fun i hi => s.cells m (i+1) hi)
  intro f
  have h := p.picked hm hp (cap_nonneg M l) f
  exact ⟨h.horizontal,h.temporal⟩

theorem selected_reflects (hinit : r.Reflects)
    (hb : Controlled (p.scheme hm hp hχ H M N) (observation w σ m) r β gain)
    (hNL : ∀ v : Packet α ε m b c A H M,
      ((A.clock α b c).Z (observation w σ m)).mass (v - r.v) ≤ (nextScale l)^(-β) →
      Parity (-1) v → Parity 1 (N v)) :
    ∀ i ≤ rounds (mass M l), ((p.scheme hm hp hχ H M N).run r i).Reflects :=
  Scheme.reflects (p.scheme hm hp hχ H M N) (observation w σ m) r hinit
    (fun i hi => s.cells m (i+1) hi) (fun i hi => (hb i hi).1)
    (p.pick_parity hm hp (cap_nonneg M l))
    (fun _ => A.cut_parity w hm hp b c hχ (PacketBudget.radius α 20 l))
    (fun _ => A.full_parity w hm hp b c) hNL

theorem selected_work
    (hb : Controlled (p.scheme hm hp hχ H M N) (observation w σ m) r β gain)
    (i : ℕ) (hi : i ≤ rounds (mass M l)) :
    let S := p.scheme hm hp hχ H M N
    let f := (S.run r i).f
    (A.clock α b c).workMass (S.V f) + (A.clock α b c).workMass (S.rhs f) ≤
      q l ^ n * ((1/2:ℝ)^i * (nextScale l)^(-2*β)) :=
  (s.work (p.picked hm hp (cap_nonneg M l) _)).trans
    (mul_le_mul_of_nonneg_left (hb i hi).2.1 (pow_nonneg (q_pos _).le _))

end GsqgSingular.LateGraph.Motion.Solver
