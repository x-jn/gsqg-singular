/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphBounds
public import GsqgSingular.GraphLevelLatticeOperator

@[expose] public section

/-!
# Identification with the linear part of the physical graph equation
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet Capped Propagator
open GraphLevel.Lattice (linear linear_coeff mode mode_apply)

variable {P : Moving} {L E α ε Q K : ℝ} {m : ℕ} {φ : ℝ → ℝ} {G : Grid}
  (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)

theorem Moving.Stretch.full_mode (S : Moving.Stretch P) (B : C(P.Time,ℝ))
    (k : ℝ) (u : Moving.Stretch.Path P ε m) (t : P.Time) :
    (S.full w hm hp B).atMode k u t = mode w m (S.lam t*k) (B t) (u t) := by
  obtain ⟨hl,hd⟩ := domain_geometry w.width w.thin
  apply coord_zero_injective _ m hl hd
  refine ContinuousMap.ext fun y => ?_
  rw [S.full_apply,mode_apply]

namespace Motion
variable (A : Motion L E) (b c : ℕ)

theorem full_eq (X : (A.clock α b c).Paths G K (domain ε) m) :
    (A.full w hm hp b c).act G K X = linear (a := (A.clock α b c).a) w A.schedule hp X := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [Moving.Diagonal.coefficient]
  exact (Moving.Stretch.full_mode w hm hp (A.stretch α b c) A.shearPath (G.freq j)
    (coeff X j) t).trans (linear_coeff (a := (A.clock α b c).a) w A.schedule hp X j t).symm

theorem right_eq (N X : (A.clock α b c).Paths G K (domain ε) m) :
    A.right w hm hp b c N X =
      (Capped.clock G (ENNReal.ofReal K) (A.clock α b c).W (domain ε) m
        (A.stretch α b c).scalar).map
          (linear (a := (A.clock α b c).a) w A.schedule hp X +
            (project G (ENNReal.ofReal K) (A.clock α b c).W (band G K)).map (domain ε) m N) := by
  rw [right,Moving.Stretch.velocity,A.full_eq w hm hp b c X]

end Motion
end GsqgSingular.LateGraph
