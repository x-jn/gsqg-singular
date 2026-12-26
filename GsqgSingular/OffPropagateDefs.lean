/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SmoothLimit

@[expose] public section

/-! # Uniform estimates for a family transported by a smooth exterior field -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace GsqgSingular.OffCenter

open SmoothLimit Galerkin UniformDecay

/-- A common spatial derivative bound on an arbitrary set of row indices
and a common time set. The order zero includes the function itself. -/
def JetBound {ι : Type*} (I : Set ι) (J : Set ℝ) (g : ι → Path) (m : ℕ) : Prop :=
  ∃ C : ℝ, ∀ i ∈ I, ∀ t ∈ J, ∀ w : List Bool, w.length ≤ m →
    ∀ x ∈ cell, |differential w (g i t) x| ≤ C

def VectorBound {ι : Type*} (I : Set ι) (J : Set ℝ) (V : ι → Velocity) (m : ℕ) : Prop :=
  JetBound I J (fun i t x => (V i t x).1) m ∧
  JetBound I J (fun i t x => (V i t x).2) m

/-- The external velocity need only have spatial smoothness. -/
def Advected (α T : ℝ) (g : Path) (V : Velocity) : Prop :=
  Regular T g ∧ ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (V t) ∧ Periodic (V t) ∧ ∀ x,
    HasDerivWithinAt (fun r => g r x)
      (-(fderiv ℝ (g t) x (Synthesis.velocity α (g t) x + V t x))) (Icc 0 T) t

end GsqgSingular.OffCenter
