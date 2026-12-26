/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphVelocity
public import GsqgSingular.LateIterationWindow

@[expose] public section

/-!
# Finite iteration of the actual primitive and projected source

A row stores the primitive, its spatial derivative, its time derivative
and the current source. The cutoff acts on the full lattice. Only the
velocity of the selected primitive uses a projection.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open LateGraph.Moving

structure Row (P : Moving) (G : Grid) (K : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) where
  u : P.Paths G K E m
  v : P.Paths G K E m
  d : P.Paths G K E m
  f : P.Paths G K E m

/-- The two selection functions give V and its spatial derivative X.
Their estimates and their parameter dependence are proved separately. -/
structure Scheme (P : Moving) (G : Grid) (E : Set ℝ) [CompactSpace E] (m : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (Δ : ℝ) where
  scale : Moving.Stretch P
  cut : Moving.Diagonal P E m
  full : Moving.Diagonal P E m
  N : P.Paths G K E m → P.Paths G K E m
  V : P.Paths G K E m → P.Paths G K E m
  X : P.Paths G K E m → P.Paths G K E m

variable {P : Moving} {G : Grid} {K Δ : ℝ} {hK : 0 ≤ K}
  {E : Set ℝ} [CompactSpace E] {m : ℕ}

namespace Scheme
variable (S : Scheme P G E m hK Δ)

def rhs (f : P.Paths G K E m) := S.scale.velocity S.full f (S.X f)

def potential (v : P.Paths G K E m) := S.cut.act G K v + S.N v

def correction (i : ℕ) (f : P.Paths G K E m) :=
  localDx hK Δ (i+1) (S.V f) (S.X f)

def commutator (i : ℕ) (f : P.Paths G K E m) :=
  S.cut.act G K (S.correction i f) - window hK Δ (i+1) (S.full.act G K (S.X f))

def advance (i : ℕ) (r : Row P G K E m) : Row P G K E m where
  u := r.u + window hK Δ (i+1) (S.V r.f)
  v := r.v + S.correction i r.f
  d := r.d + window hK Δ (i+1) (S.rhs r.f)
  f := S.commutator i r.f + (S.N (r.v + S.correction i r.f) - S.N r.v)

def run (r : Row P G K E m) : ℕ → Row P G K E m
  | 0 => r
  | i+1 => S.advance i (run r i)

variable (r : Row P G K E m)

theorem start : S.run r 0 = r := rfl

theorem next (i : ℕ) : S.run r (i+1) = S.advance i (S.run r i) := rfl

theorem update (i : ℕ) :
    (S.run r (i+1)).u = (S.run r i).u + window hK Δ (i+1) (S.V (S.run r i).f) ∧
    (S.run r (i+1)).v = (S.run r i).v + S.correction i (S.run r i).f ∧
    (S.run r (i+1)).d = (S.run r i).d + window hK Δ (i+1) (S.rhs (S.run r i).f) :=
  ⟨rfl,rfl,rfl⟩

theorem source (i : ℕ) :
    (S.run r (i+1)).f = S.potential (S.run r (i+1)).v - S.potential (S.run r i).v -
      window hK Δ (i+1) (S.full.act G K (S.X (S.run r i).f)) := by
  rw [S.next]
  simp only [advance,commutator,potential,map_add]
  abel

end Scheme
end GsqgSingular.LateIteration
