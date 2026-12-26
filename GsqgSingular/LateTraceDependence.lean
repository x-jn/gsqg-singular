/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateTraceField
public import GsqgSingular.GraphLevelLatticeStart
public import GsqgSingular.LateIterationSpace
public import GsqgSingular.LateGraphPrimitive
public import GsqgSingular.LateProfileLattice

@[expose] public section

/-!
# High-order continuity at the joining time for moving left endpoints

The modulus at order zero is read from one common, constantly
extended interval. Interpolation on the two physical bands supplies
the high-order continuity without differentiating any parameter.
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
open GraphLevel

open LateIteration LateGraph Filter
open GsqgSingular.LateProfile.Lattice (Realizes)
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {P : Moving} {Q : X → Moving}
    {a ε K B : ℝ} {G : Grid} {m n : ℕ} {f : Field}

theorem start_padded {u : P.Paths G K (domain ε) m} (hr : Realizes u P.left f)
    (ha : a ≤ P.a) (ha' : a ≤ 0) (z : Point) (hz : z.2 ∈ domain ε) :
    GraphLevel.Lattice.graph ha' (pad (Icc a 0) u) ((a,z.1),z.2) = f z := by
  let t : Icc a 0 := ⟨a,left_mem_Icc.mpr ha'⟩
  have h (j : ℤ) (y : domain ε) :
      value 0 (coeff (pad (Icc a 0) u) j t) y = value 0 (coeff u j P.left) y := by
    rw [pad_apply,show (t:ℝ) = a from rfl,projIcc_of_le_left _ ha]
    rfl
  change GraphLevel.Lattice.graph ha' (pad (Icc a 0) u) ((t,z.1),z.2) = f z
  rw [GraphLevel.Lattice.graph_eq]
  exact (congrArg Complex.re (same_value h z.1 ⟨z.2,hz⟩)).trans (hr z hz)

def Varies (ε : ℝ) (n : ℕ) (F : X → Field) : Prop :=
  ∀ x : X, ∀ d : ℝ, 0 < d → ∀ᶠ y in 𝓝 x,
    Estimates.Bounded (Estimates.domain ε) n d (F y - F x)

theorem varies_of_tracked {u : ∀ x : X, (Q x).Paths G K (domain ε) m}
    {F : X → Field} (ht : Tracked (Icc a 0) u)
    (ha : ∀ x, a ≤ (Q x).a)
    (hr : ∀ x, Realizes (u x) (Q x).left (F x))
    (he : 0 < ε) (hb : ∀ x, Estimates.Bounded (Estimates.domain ε) (n+1) B (F x)) :
    Varies ε n F := by
  unfold Varies
  refine Estimates.Bounded.continuous he hb ?_
  have ht' : Continuous (fun x => pad (Icc a 0) (u x)) := ht
  intro x d hd
  have h₀ := (ha x).trans (Q x).interval
  filter_upwards [GraphLevel.Lattice.values_continuous h₀ ht' x d hd] with y hy
  intro z hz
  have hz' : z.2 ∈ domain ε := bands_eq_domain ε ▸ (show z.2 ∈ bands ε from hz.2)
  rw [← start_padded (hr y) (ha y) h₀ z hz',← start_padded (hr x) (ha x) h₀ z hz']
  exact hy ⟨a,left_mem_Icc.mpr h₀⟩ z.1 z.2

end GsqgSingular.LateProfile.Initial
