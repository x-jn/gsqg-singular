/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripBounds
public import GsqgSingular.PeriodicYoungTrial

@[expose] public section

/-!
# The actual path-valued coefficients of the exterior potential

No countable representatives are chosen. All rows are continuous on
the closed physical time interval.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open PeriodicYoung (Controlled modes Small peak series)
open scoped Topology

variable {X : Type*} [TopologicalSpace X]
    {S R l b α δ ε B : ℝ} {m : ℕ} {G : Grid}
    {W : Weights (Icc (0:ℝ) S)} {f : X → Path}

abbrev Lattice (G : Grid) (W : Weights (Icc (0:ℝ) S)) (ε : ℝ) (m : ℕ) :=
  Capped.Space G ∞ W (domain ε) m

namespace Plan

variable (P : Plan α δ ε l b G W)
    (H : Controlled α δ S l R m G.N f)

include P H
theorem mode_regular (z : X) (t : Icc (0:ℝ) S) (j : ℤ) :
    Holomorphic (modes α δ (f z) t j) :=
  PeriodicYoung.mode_holomorphic P.lower P.upper P.positive P.unit
    (H.1.1 z t t.property).integrableOn j

theorem mode_continuous (z : X) (n : ℕ) (j : ℤ) :
    Continuous (fun t => jet P.thin (P.mode_regular H z t j) m n) :=
  P.jet_continuous (F := modes α δ (f z)) (P.mode_regular H z)
    (fun t d hd => by
      filter_upwards [H.2.1.1 z t d hd] with u h
      exact ⟨h.1,h.2.1,h.2.2.le⟩) n j

def entry (z : X) (n : ℕ) (j : ℤ) : C(Icc (0:ℝ) S, Jet (domain ε) m) :=
  ⟨_, P.mode_continuous H z n j⟩

theorem entry_bound (z : X) (n : ℕ) (j : ℤ) (t : Icc (0:ℝ) S) :
    ‖P.entry H z n j t‖ ≤ jetCost m * 16^n * peak S (modes α δ (f z)) j := by
  have h : Bounded S l m G.N (modes α δ (f z)) (Real.exp (-R/2)) := (H.2.2 z).2
  exact jet_bound P.thin _ (h.nonneg P.time j) (fun _ hz => h.point t.property j hz) _ _

theorem entry_finite (z : X) (n : ℕ) :
    Capped.Finite G ∞ W (P.entry H z n) ∧
      (∑' j, weight W ∞ (G.freq j) (P.entry H z n j)) ≤
        latticeCost b m * 16^n * Real.exp (-R/2) :=
  P.weight_series (F := modes α δ (f z)) (H.2.2 z).2 _ (P.entry_bound H z n)

def row (z : X) (n : ℕ) : Lattice G W ε m :=
  (P.entry_finite H z n).1.toSpace

theorem row_bound (z : X) (n : ℕ) :
    ‖P.row H z n‖ ≤ latticeCost b m * 16^n * Real.exp (-R/2) := by
  rw [row, Capped.Finite.norm]
  exact (P.entry_finite H z n).2

theorem row_coeff (z : X) (n : ℕ) (j : ℤ) (t : Icc (0:ℝ) S) :
    coeff (P.row H z n) j t = jet P.thin (P.mode_regular H z t j) m n := by
  rw [row, Capped.Finite.coefficient]
  rfl

theorem row_sub (z z' : X) (n : ℕ)
    (h : Bounded S l m G.N (modes α δ (f z) - modes α δ (f z')) B) :
    ‖P.row H z n - P.row H z' n‖ ≤ latticeCost b m * 16^n * B := by
  rw [← (hasSum_weight _).tsum_eq]
  refine (P.weight_series h _ ?_).2
  intro j t
  rw [coeff_sub,sub_apply,P.row_coeff,P.row_coeff,jet_sub]
  exact jet_bound P.thin _ (h.nonneg P.time j) (fun _ hz => h.point t.property j hz) _ _

theorem row_value (z : X) (n : ℕ) (j : ℤ) (t : Icc (0:ℝ) S) (y : domain ε) :
    coordCLM (domain ε) m 0 y (coeff (P.row H z n) j t) =
      vertical n 0 (modes α δ (f z) t j) y := by
  rw [P.row_coeff]
  rfl

end Plan
end GsqgSingular.YoungStrip
