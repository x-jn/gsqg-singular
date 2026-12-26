/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphEnergy

@[expose] public section

/-!
# The two-interval work norm

The supremum on each interval is taken after summing vertical orders.
The continuous envelope costs at most a factor two when the intervals
are separated. Both include their common endpoint.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {E : Set ℝ} [CompactSpace E] {m : ℕ} {G : Grid} {K : ℝ} (P : Moving)

def I := Icc P.a (-P.S)
def J := Icc (-P.S) (0:ℝ)

theorem cover (t : P.Time) : (t:ℝ) ∈ P.I ∨ (t:ℝ) ∈ P.J := by
  rcases le_total (t:ℝ) (-P.S) with h|h
  · exact .inl ⟨t.property.1,h⟩
  · exact .inr ⟨h,t.property.2⟩

def slice (U : Set ℝ) (K k : ℝ) (u : C(P.Time,Jet E m)) :=
  sSup (range fun t : P.Time => U.indicator (fun _ => P.work K k u t) t)

theorem slice_bounds (U : Set ℝ) (K k : ℝ) (u : C(P.Time,Jet E m)) :
    0 ≤ P.slice U K k u ∧ P.slice U K k u ≤ weight P.W (ENNReal.ofReal K) k u ∧
      ∀ t : P.Time, (t:ℝ) ∈ U → P.work K k u t ≤ P.slice U K k u := by
  let X := fun t : P.Time => U.indicator (fun _ => P.work K k u t) t
  have hh (t : P.Time) : X t ∈ Icc (0:ℝ) (weight P.W (ENNReal.ofReal K) k u) := by
    by_cases ht : (t:ℝ) ∈ U
    · rw [show X t = P.work K k u t from indicator_of_mem ht _]
      exact ⟨P.work_nonneg ..,P.work_le ..⟩
    · rw [show X t = 0 from indicator_of_notMem ht _]
      exact ⟨le_rfl,weight_nonneg ..⟩
  have hb : ∀ z ∈ range X, z ≤ weight P.W (ENNReal.ofReal K) k u := by
    rintro _ ⟨t,rfl⟩
    exact (hh t).2
  have he (t) : X t ≤ P.slice U K k u := le_csSup ⟨_,hb⟩ (mem_range_self t)
  exact ⟨(hh (Classical.arbitrary P.Time)).1.trans (he _),csSup_le (range_nonempty X) hb,
    fun t ht => (indicator_of_mem ht (fun _ => P.work K k u t)).symm.trans_le (he t)⟩

theorem slice_le {U : Set ℝ} {k b : ℝ} {u : C(P.Time,Jet E m)}
    (hb : 0 ≤ b) (h : ∀ t : P.Time, (t:ℝ) ∈ U → P.work K k u t ≤ b) :
    P.slice U K k u ≤ b := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t,rfl⟩
  dsimp only
  by_cases ht : (t:ℝ) ∈ U
  · rw [indicator_of_mem ht]
    exact h t ht
  · rw [indicator_of_notMem ht]
    exact hb

theorem work_early (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time)
    (ht : (t:ℝ) ∈ P.I) :
    P.work K k u t =
      Real.exp (P.radius t * height (ENNReal.ofReal K) k) / P.re * A 1 k (u t) := by
  rw [work,P.allowance_early ht.2]

theorem work_late (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time)
    (ht : (t:ℝ) ∈ P.J) :
    P.work K k u t =
      Real.exp (P.radius t * height (ENNReal.ofReal K) k) / P.r t * A 1 k (u t) := by
  rw [work,P.allowance_late ht.1]

theorem weight_le_slices (K k : ℝ) (u : C(P.Time,Jet E m)) :
    weight P.W (ENNReal.ofReal K) k u ≤ P.slice P.I K k u + P.slice P.J K k u := by
  have hi := P.slice_bounds P.I K k u
  have hj := P.slice_bounds P.J K k u
  apply P.weight_le (add_nonneg hi.1 hj.1)
  intro t
  rcases P.cover t with ht|ht
  · exact (hi.2.2 t ht).trans (le_add_of_nonneg_right hj.1)
  · exact (hj.2.2 t ht).trans (le_add_of_nonneg_left hi.1)

def sliceMass (U : Set ℝ) (u : P.Paths G K E m) :=
  ∑' j, P.slice U K (G.freq j) (coeff u j)

def workMass (u : P.Paths G K E m) := P.sliceMass P.I u + P.sliceMass P.J u

theorem slice_summable (U : Set ℝ) (u : P.Paths G K E m) :
    Summable (fun j => P.slice U K (G.freq j) (coeff u j)) :=
  Summable.of_nonneg_of_le (fun _ => (P.slice_bounds ..).1)
    (fun _ => (P.slice_bounds ..).2.1) (hasSum_weight u).summable

theorem sliceMass_le (U : Set ℝ) (u : P.Paths G K E m) : P.sliceMass U u ≤ ‖u‖ :=
  hasSum_le (fun _ => (P.slice_bounds ..).2.1)
    (P.slice_summable U u).hasSum (hasSum_weight u)

theorem workMass_compare (u : P.Paths G K E m) :
    ‖u‖ ≤ P.workMass u ∧ P.workMass u ≤ 2 * ‖u‖ :=
  ⟨hasSum_le (fun _ => P.weight_le_slices ..) (hasSum_weight u)
    ((P.slice_summable P.I u).hasSum.add (P.slice_summable P.J u).hasSum),
    (add_le_add (P.sliceMass_le P.I u) (P.sliceMass_le P.J u)).trans_eq (two_mul _).symm⟩

end GsqgSingular.LateGraph.Moving
