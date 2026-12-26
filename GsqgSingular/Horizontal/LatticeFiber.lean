/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeProjection

@[expose] public section

/-!
# Summation and tail bounds at a fixed output frequency

The addition fiber includes every integer tuple with the given sum.
Projection after convolution retains this whole fiber, including
terms with high input frequencies and canceling signs.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ}

def encodeL (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) (k : ℝ) :
    C(T, Jet E m) →L[ℂ] Weights.PairSpace T E m where
  toFun := W.encode k
  map_add' := W.encode_add k
  map_smul' := W.encode_smul k
  cont := W.encode_continuous k

theorem weight_tail {X : Type*} (W : Weights T) (K : ℝ≥0∞) (k : ℝ)
    {f : X → C(T, Jet E m)} {x : C(T, Jet E m)} {g : X → ℝ} {B : ℝ}
    (hu : HasSum f x) (hg : HasSum g B) (hb : ∀ i, weight W K k (f i) ≤ g i) (s : Finset X) :
    weight W K k (x - ∑ i ∈ s, f i) ≤ B - ∑ i ∈ s, g i := by
  let L := encodeL (atFreq W K k) E m k
  have he (v : C(T, Jet E m)) : ‖L v‖ = weight W K k v :=
    (atFreq W K k).norm_encode k v
  rw [← he, map_sub, map_sum]
  exact tail_bound (L.hasSum hu) hg (fun i => (he _).trans_le (hb i)) s

/-- All frequencies with a prescribed sum. -/
abbrev Tuples (ι : Type*) [Fintype ι] (j : ℤ) := {k : ι → ℤ // j = ∑ i, k i}

namespace Family
variable (F : Family G U W E m) (u : ∀ i, Space G K (U i) E m) (j : ℤ)

def input (k : Tuples ι j) := F.symbol k (paths u k)

theorem fiber :
    HasSum (F.input u j) (coeff (F.operator K u) j) := by
  let s : Set (ι → ℤ) := {k | j = ∑ i, k i}
  let f := fun k => F.symbol k (paths u k)
  change HasSum (f ∘ (↑) : s → C(T, Jet E m)) _
  rw [hasSum_subtype_iff_indicator]
  have he : s.indicator f = fun k => if j = ∑ i, k i then f k else 0 := by
    funext k
    by_cases h : j = ∑ i, k i <;> simp [s, h]
  rw [he]
  exact F.coefficient u j

theorem projected_fiber {s : Set ℤ} (hj : j ∈ s) :
    HasSum (F.input u j) (coeff ((project G K W s).map E m (F.operator K u)) j) := by
  rw [project_coeff, indicator_of_mem hj]
  exact F.fiber u j

theorem input_le (k : Tuples ι j) :
    weight W K (G.freq j) (F.input u j k) ≤ F.cost * major u k := by
  have h := F.term_bound u k
  rw [term, norm_place, ← k.property] at h
  exact h

/-- Absolute convergence in the actual weighted path norm at that output. -/
theorem fiber_absolute :
    Summable (fun k => weight W K (G.freq j) (F.input u j k)) :=
  Summable.of_nonneg_of_le (fun _ => weight_nonneg _ _ _ _) (F.input_le u j)
    (((major_sum u).summable.subtype (fun k => j = ∑ i, k i)).mul_left F.cost)

theorem path_absolute : Summable (fun k => ‖F.input u j k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => (atFreq W K (G.freq j)).norm_le_envelope _ _)
    ((F.fiber_absolute u j).mul_left (atFreq W K (G.freq j)).bound)

/-- Each finite partial sum has an explicit complement estimate. -/
theorem fiber_tail (s : Finset (Tuples ι j)) :
    weight W K (G.freq j) (coeff (F.operator K u) j - ∑ k ∈ s, F.input u j k) ≤
      F.cost * ((∑' k : Tuples ι j, major u k) - ∑ k ∈ s, major u k) := by
  rw [mul_sub, Finset.mul_sum]
  have hg := ((major_sum u).summable.subtype (fun k => j = ∑ i, k i)).hasSum
  exact weight_tail W K (G.freq j) (F.fiber u j) (hg.mul_left F.cost) (F.input_le u j) s

/-- The coefficient bound is the convolution of the input majorants. -/
theorem convolution :
    weight W K (G.freq j) (coeff (F.operator K u) j) ≤
      F.cost * ∑' k : Tuples ι j, major u k := by
  simpa only [Finset.sum_empty, sub_zero] using F.fiber_tail u j ∅

end Family
end GsqgSingular.Horizontal.Capped
