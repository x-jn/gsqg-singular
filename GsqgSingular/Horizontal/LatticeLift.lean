/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeSums

@[expose] public section

/-!
# Full convolution on a lattice with a capped radius

Each tuple of input frequencies contributes exactly one mode. The sum
converges absolutely as a series in the complete path space. The
constant is independent of the cap and the mesh. A finite restriction
of the output does not restrict the tuples contributing to it.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set Function
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ}

abbrev Symbol (ι : Type*) (T : Type*) [TopologicalSpace T] (E : Set ℝ)
    [CompactSpace E] (m : ℕ) :=
  (ι → ℤ) → MultilinearMap (RingHom.id ℂ) (fun _ : ι => C(T, Jet E m)) C(T, Jet E m)

/-- A simultaneous estimate at a common time for all inputs. -/
structure Family (G : Grid) (U : ι → Weights T) (W : Weights T)
    (E : Set ℝ) [CompactSpace E] (m : ℕ) where
  symbol : Symbol ι T E m
  cost : ℝ
  nonneg : 0 ≤ cost
  radius : ∀ t i, W.ρ t ≤ (U i).ρ t
  time : ∀ t, (∏ i, (U i).w t) ≤ W.w t
  bound : ∀ k v t,
    A (W.ω t) (∑ i, G.freq (k i)) (symbol k v t) ≤
      cost * ∏ i, A ((U i).ω t) (G.freq (k i)) (v i t)

def paths (u : ∀ i, Space G K (U i) E m) (k : ι → ℤ) (i : ι) :
    C(T, Jet E m) := coeff (u i) (k i)

omit [Fintype ι] in
theorem paths_update [DecidableEq ι] (u : ∀ i, Space G K (U i) E m) (k : ι → ℤ)
    (i : ι) (x : Space G K (U i) E m) :
    paths (update u i x) k = update (paths u k) i (coeff x (k i)) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [paths]
  · simp [paths, hj]

namespace Family

variable (F : Family G U W E m)

def term (u : ∀ i, Space G K (U i) E m) (k : ι → ℤ) : Space G K W E m :=
  place G K W (∑ i, k i) (F.symbol k (paths u k))

theorem term_bound (u : ∀ i, Space G K (U i) E m) (k : ι → ℤ) :
    ‖F.term u k‖ ≤ F.cost * major u k := by
  rw [term, norm_place, Grid.freq_sum]
  exact weight_tuple K (fun i => G.freq (k i)) (paths u k) _
    F.radius F.time F.nonneg (F.bound k (paths u k))

theorem absolute (u : ∀ i, Space G K (U i) E m) : Summable (fun k => ‖F.term u k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (F.term_bound u)
    ((major_sum u).summable.mul_left F.cost)

theorem summable (u : ∀ i, Space G K (U i) E m) : Summable (F.term u) :=
  (F.absolute u).of_norm

theorem total (u : ∀ i, Space G K (U i) E m) :
    (∑' k, ‖F.term u k‖) ≤ F.cost * ∏ i, ‖u i‖ :=
  hasSum_le (F.term_bound u) (F.absolute u).hasSum ((major_sum u).mul_left F.cost)

theorem term_add [DecidableEq ι] (u : ∀ i, Space G K (U i) E m) (i : ι)
    (x y : Space G K (U i) E m) (k : ι → ℤ) :
    F.term (update u i (x+y)) k = F.term (update u i x) k + F.term (update u i y) k := by
  simp only [term, paths_update, coeff, map_add, MultilinearMap.map_update_add]

theorem term_smul [DecidableEq ι] (u : ∀ i, Space G K (U i) E m) (i : ι)
    (c : ℂ) (x : Space G K (U i) E m) (k : ι → ℤ) :
    F.term (update u i (c • x)) k = c • F.term (update u i x) k := by
  simp only [term, paths_update, coeff, map_smul, MultilinearMap.map_update_smul,
    RingHom.id_apply]

def multilinear (K : ℝ≥0∞) :
    MultilinearMap (RingHom.id ℂ) (fun i => Space G K (U i) E m) (Space G K W E m) where
  toFun u := ∑' k, F.term u k
  map_update_add' := by
    intro _ u i x y
    rw [← (F.summable _).tsum_add (F.summable _)]
    exact tsum_congr (F.term_add u i x y)
  map_update_smul' := by
    intro _ u i c x
    rw [RingHom.id_apply, ← (F.summable (update u i x)).tsum_const_smul c]
    exact tsum_congr (F.term_smul u i c x)

theorem multilinear_bound (u : ∀ i, Space G K (U i) E m) :
    ‖F.multilinear K u‖ ≤ F.cost * ∏ i, ‖u i‖ :=
  (norm_tsum_le_tsum_norm (F.absolute u)).trans (F.total u)

/-- The actual bounded multilinear operator on the whole lattice. -/
def operator (K : ℝ≥0∞) :
    ContinuousMultilinearMap ℂ (fun i => Space G K (U i) E m) (Space G K W E m) :=
  (F.multilinear K).mkContinuous F.cost (fun u => F.multilinear_bound u)

theorem operator_norm (K : ℝ≥0∞) : ‖F.operator K‖ ≤ F.cost :=
  (F.multilinear K).mkContinuous_norm_le F.nonneg (fun u => F.multilinear_bound u)

theorem hasSum (u : ∀ i, Space G K (U i) E m) : HasSum (F.term u) (F.operator K u) :=
  (F.summable u).hasSum

/-- Fixed output frequency, with the full fiber of the addition map. -/
theorem coefficient (u : ∀ i, Space G K (U i) E m) (j : ℤ) :
    HasSum (fun k : ι → ℤ => if j = ∑ i, k i then F.symbol k (paths u k) else 0)
      (coeff (F.operator K u) j) := by
  have h := (atIndex G K W E m j).hasSum (F.hasSum u)
  have he (k : ι → ℤ) : atIndex G K W E m j (F.term u k) =
      if j = ∑ i, k i then F.symbol k (paths u k) else 0 :=
    coeff_place _ _ _ _ _ _
  simp only [he] at h
  exact h

end Family

/-- An explicit bound on the contribution of all omitted tuples. -/
theorem tail_bound {X A : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {u : A → X} {g : A → ℝ} {x : X} {B : ℝ}
    (hu : HasSum u x) (hg : HasSum g B) (hb : ∀ i, ‖u i‖ ≤ g i) (s : Finset A) :
    ‖x - ∑ i ∈ s, u i‖ ≤ B - ∑ i ∈ s, g i := by
  have he : x - ∑ i ∈ s, u i = ∑' i : ↥((s : Set A)ᶜ), u i := by
    rw [sub_eq_iff_eq_add', hu.summable.sum_add_tsum_compl, hu.tsum_eq]
  have he' : B - ∑ i ∈ s, g i = ∑' i : ↥((s : Set A)ᶜ), g i := by
    rw [sub_eq_iff_eq_add', hg.summable.sum_add_tsum_compl, hg.tsum_eq]
  rw [he, he']
  have hs := hg.summable.subtype (fun i => i ∉ s)
  have ha : Summable (fun i : {i // i ∉ s} => ‖u i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb i) hs
  exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum (fun i => hb i) hs)

theorem Family.tail (F : Family G U W E m) (u : ∀ i, Space G K (U i) E m)
    (s : Finset (ι → ℤ)) :
    ‖F.operator K u - ∑ k ∈ s, F.term u k‖ ≤ F.cost *
      ((∏ i, ‖u i‖) - ∑ k ∈ s, major u k) := by
  rw [mul_sub, Finset.mul_sum]
  exact tail_bound (F.hasSum u) ((major_sum u).mul_left F.cost) (F.term_bound u) s

end GsqgSingular.Horizontal.Capped
