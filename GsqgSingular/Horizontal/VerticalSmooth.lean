/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/VerticalSmooth.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Horizontal.VerticalJet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-!
# Identification of vertical jets with Cᵐ(E)

On the two nondegenerate separated components of §3.1, the zero-order
function determines all derivative coordinates uniquely. The statements
below treat functions on a set by equality on that set. The zero extension
used to supply an ambient function has no role in the boundary derivatives.
-/

open Set Filter
open scoped ContDiff
noncomputable section
namespace GsqgSingular.Horizontal.VerticalJet
open Compactness

/-- A union of two nondegenerate intervals has unique derivatives
relative to the union, including at every endpoint. -/
theorem uniqueDiffOn_two_intervals {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    UniqueDiffOn ℝ (Icc a b ∪ Icc c d) := by
  rintro y (hy | hy)
  · exact (uniqueDiffOn_Icc hab y hy).mono subset_union_left
  · exact (uniqueDiffOn_Icc hcd y hy).mono subset_union_right

/-- The exact vertical domain of §3.1, with the negative and positive
components in increasing order. -/
def domain (ε : ℝ) : Set ℝ := Icc (-1-ε) (-1+ε) ∪ Icc (1-ε) (1+ε)

instance (ε : ℝ) : CompactSpace (domain ε) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)

theorem domain_geometry {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1/10) :
    LocalPieces (domain ε) ∧ UniqueDiffOn ℝ (domain ε) :=
  ⟨localPieces_two_intervals (by linarith : -1+ε < 1-ε),
    uniqueDiffOn_two_intervals (by linarith : -1-ε < -1+ε) (by linarith : 1-ε < 1+ε)⟩

variable (E : Set ℝ) [CompactSpace E] (m : ℕ)

omit [CompactSpace E] in
theorem continuousOn_rep (u : C(E,ℂ)) : ContinuousOn (rep u) E := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : E.domRestrict (rep u) = u := by
    funext y
    exact rep_of_mem _ y.property
  rw [he]
  exact u.continuous

theorem deriv_component (h : LocalPieces E) (u : Jet E m) {n : ℕ} (hn : n < m)
    {y : ℝ} (hy : y ∈ E) :
    HasDerivWithinAt (rep (component E m n u)) (rep (component E m (n+1) u) y) E y := by
  rw [component_eq E m hn.le, component_eq E m hn]
  exact deriv E m h u ⟨n,hn⟩ y hy

/-- The coordinate of order n is the actual iterated derivative on E. -/
theorem component_eq_deriv (h : LocalPieces E) (hd : UniqueDiffOn ℝ E)
    (u : Jet E m) {n : ℕ} (hn : n ≤ m) :
    EqOn (iteratedDerivWithin n (rep (coord E m 0 u)) E) (rep (component E m n u)) E := by
  induction n with
  | zero =>
    rw [iteratedDerivWithin_zero, component_eq E m (Nat.zero_le m)]
    exact fun _ _ => rfl
  | succ n ih =>
    intro y hy
    rw [iteratedDerivWithin_succ]
    have he := ih (Nat.le_of_succ_le hn)
    exact ((deriv_component E m h u hn hy).congr_of_mem (fun _ hz => he hz) hy).derivWithin
      (hd y hy)

theorem coord_eq_deriv (h : LocalPieces E) (hd : UniqueDiffOn ℝ E)
    (u : Jet E m) (i : Fin (m+1)) (y : E) :
    coord E m i u y = iteratedDerivWithin i.val (rep (coord E m 0 u)) E y := by
  have he := component_eq_deriv E m h hd u (Nat.le_of_lt_succ i.isLt) y.property
  rw [component_val, rep_of_mem _ y.property] at he
  exact he.symm

/-- Every compatible derivative array is Cᵐ and includes the one-sided
traces at the four endpoints. -/
theorem contDiffOn_rep (h : LocalPieces E) (hd : UniqueDiffOn ℝ E)
    (u : Jet E m) : ContDiffOn ℝ m (rep (coord E m 0 u)) E := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hd]
  constructor
  · intro n hn
    exact (continuousOn_rep E _).congr (component_eq_deriv E m h hd u hn)
  · intro n hn _ hy
    have he := component_eq_deriv E m h hd u hn.le
    exact ((deriv_component E m h u hn hy).congr_of_mem (fun _ hz => he hz) hy).differentiableWithinAt

/-- On a domain with unique derivatives the higher coordinates introduce
no extraneous degrees of freedom. -/
theorem coord_zero_injective (h : LocalPieces E) (hd : UniqueDiffOn ℝ E) :
    Function.Injective (coord E m 0) := by
  intro u v he
  apply ext E m
  intro i
  apply ContinuousMap.ext
  intro y
  rw [coord_eq_deriv E m h hd u i y, coord_eq_deriv E m h hd v i y, he]

/-- Assemble a vertical jet from a Cᵐ function, using no values
of the function outside the given domain. -/
def ofContDiffOn (hd : UniqueDiffOn ℝ E) (f : ℝ → ℂ) (hf : ContDiffOn ℝ m f E) :
    Jet E m := by
  let u : Fin (m+1) → C(E,ℂ) := fun i =>
    ⟨E.domRestrict (iteratedDerivWithin i.val f E), continuousOn_iff_continuous_domRestrict.mp
      (((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hd).mp hf).1 i.val
        (Nat.le_of_lt_succ i.isLt))⟩
  refine mk E m u ?_
  intro i y hy
  have hi := ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hd).mp hf).2
    i.val i.isLt y hy
  rw [rep_of_mem _ hy]
  change HasDerivWithinAt _ (iteratedDerivWithin (i.val+1) f E y) E y
  rw [iteratedDerivWithin_succ]
  apply hi.hasDerivWithinAt.congr_of_mem _ hy
  intro z hz
  rw [rep_of_mem _ hz]
  rfl

@[simp] theorem coord_ofContDiffOn (hd : UniqueDiffOn ℝ E) (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ m f E) (i : Fin (m+1)) (y : E) :
    coord E m i (ofContDiffOn E m hd f hf) y = iteratedDerivWithin i.val f E y := rfl

/-- The precise equivalence used for the vertical factor of the
Bochner-valued Fourier coefficients. -/
theorem contDiffOn_iff_unique_jet (h : LocalPieces E) (hd : UniqueDiffOn ℝ E)
    (f : ℝ → ℂ) :
    ContDiffOn ℝ m f E ↔ ∃! u : Jet E m, ∀ y : E, coord E m 0 u y = f y := by
  constructor
  · intro hf
    let u := ofContDiffOn E m hd f hf
    have hu : ∀ y : E, coord E m 0 u y = f y := by
      intro y
      rw [show u = ofContDiffOn E m hd f hf from rfl, coord_ofContDiffOn, Fin.val_zero,
        iteratedDerivWithin_zero]
    refine ⟨u, hu, ?_⟩
    intro v hv
    exact coord_zero_injective E m h hd (ContinuousMap.ext fun y => (hv y).trans (hu y).symm)
  · rintro ⟨u,hu,_⟩
    apply (contDiffOn_rep E m h hd u).congr
    intro y hy
    rw [rep_of_mem _ hy]
    exact (hu ⟨y,hy⟩).symm

theorem domain_iff_unique_jet {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1/10) (f : ℝ → ℂ) :
    ContDiffOn ℝ m f (domain ε) ↔
      ∃! u : Jet (domain ε) m, ∀ y : domain ε, coord (domain ε) m 0 u y = f y :=
  contDiffOn_iff_unique_jet _ m (domain_geometry h h').1 (domain_geometry h h').2 f

/-- The derivative operator from order m to order n may be taken
whenever the output order plus the number of derivatives is at most m.
Order zero gives the inclusion into the lower regularity space. -/
def shiftIndices {j n : ℕ} (h : j+n ≤ m) : Fin (n+1) ↪ Fin (m+1) where
  toFun i := ⟨j+i.val, by omega⟩
  inj' := fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

def shiftLinear {j n : ℕ} (h : j+n ≤ m) : Jet E m →ₗ[ℂ] Jet E n where
  toFun u := ofPieces E n (fun i => coord E m (shiftIndices m h i) u) (by
    intro i
    have hi : j+i.val < m := by omega
    exact pair_coord E m u ⟨j+i.val, hi⟩)
  map_add' u v := by
    apply ext E n
    intro i
    simp only [coord_ofPieces, map_add]
  map_smul' c u := by
    apply ext E n
    intro i
    simp only [coord_ofPieces, map_smul, RingHom.id_apply]

theorem norm_shiftLinear_le {j n : ℕ} (h : j+n ≤ m) (u : Jet E m) :
    ‖shiftLinear E m h u‖ ≤ ‖u‖ := by
  rw [norm_eq_sum E n, norm_eq_sum E m]
  change (∑ i : Fin (n+1), ‖coord E m (shiftIndices m h i) u‖) ≤ _
  rw [← Finset.sum_map Finset.univ (shiftIndices m h) (fun i => ‖coord E m i u‖)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => norm_nonneg _)

/-- The j-th vertical derivative as a contraction between profile spaces.
In particular the operator norm bound does not depend on m. -/
def derivativeCLM {j n : ℕ} (h : j+n ≤ m) : Jet E m →L[ℂ] Jet E n :=
  (shiftLinear E m h).mkContinuous 1 fun u =>
    (norm_shiftLinear_le E m h u).trans_eq (one_mul _).symm

theorem norm_derivativeCLM_le {j n : ℕ} (h : j+n ≤ m) :
    ‖derivativeCLM E m h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (norm_shiftLinear_le E m h u).trans_eq (one_mul _).symm

theorem coord_derivativeCLM {j n : ℕ} (h : j+n ≤ m) (u : Jet E m) (i : Fin (n+1)) :
    coord E n i (derivativeCLM E m h u) = coord E m (shiftIndices m h i) u := rfl

theorem derivativeCLM_apply {j n : ℕ} (h : j+n ≤ m)
    (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E) (u : Jet E m) (y : E) :
    coord E n 0 (derivativeCLM E m h u) y = iteratedDerivWithin j (rep (coord E m 0 u)) E y := by
  rw [coord_derivativeCLM, coord_eq_deriv E m hl hd]
  rfl

end GsqgSingular.Horizontal.VerticalJet
