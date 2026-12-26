/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/VerticalJet.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Horizontal.Compactness
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# The vertical profile space of §§3–5

Derivative coordinates on the compact vertical domain E carry the sum of
supremum norms. The derivative equations are imposed on every compact
convex piece. On a disjoint union of closed intervals these are exactly
the equations for differentiation within E, including at all endpoints.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace GsqgSingular.Horizontal.VerticalJet
open Compactness

variable (E : Set ℝ)

theorem rep_add (f g : C(E,ℂ)) : rep (f+g) = rep f + rep g := by
  funext x
  by_cases hx : x ∈ E <;> simp [rep, hx]

theorem rep_mul (f g : C(E,ℂ)) : rep (f*g) = rep f * rep g := by
  funext x
  by_cases hx : x ∈ E <;> simp [rep, hx]

theorem rep_smul (z : ℂ) (f : C(E,ℂ)) : rep (z • f) = z • rep f := by
  funext x
  by_cases hx : x ∈ E <;> simp [rep, hx]

theorem rep_zero : rep (0 : C(E,ℂ)) = 0 := by
  funext x
  by_cases hx : x ∈ E <;> simp [rep, hx]

/-- A pair of derivative coordinates is constrained on any compact
convex subinterval. No smoothness of a zero extension across an endpoint
is used. -/
def Pair (u v : C(E,ℂ)) : Prop :=
  ∀ K : Set ℝ, K ⊆ E → IsCompact K → Convex ℝ K →
    ∀ y ∈ K, HasDerivWithinAt (rep u) (rep v y) K y

theorem pair_zero : Pair E 0 0 := by
  intro K _ _ _ y _
  rw [rep_zero]
  exact hasDerivWithinAt_const y K 0

theorem pair_add {u v w z : C(E,ℂ)} (h : Pair E u v) (h' : Pair E w z) :
    Pair E (u+w) (v+z) := by
  intro K hK hc hv y hy
  rw [rep_add, rep_add]
  exact (h K hK hc hv y hy).add (h' K hK hc hv y hy)

theorem pair_smul {u v : C(E,ℂ)} (c : ℂ) (h : Pair E u v) :
    Pair E (c • u) (c • v) := by
  intro K hK hc hv y hy
  rw [rep_smul, rep_smul]
  exact (h K hK hc hv y hy).const_smul c

theorem pair_mul {u v w z : C(E,ℂ)} (h : Pair E u v) (h' : Pair E w z) :
    Pair E (u*w) (v*w+u*z) := by
  intro K hK hc hv y hy
  rw [rep_add, rep_mul, rep_mul, rep_mul]
  exact (h K hK hc hv y hy).mul (h' K hK hc hv y hy)

/-- Closure of the derivative equations, localized to each convex piece. -/
theorem closed_pair {P : Type*} [TopologicalSpace P] {u v : P → C(E,ℂ)}
    (hu : Continuous u) (hv : Continuous v) : IsClosed {p | Pair E (u p) (v p)} := by
  apply isClosed_of_closure_subset
  intro p hp K hK hc hconv y hy
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let i : C(K,E) := ⟨Set.inclusion hK, continuous_inclusion hK⟩
  let L : C(ℂ, ℝ →L[ℝ] ℂ) :=
    ⟨ContinuousLinearMap.toSpanSingleton ℝ,
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).continuous⟩
  let U : P → C(K,ℂ) := fun q => (u q).comp i
  let V : P → C(K,ℝ →L[ℝ] ℂ) := fun q => L.comp ((v q).comp i)
  have hU : Continuous U := (ContinuousMap.continuous_precomp i).comp hu
  have hV : Continuous V := (ContinuousMap.continuous_postcomp L).comp
    ((ContinuousMap.continuous_precomp i).comp hv)
  have hsub : {q | Pair E (u q) (v q)} ⊆
      {q | ∀ z ∈ K, HasFDerivWithinAt (rep (U q)) (rep (V q) z) K z} := by
    intro q hq z hz
    rw [rep_of_mem _ hz]
    have hd := (hq K hK hc hconv z hz).hasFDerivWithinAt
    rw [rep_of_mem _ (hK hz)] at hd
    apply hd.congr' _ hz
    intro w hw
    rw [rep_of_mem _ hw, rep_of_mem _ (hK hw)]
    rfl
  have hd := closure_minimal hsub (closed_derivative_graph hconv hU hV) hp y hy
  rw [rep_of_mem _ hy] at hd
  rw [rep_of_mem _ (hK hy)]
  apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
  apply hd.congr' _ hy
  intro w hw
  rw [rep_of_mem _ (hK hw), rep_of_mem _ hw]
  rfl

variable [CompactSpace E] (m : ℕ)

/-- The vertical profile and its m derivative coordinates. -/
abbrev ArraySpace := PiLp 1 (fun _ : Fin (m+1) => C(E, ℂ))

/-- Closed complex subspace of compatible derivative arrays. -/
def space : Submodule ℂ (ArraySpace E m) where
  carrier := {u | ∀ i : Fin m, Pair E (u i.castSucc) (u i.succ)}
  zero_mem' := fun _ => pair_zero E
  add_mem' := fun hu hv i => pair_add E (hu i) (hv i)
  smul_mem' := fun c _ hu i => pair_smul E c (hu i)

/-- The Banach space Cᵐ(E) with the paper's norm. -/
abbrev Jet := ↥(space E m)

omit [CompactSpace E] in
theorem closed_space : IsClosed ((space E m : Set (ArraySpace E m))) := by
  change IsClosed {u : ArraySpace E m | ∀ i : Fin m, Pair E (u i.castSucc) (u i.succ)}
  rw [ofPred_forall]
  exact isClosed_iInter fun i => closed_pair E (PiLp.continuous_apply _ _ _)
    (PiLp.continuous_apply _ _ _)

instance : CompleteSpace (Jet E m) := by
  have := closed_space E m
  exact IsClosed.completeSpace_coe

/-- Projection onto a single derivative as a continuous function. -/
def coord (i : Fin (m+1)) : Jet E m →L[ℂ] C(E,ℂ) :=
  (PiLp.proj 1 _ i).comp (space E m).subtypeL

/-- Evaluation of a vertical derivative at a point of E. -/
def coordCLM (i : Fin (m+1)) (y : E) : Jet E m →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ y).comp (coord E m i)

@[simp] theorem coordCLM_apply (i : Fin (m+1)) (y : E) (u : Jet E m) :
    coordCLM E m i y u = coord E m i u y := rfl

theorem norm_eq_sum (u : Jet E m) : ‖u‖ = ∑ i, ‖coord E m i u‖ :=
  PiLp.norm_eq_of_L1 u.val

theorem norm_coord_le (i : Fin (m+1)) (u : Jet E m) : ‖coord E m i u‖ ≤ ‖u‖ := by
  rw [norm_eq_sum E m u]
  exact Finset.single_le_sum (f := fun j => ‖coord E m j u‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem norm_coordCLM_le (i : Fin (m+1)) (y : E) (u : Jet E m) :
    ‖coordCLM E m i y u‖ ≤ ‖u‖ :=
  ((coord E m i u).norm_coe_le_norm y).trans (norm_coord_le E m i u)

theorem ext {u v : Jet E m} (h : ∀ i, coord E m i u = coord E m i v) : u = v :=
  Subtype.ext (PiLp.ext h)

theorem pair_coord (u : Jet E m) (i : Fin m) :
    Pair E (coord E m i.castSucc u) (coord E m i.succ u) := u.property i

theorem deriv_piece (u : Jet E m) (i : Fin m) (K : Set ℝ)
    (hK : K ⊆ E) (hc : IsCompact K) (hv : Convex ℝ K) (y : ℝ) (hy : y ∈ K) :
    HasDerivWithinAt (rep (coord E m i.castSucc u)) (rep (coord E m i.succ u) y) K y :=
  pair_coord E m u i K hK hc hv y hy

/-- Construct a profile from its derivatives on the individual components. -/
def ofPieces (u : Fin (m+1) → C(E,ℂ))
    (hu : ∀ i : Fin m, Pair E (u i.castSucc) (u i.succ)) : Jet E m :=
  ⟨WithLp.toLp 1 u, hu⟩

@[simp] theorem coord_ofPieces (u : Fin (m+1) → C(E,ℂ))
    (hu : ∀ i : Fin m, Pair E (u i.castSucc) (u i.succ)) (i : Fin (m+1)) :
    coord E m i (ofPieces E m u hu) = u i := rfl

/-- Construct a profile from the derivative equations within all of E. -/
def mk (u : Fin (m+1) → C(E,ℂ))
    (hu : ∀ i : Fin m, ∀ y ∈ E, HasDerivWithinAt (rep (u i.castSucc)) (rep (u i.succ) y) E y) :
    Jet E m := ofPieces E m u fun i _ hK _ _ y hy => (hu i y (hK hy)).mono hK

@[simp] theorem coord_mk (u : Fin (m+1) → C(E,ℂ))
    (hu : ∀ i : Fin m, ∀ y ∈ E, HasDerivWithinAt (rep (u i.castSucc)) (rep (u i.succ) y) E y)
    (i : Fin (m+1)) : coord E m i (mk E m u hu) = u i := rfl


/-- The geometry needed to pass from componentwise to relative
derivatives on the union. -/
def LocalPieces : Prop :=
  ∀ y ∈ E, ∃ K : Set ℝ, K ⊆ E ∧ IsCompact K ∧ Convex ℝ K ∧ y ∈ K ∧ K ∈ 𝓝[E] y

/-- Two separated closed intervals give local pieces, including at
their endpoints. -/
theorem localPieces_union {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (cA : Convex ℝ A) (cB : Convex ℝ B) (hd : Disjoint A B) : LocalPieces (A ∪ B) := by
  rintro y (hy | hy)
  · refine ⟨A, subset_union_left, hA, cA, hy, ?_⟩
    have h : Bᶜ ∈ 𝓝[A ∪ B] y := mem_nhdsWithin_of_mem_nhds
      (hB.isClosed.isOpen_compl.mem_nhds (Set.disjoint_left.mp hd hy))
    filter_upwards [self_mem_nhdsWithin, h] with z hz hzb
    exact hz.resolve_right hzb
  · refine ⟨B, subset_union_right, hB, cB, hy, ?_⟩
    have h : Aᶜ ∈ 𝓝[A ∪ B] y := mem_nhdsWithin_of_mem_nhds
      (hA.isClosed.isOpen_compl.mem_nhds (Set.disjoint_left.mp hd.symm hy))
    filter_upwards [self_mem_nhdsWithin, h] with z hz hza
    exact hz.resolve_left hza

theorem localPieces_two_intervals {a b c d : ℝ} (h : b < c) :
    LocalPieces (Icc a b ∪ Icc c d) :=
  localPieces_union isCompact_Icc isCompact_Icc (convex_Icc _ _) (convex_Icc _ _)
    (Set.disjoint_left.mpr fun _ hx hy => (not_le.mpr h) (hy.1.trans hx.2))

theorem deriv (h : LocalPieces E) (u : Jet E m) (i : Fin m) (y : ℝ) (hy : y ∈ E) :
    HasDerivWithinAt (rep (coord E m i.castSucc u)) (rep (coord E m i.succ u) y) E y := by
  obtain ⟨K, hK, hc, hv, hyK, hnear⟩ := h y hy
  exact (deriv_piece E m u i K hK hc hv y hyK).mono_of_mem_nhdsWithin hnear

/-- A convenient natural-indexed notation for the product rule.
Projections past order m are zero. -/
def component (i : ℕ) : Jet E m →L[ℂ] C(E,ℂ) :=
  if h : i < m+1 then coord E m ⟨i,h⟩ else 0

theorem component_eq {i : ℕ} (h : i ≤ m) :
    component E m i = coord E m ⟨i, Nat.lt_succ_of_le h⟩ :=
  dite_eq_left (Nat.lt_succ_of_le h)

@[simp] theorem component_val (i : Fin (m+1)) : component E m i.val = coord E m i :=
  dite_eq_left i.isLt

theorem norm_component_le (i : ℕ) (u : Jet E m) : ‖component E m i u‖ ≤ ‖u‖ := by
  by_cases h : i < m+1
  · rw [component, dite_eq_left h]
    exact norm_coord_le E m ⟨i,h⟩ u
  rw [component, dite_eq_right h]
  change ‖(0 : C(E,ℂ))‖ ≤ ‖u‖
  rw [norm_zero]
  exact norm_nonneg _

theorem pair_component (u : Jet E m) {i : ℕ} (h : i < m) :
    Pair E (component E m i u) (component E m (i+1) u) := by
  rw [component_eq E m h.le, component_eq E m h]
  exact pair_coord E m u ⟨i,h⟩

end GsqgSingular.Horizontal.VerticalJet
