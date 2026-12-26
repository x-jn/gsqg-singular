/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.VerticalSmooth
public import GsqgSingular.Spec
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Compatibility of the horizontal derivatives with the vertical jet

The graph of the vertical derivative is closed in two copies of the
continuous functions on the label set. A horizontal difference quotient
stays in that graph, so its limit is a compatible pair. This proves the
commutation also at one-sided vertical endpoints.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {E : Set ℝ} [CompactSpace E] {m i j : ℕ}

theorem pair_derivative {g h : ℝ → C(E,ℂ)} {x : ℝ}
    (hp : ∀ t, Pair E (g t) (h t)) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) : Pair E (deriv g x) (deriv h x) := by
  have hs : IsClosed {p : C(E,ℂ) × C(E,ℂ) | Pair E p.1 p.2} :=
    closed_pair E continuous_fst continuous_snd
  refine hs.mem_of_tendsto (hg.hasDerivAt.tendsto_slope_zero.prodMk_nhds
    hh.hasDerivAt.tendsto_slope_zero) (Eventually.of_forall fun t => ?_)
  change Pair E (t⁻¹ • (g (x+t) - g x)) (t⁻¹ • (h (x+t) - h x))
  rw [← IsScalarTower.algebraMap_smul ℂ (t⁻¹) (g (x+t) - g x),← IsScalarTower.algebraMap_smul ℂ (t⁻¹) (h (x+t) - h x)]
  refine pair_smul E _ ?_
  simpa only [sub_eq_add_neg,neg_one_smul] using
    pair_add E (hp (x+t)) (pair_smul E (-1) (hp x))

variable {V : ℕ → ℝ → C(E,ℂ)}

def mixedRow (V : ℕ → ℝ → C(E,ℂ)) (i j : ℕ) (p : Point) : ℂ :=
  Compactness.rep (iteratedDeriv i (V j) p.1) p.2

theorem mixedRow_continuous (hV : ∀ j ≤ m, ContDiff ℝ (m-j : ℕ) (V j)) (h : i+j ≤ m) :
    ContinuousOn (mixedRow V i j) (univ ×ˢ E) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let B : Set Point := univ ×ˢ E
  let Y : B → E := fun p => ⟨p.val.2,p.property.2⟩
  have hy : Continuous Y := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  have hd := (contDiff_nat_iff_iteratedDeriv.mp (hV j (by omega))).1 i (by omega)
  have he : B.domRestrict (mixedRow V i j) = fun p =>
      iteratedDeriv i (V j) p.val.1 (Y p) := by
    funext p
    exact Compactness.rep_of_mem _ p.property.2
  rw [he]
  exact (hd.comp (continuous_fst.comp continuous_subtypeVal)).eval hy

theorem mixedRow_first (hV : ∀ j ≤ m, ContDiff ℝ (m-j : ℕ) (V j)) (h : i+j < m)
    (x : ℝ) {y : ℝ} (hy : y ∈ E) :
    HasDerivAt (fun t => mixedRow V i j (t,y)) (mixedRow V (i+1) j (x,y)) x := by
  have hd := (contDiff_nat_iff_iteratedDeriv.mp (hV j (by omega))).2 i (by omega) x
  have he := (ContinuousMap.evalCLM ℝ (⟨y,hy⟩ : E)).hasFDerivAt.comp_hasDerivAt
    x hd.hasDerivAt
  simp only [mixedRow,iteratedDeriv_succ,Compactness.rep_of_mem _ hy]
  exact he

theorem mixedRow_pair (hV : ∀ j ≤ m, ContDiff ℝ (m-j : ℕ) (V j))
    (hp : ∀ j < m, ∀ x, Pair E (V j x) (V (j+1) x)) (h : i+j < m) (x : ℝ) :
    Pair E (iteratedDeriv i (V j) x) (iteratedDeriv i (V (j+1)) x) := by
  induction i generalizing x with
  | zero =>
    rw [iteratedDeriv_zero,iteratedDeriv_zero]
    exact hp j (by omega) x
  | succ i ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    exact pair_derivative (fun t => ih (by omega) t)
      ((contDiff_nat_iff_iteratedDeriv.mp (hV j (by omega))).2 i (by omega) x)
      ((contDiff_nat_iff_iteratedDeriv.mp (hV (j+1) (by omega))).2 i (by omega) x)

theorem mixedRow_second (hl : LocalPieces E)
    (hV : ∀ j ≤ m, ContDiff ℝ (m-j : ℕ) (V j))
    (hp : ∀ j < m, ∀ x, Pair E (V j x) (V (j+1) x)) (h : i+j < m)
    (x : ℝ) {y : ℝ} (hy : y ∈ E) :
    HasDerivWithinAt (fun t => mixedRow V i j (x,t)) (mixedRow V i (j+1) (x,y)) E y := by
  obtain ⟨K,hK,hc,hv,hyK,hn⟩ := hl y hy
  exact ((mixedRow_pair hV hp h x) K hK hc hv y hyK).mono_of_mem_nhdsWithin hn

end GsqgSingular.GraphKernel
