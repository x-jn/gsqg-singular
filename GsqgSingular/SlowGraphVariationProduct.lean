/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphVariationSeries

@[expose] public section

/-!
# Joint continuity of the finite exterior composition

Every intermediate Horner remainder has a uniform path bound by the
same geometric estimate as the complete polynomial. Each multiplication
can therefore use the full Fourier convolution with a summable tail.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Parameter
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {Z : Type*} [TopologicalSpace Z] {T ε r B : ℝ} {G : Grid} {m : ℕ}
    {C : Z → Clock T} {u v : ∀ z, (C z).Paths G (domain ε) m}

theorem Varies.zero : Varies (fun z => (0 : (C z).Paths G (domain ε) m)) := by
  intro j
  simp only [coeff,map_zero]
  exact continuous_const

theorem Varies.add (hu : Varies u) (hv : Varies v) :
    Varies (fun z => u z + v z) := by
  intro j
  simp only [coeff_add]
  exact (hu j).add (hv j)

theorem Varies.sub (hu : Varies u) (hv : Varies v) :
    Varies (fun z => u z - v z) := by
  intro j
  simp only [coeff_sub]
  exact (hu j).sub (hv j)

theorem continuous_pair {Y : Type*} [TopologicalSpace Y] (F : Y → Y → Y)
    (hF : Continuous (fun p : Y × Y => F p.1 p.2)) {x y : Z → Y}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun z => F (x z) (y z) :=
  hF.comp (hx.prodMk hy)

theorem pair_symbol (he : 0 < ε) (he' : ε ≤ 1/10)
    (C : Clock T) (x y : C.Paths G (domain ε) m) (k : Fin 2 → ℤ) :
    (pairFamily C.weights G m (domain_geometry he he').1
      (domain_geometry he he').2 C.weights_one).symbol k (paths (pair x y) k) =
      pathProd (coeff x (k 0)) (coeff y (k 1)) := by
  change many 1 (paths (pair x y) k) = _
  rw [many,many]
  rfl

theorem Varies.mul (he : 0 < ε) (he' : ε ≤ 1/10) (hr : 0 ≤ r)
    (h : ∀ z, (C z).Reserve 1 m)
    (hu : Varies u) (hv : Varies v) (hx : ∀ z, ‖u z‖ ≤ r) (hy : ∀ z, ‖v z‖ ≤ r) :
    Varies (fun z => latticeMul (domain_geometry he he').1
      (domain_geometry he he').2 (C z).weights_one (u z) (v z)) := by
  let F := fun z => pairFamily (C z).weights G m (domain_geometry he he').1
    (domain_geometry he he').2 (C z).weights_one
  have hb (z : Z) : (F z).cost ≤ productCost m := by
    change (productCost m)^1 ≤ productCost m
    rw [pow_one]
  intro j
  refine continuous_operator F (fun z => pair (u z) (v z)) ?_ hb
    (productCost_nonneg m) hr ?_ j
  · intro k
    have hc := continuous_pair (pathProd (T := Time T) (E := domain ε) (m := m))
      pathProd_continuous (hu (k 0)) (hv (k 1))
    exact hc.congr fun z => (pair_symbol he he' (C z) (u z) (v z) k).symm
  · intro z i k t
    have hpair : ‖pair (u z) (v z) i‖ ≤ r := by
      unfold pair
      split
      · exact hx z
      · exact hy z
    exact floor_tail (h z) hpair k t

theorem varies_polynomial (he : 0 < ε) (he' : ε ≤ 1/10)
    (h : ∀ z, (C z).Reserve 1 m) (hr : 0 ≤ r) (hp : 2*productCost m*r ≤ 1)
    (hu : Varies u) (hx : ∀ z, ‖u z‖ ≤ r) (hB : 0 ≤ B)
    (w : ∀ z, ℕ → (C z).Paths G (domain ε) m)
    (hw : ∀ i, Varies (fun z => w z i)) (hb : ∀ z i, ‖w z i‖ ≤ B) (n : ℕ) :
    Varies (fun z => polynomial (domain_geometry he he').1 (domain_geometry he he').2
      (C z).weights_one n (w z) (u z)) := by
  induction n generalizing w with
  | zero => exact Varies.zero
  | succ n ih =>
    let v := fun z => polynomial (domain_geometry he he').1 (domain_geometry he he').2
      (C z).weights_one n (fun i => w z (i+1)) (u z)
    have hv : Varies v := ih (fun z i => w z (i+1)) (fun i => hw _) (fun z i => hb z _)
    have hvb (z : Z) : ‖v z‖ ≤ 2*productCost m*B*r := by
      have hcoef (i : ℕ) (_ : i < n) : ‖w z (i+1)‖ ≤ B*1^i := by simpa using hb z (i+1)
      have hsmall : 2*productCost m*1*r ≤ 1 := by simpa using hp
      exact ((latticeMul_law (domain_geometry he he').1 (domain_geometry he he').2
        (C z).weights_one).control zero_le_one hr hsmall n hB hcoef (hx z) (hx z)).1
    have hprod := productCost_nonneg m
    refine Varies.mul he he' (r := B + 2*productCost m*B*r + r) (by positivity)
      h ((hw 0).add hv) hu ?_ ?_
    · intro z
      exact (norm_add_le _ _).trans ((add_le_add (hb z 0) (hvb z)).trans
        (le_add_of_nonneg_right hr))
    · intro z
      exact (hx z).trans (le_add_of_nonneg_left (by positivity))

end GsqgSingular.SlowGraph.Parameter
