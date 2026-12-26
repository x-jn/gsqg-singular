/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphPolynomial
public import GsqgSingular.Horizontal.LatticeProduct
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Polynomial increments by complete horizontal convolution

The two factors carry the uncapped exponential and the same running
polynomial scale. The identity after synthesis is pointwise on the actual
vertical jets over the two closed bands.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set Function
open scoped ENNReal
namespace GsqgSingular.SlowGraph
open Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {W : Weights T} {G : Grid} {E : Set ℝ} [CompactSpace E] {m : ℕ}

def productCost (m : ℕ) : ℝ := 2^(m+1)-1

theorem productCost_nonneg (m : ℕ) : 0 ≤ productCost m :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

def pair {X : Type*} (u v : X) (i : Fin 2) : X := if i = 0 then u else v

theorem pair_update_zero {X : Type*} (u v w : X) :
    update (pair u v) 0 w = pair w v := by
  funext i
  fin_cases i <;> simp [pair, update]

theorem pair_update_one {X : Type*} (u v w : X) :
    update (pair u v) 1 w = pair u w := by
  funext i
  fin_cases i <;> simp [pair, update]

variable (G W m)
variable (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E) (hw : ∀ t, W.w t = 1)

omit [CompactSpace T] in
include hw in
theorem product_time (t : T) : (∏ _ : Fin 2, W.w t) ≤ W.w t := by
  simp [hw]

def pairFamily : Family G (fun _ : Fin 2 => W) W E m :=
  Capped.product (n := 1) (W := W) (U := fun _ => W) G m hl hd (fun _ _ => le_rfl) (fun _ _ => le_rfl) (product_time W hw)

variable {G W m}

def latticeMul (u v : Space G ∞ W E m) : Space G ∞ W E m :=
  (pairFamily W G m hl hd hw).operator ∞ (pair u v)

theorem latticeMul_law :
    ProductLaw (latticeMul (G := G) (m := m) hl hd hw) (productCost m) := by
  let F := pairFamily W G m hl hd hw
  refine ⟨productCost_nonneg m, fun u v => ?_, fun u v w => ?_, fun u v w => ?_⟩
  · refine (F.multilinear_bound (K := ∞) (pair u v)).trans_eq ?_
    change (productCost m)^1 * (∏ i : Fin 2, ‖pair u v i‖) = _
    simp [Fin.prod_univ_two, pair, mul_assoc]
  · have h := (F.operator ∞).map_update_sub (pair u w) 0 u v
    simpa only [pair_update_zero,latticeMul,F] using h
  · have h := (F.operator ∞).map_update_sub (pair u v) 1 v w
    simpa only [pair_update_one,latticeMul,F] using h

def evaluation (G : Grid) (W : Weights T) (m : ℕ) (x : ℝ) (t : T) (y : E) :
    Space G ∞ W E m →L[ℂ] ℂ :=
  (coordCLM E m 0 y).comp (synth G ∞ W E m x t)

theorem evaluation_mul (u v : Space G ∞ W E m) (x : ℝ) (t : T) (y : E) :
    evaluation G W m x t y (latticeMul hl hd hw u v) =
      evaluation G W m x t y u * evaluation G W m x t y v := by
  have h := Capped.product_identity (n := 1) (G := G) (U := fun _ => W)
    (W := W) hl hd (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (product_time W hw) (pair u v) x t y
  rw [Fin.prod_univ_two] at h
  exact h


/-- The exterior increment, including the linear and quadratic shear rows. -/
def polynomial (n : ℕ) (b : ℕ → Space G ∞ W E m) (x : Space G ∞ W E m) :=
  horner (latticeMul hl hd hw) x n b

theorem polynomial_zero (n : ℕ) (b : ℕ → Space G ∞ W E m) :
    polynomial hl hd hw n b 0 = 0 :=
  (latticeMul_law hl hd hw).increment_zero n b

theorem polynomial_lipschitz {B a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (h : 2*productCost m*a*r ≤ 1) {n : ℕ} {b : ℕ → Space G ∞ W E m}
    (hB : 0 ≤ B) (hb : ∀ i < n, ‖b i‖ ≤ B*a^i) {x y : Space G ∞ W E m}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖polynomial hl hd hw n b x - polynomial hl hd hw n b y‖ ≤
      4*productCost m*B*‖x-y‖ :=
  ((latticeMul_law hl hd hw).control ha hr h n hB hb hx hy).2

theorem evaluation_polynomial (n : ℕ) (b : ℕ → Space G ∞ W E m) (u : Space G ∞ W E m)
    (x : ℝ) (t : T) (y : E) :
    evaluation G W m x t y (polynomial hl hd hw n b u) =
      ∑ i ∈ Finset.range n, evaluation G W m x t y (b i) *
        evaluation G W m x t y u ^ (i+1) :=
  horner_observe _ (fun a b => evaluation_mul hl hd hw a b x t y) u n b

end GsqgSingular.SlowGraph
