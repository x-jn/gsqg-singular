/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Lattice

@[expose] public section

/-!
# Specifying a path by its coefficients

An arbitrary family of continuous jet paths gives an element of the
Banach space exactly when its stated scalar norm is summable. The
construction gives an order-changing calculus of bounded multipliers.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {J K : ℝ≥0∞} {U W : Weights T} {E : Set ℝ} [CompactSpace E] {m n : ℕ}

theorem coeff_add (u v : Space G K W E m) (j : ℤ) :
    coeff (u+v) j = coeff u j + coeff v j := map_add (atIndex G K W E m j) u v

theorem coeff_smul (c : ℂ) (u : Space G K W E m) (j : ℤ) :
    coeff (c • u) j = c • coeff u j := map_smul (atIndex G K W E m j) c u

theorem coeff_sub (u v : Space G K W E m) (j : ℤ) :
    coeff (u-v) j = coeff u j - coeff v j := map_sub (atIndex G K W E m j) u v

def Finite (G : Grid) (K : ℝ≥0∞) (W : Weights T) (u : ℤ → C(T, Jet E m)) :=
  Summable (fun j => weight W K (G.freq j) (u j))

theorem finite_coeff (u : Space G K W E m) : Finite G K W (coeff u) :=
  (hasSum_weight u).summable

theorem norm_enter (W : Weights T) (k : ℝ) (v : C(T, Jet E m)) :
    ‖enter W E m k v‖ = W.envelope k v := W.norm_encode k v

namespace Finite

variable {u : ℤ → C(T, Jet E m)}

/-- The input coefficients are not altered even at exceptional frequencies. -/
def toSpace (hu : Finite G K W u) : Space G K W E m :=
  ⟨fun j => enter (atFreq W K (G.freq j)) E m (G.freq j) (u j), by
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one, norm_enter]
    exact hu⟩

@[simp] theorem coefficient (hu : Finite G K W u) : coeff hu.toSpace = u := by
  funext j
  exact read_enter _ _

theorem norm (hu : Finite G K W u) :
    ‖hu.toSpace‖ = ∑' j, weight W K (G.freq j) (u j) := by
  have h := hasSum_weight hu.toSpace
  rw [coefficient] at h
  exact h.tsum_eq.symm

end Finite

/-- A multiplier may change any of the three weights, the cap, and the
vertical order. Its bound is checked one lattice frequency at a time. -/
structure Transform (G : Grid) (J K : ℝ≥0∞) (U W : Weights T)
    (E : Set ℝ) [CompactSpace E] (m n : ℕ) where
  symbol : ℤ → C(T, Jet E m) →ₗ[ℂ] C(T, Jet E n)
  cost : ℝ
  nonneg : 0 ≤ cost
  bound : ∀ j v, weight W K (G.freq j) (symbol j v) ≤ cost * weight U J (G.freq j) v

namespace Transform

variable (M : Transform G J K U W E m n)

theorem finite (u : Space G J U E m) :
    Finite G K W (fun j => M.symbol j (coeff u j)) :=
  Summable.of_nonneg_of_le (fun _ => weight_nonneg _ _ _ _)
    (fun _ => M.bound _ _) ((hasSum_weight u).summable.mul_left M.cost)

theorem bound_apply (u : Space G J U E m) :
    ‖(M.finite u).toSpace‖ ≤ M.cost * ‖u‖ := by
  rw [Finite.norm]
  exact hasSum_le (fun _ => M.bound _ _) (Summable.hasSum (M.finite u))
    ((hasSum_weight u).mul_left M.cost)

def linear : Space G J U E m →ₗ[ℂ] Space G K W E n where
  toFun u := (M.finite u).toSpace
  map_add' u v := by
    refine Capped.ext fun j => ?_
    rw [coeff_add, Finite.coefficient, Finite.coefficient, Finite.coefficient, coeff_add, map_add]
  map_smul' c u := by
    refine Capped.ext fun j => ?_
    rw [coeff_smul, Finite.coefficient, Finite.coefficient, coeff_smul, map_smul, RingHom.id_apply]

def map : Space G J U E m →L[ℂ] Space G K W E n :=
  M.linear.mkContinuous M.cost M.bound_apply

theorem norm_map : ‖M.map‖ ≤ M.cost :=
  ContinuousLinearMap.opNorm_le_bound _ M.nonneg M.bound_apply

theorem coefficient (u : Space G J U E m) (j : ℤ) :
    coeff (M.map u) j = M.symbol j (coeff u j) :=
  congrFun (M.finite u).coefficient j

end Transform

end GsqgSingular.Horizontal.Capped
