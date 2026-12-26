/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffEnergyWeight

@[expose] public section

/-! # From the pairwise transport identity to separated Fourier costs -/

noncomputable section
open scoped ContDiff
namespace GsqgSingular.OffCenter

namespace Exterior

open Galerkin

/-- The slot p of the external field is fixed during the exchange of q and r. -/
def atom (m : ℕ) (d : Bool) (a b : Coeff) (p q r : Mode) : ℝ :=
  hsWeight m r * slot d q * (-Complex.I * b p * a q * a r).re

def velocityCost (m : ℕ) (b : Coeff) (p : Mode) : ℝ :=
  price m p * ‖b p‖

def energyCost (m : ℕ) (a : Coeff) (q : Mode) : ℝ :=
  hsWeight m q * ‖a q‖ ^ 2

theorem velocityCost_nonneg (m : ℕ) (b : Coeff) (p : Mode) :
    0 ≤ velocityCost m b p :=
  mul_nonneg (price_nonneg _ _) (norm_nonneg _)

theorem velocityCost_summable (m : ℕ) {b : Coeff} (hb : Synthesis.Moments b) :
    Summable (velocityCost m b) :=
  (hb (m+1)).of_nonneg_of_le (velocityCost_nonneg _ _)
    (fun p => mul_le_mul_of_nonneg_right (price_le m p) (norm_nonneg _))

theorem energyCost_nonneg (m : ℕ) (a : Coeff) (q : Mode) :
    0 ≤ energyCost m a q :=
  mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _)

theorem two_slots (m : ℕ) (a : Coeff) (q r : Mode) :
    Real.sqrt (hsWeight m q) * ‖a q‖ * (Real.sqrt (hsWeight m r) * ‖a r‖) ≤
      (energyCost m a q + energyCost m a r) / 2 := by
  have h := sq_nonneg (Real.sqrt (hsWeight m q) * ‖a q‖ -
    Real.sqrt (hsWeight m r) * ‖a r‖)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (Triad.weight_nonneg _ _),
    Real.sq_sqrt (Triad.weight_nonneg _ _)] at h
  unfold energyCost
  linarith only [h]

theorem atom_pair (m : ℕ) (d : Bool) (a b : Coeff) {p q r : Mode} :
    atom m d a b p q r + atom m d a b p r q =
      (hsWeight m r * slot d q + hsWeight m q * slot d r) *
        (-Complex.I * b p * a q * a r).re := by
  unfold atom
  rw [mul_right_comm (-Complex.I * b p) (a r) (a q), add_mul]

theorem atom_bound (m : ℕ) (d : Bool) (a b : Coeff) {p q r : Mode} (h : p+q+r=0) :
    ‖atom m d a b p q r + atom m d a b p r q‖ ≤
      (priceConstant m / 2) *
        (velocityCost m b p * energyCost m a q + velocityCost m b p * energyCost m a r) := by
  rw [Real.norm_eq_abs, atom_pair, abs_mul]
  refine (mul_le_mul (sharp_bound m d h) (Complex.abs_re_le_norm _)
    (abs_nonneg _) ((abs_nonneg _).trans (sharp_bound m d h))).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul]
  let D := priceConstant m * velocityCost m b p
  have hn : 0 ≤ D := mul_nonneg (priceConstant_pos m).le (velocityCost_nonneg _ _ _)
  calc
    _ = D * (Real.sqrt (hsWeight m q) * ‖a q‖ *
        (Real.sqrt (hsWeight m r) * ‖a r‖)) := by unfold D velocityCost; ring
    _ ≤ D * ((energyCost m a q + energyCost m a r) / 2) :=
      mul_le_mul_of_nonneg_left (two_slots m a q r) hn
    _ = _ := by unfold D; ring

/-- Sum a separable majorant after the same lattice involution used
on the signed transport form. -/
theorem component_bound (m : ℕ) (d : Bool) {a b : Coeff}
    (ha : Synthesis.Moments a) (hb : Synthesis.Moments b) {A : ℝ}
    (h : HasSum (fun x : Mode × Mode =>
      atom m d a b x.1 x.2 (Rate.third x.1 x.2)) (A / 2)) :
    |A| ≤ priceConstant m * (∑' p, velocityCost m b p) * hsEnergy m a := by
  let σ := Equiv.prodCongrRight (fun k : Mode => Equiv.subLeft (-k))
  have he : HasSum (energyCost m a) (hsEnergy m a) := (Rate.summable_hs m ha).hasSum
  have hv : HasSum (velocityCost m b) (∑' p, velocityCost m b p) := (velocityCost_summable m hb).hasSum
  have hprod := hv.mul he (hv.summable.mul_of_nonneg he.summable
    (velocityCost_nonneg _ _) (energyCost_nonneg _ _))
  have hsum := h.add (σ.hasSum_iff.mpr h)
  have hmaj := (hprod.add (σ.hasSum_iff.mpr hprod)).mul_left (priceConstant m / 2)
  rw [show A/2 + A/2 = A by ring] at hsum
  have H := hsum.norm_le_of_bounded hmaj (by
    rintro ⟨p,q⟩
    change ‖atom m d a b p q (-p-q) + atom m d a b p (-p-q) (-p-(-p-q))‖ ≤
      (priceConstant m / 2) *
        (velocityCost m b p * energyCost m a q + velocityCost m b p * energyCost m a (-p-q))
    rw [sub_sub_cancel]
    exact atom_bound m d a b (Rate.resonance p q))
  rw [Real.norm_eq_abs] at H
  exact H.trans_eq (by ring)

end Exterior
end GsqgSingular.OffCenter
