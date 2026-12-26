/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffEnergyFourier
public import GsqgSingular.OffEnergyProduct

@[expose] public section

/-! # Transport by one component on the full resonance plane -/

noncomputable section
open scoped ContDiff
namespace GsqgSingular.OffCenter

namespace Exterior

open Galerkin

theorem raw_to_atom (m : ℕ) (d : Bool) {a : Coeff} (ha : Synthesis.Symmetric a) (b : Coeff)
    (p q : Mode) :
    atom m d a b p q (Rate.third p q) =
      (raw m d a b (p+q,p)).re / 2 := by
  rw [atom,raw,Rate.third,sub_eq_add_neg (-p) q,← neg_add]
  simp only [advectTerm,add_sub_cancel_left,Complex.star_def,ha (p+q),hsWeight,freq_neg]
  rw [show ((2 * (1 + freq (p+q) ^ 2)^m : ℝ) : ℂ) * a (-(p+q)) *
        (-(b p * (Complex.I * (slot d q : ℂ) * a q))) =
      ((2 * (1 + freq (p+q) ^ 2)^m * slot d q : ℝ) : ℂ) *
        (-Complex.I * b p * a q * a (-(p+q))) by push_cast; ring, Complex.re_ofReal_mul]
  ring

theorem hasSum_atom (m : ℕ) (d : Bool) {g b : Field} (hg : SmoothPeriodic g)
    (hb : SmoothPeriodic b) :
    HasSum (fun x : Mode × Mode => atom m d (fourier g) (fourier b) x.1 x.2
      (Rate.third x.1 x.2)) ((∑' k, pairing m g (advect d g b) k) / 2) := by
  let e := (Equiv.prodCongrRight (fun p : Mode => Equiv.addLeft p)).trans
    (Equiv.prodComm Mode Mode)
  have h := e.hasSum_iff.mpr (hasSum_raw m d hg hb)
  refine (h.div_const 2).congr_fun ?_
  rintro ⟨p,q⟩
  exact raw_to_atom m d (Synthesis.fourier_symmetric g) (fourier b) p q

theorem scalar_estimate (m : ℕ) (d : Bool) {g b : Field} (hg : SmoothPeriodic g)
    (hb : SmoothPeriodic b) :
    |∑' k, pairing m g (advect d g b) k| ≤
      priceConstant m * (∑' p, velocityCost m (fourier b) p) * hsEnergy m (fourier g) :=
  component_bound m d (Synthesis.moments hg) (Synthesis.moments hb)
    (hasSum_atom m d hg hb)

end Exterior
end GsqgSingular.OffCenter
