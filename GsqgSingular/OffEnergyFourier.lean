/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffEnergyWeight

@[expose] public section

/-! # The signed transport term with a prescribed spatial coefficient -/

noncomputable section
open scoped ContDiff
namespace GsqgSingular.OffCenter

namespace Exterior

open Galerkin

/-- Coordinate vectors in the chosen lifts. -/
def axis (d : Bool) : Point := if d then (0,1) else (1,0)

def advect (d : Bool) (g b : Field) : Field :=
  fun x => -(b x * fderiv ℝ g x (axis d))

theorem continuous_advect (d : Bool) {g b : Field}
    (hg : SmoothPeriodic g) (hb : SmoothPeriodic b) : Continuous (advect d g b) :=
  (hb.1.continuous.mul (Decay.smooth_periodic_deriv hg (axis d)).1.continuous).neg

theorem fourier_derivative (d : Bool) {g : Field} (hg : SmoothPeriodic g) (k : Mode) :
    fourier (fun x => fderiv ℝ g x (axis d)) k =
      Complex.I * (slot d k : ℂ) * fourier g k := by
  have h : ContDiff ℝ 1 g := hg.1.of_le (by simp)
  cases d
  · simpa [axis,slot] using FourierDeriv.fourier_fst h hg.2 k
  · simpa [axis,slot] using FourierDeriv.fourier_snd h hg.2 k

def advectTerm (d : Bool) (a b : Coeff) (p q : Mode) : ℂ :=
  -(b p * (Complex.I * (slot d q : ℂ) * a q))

theorem advect_hasSum (d : Bool) {g b : Field}
    (hg : SmoothPeriodic g) (hb : SmoothPeriodic b) (k : Mode) :
    HasSum (fun p => advectTerm d (fourier g) (fourier b) p (k-p))
      (fourier (advect d g b) k) := by
  unfold advect
  rw [Interaction.fourier_neg]
  refine (Interaction.product_hasSum hb
    (Decay.smooth_periodic_deriv hg (axis d)).1.continuous k).neg.congr_fun ?_
  intro p
  rw [fourier_derivative d hg, advectTerm]

/-- Absolute convergence precedes the exchange of q and r. The first
moment of the transported scalar controls the factor at k − p. -/
def raw (m : ℕ) (d : Bool) (a b : Coeff) (x : Mode × Mode) : ℂ :=
  ((2 * hsWeight m x.1 : ℝ) : ℂ) * star (a x.1) * advectTerm d a b x.2 (x.1 - x.2)

theorem raw_summable (m : ℕ) (d : Bool) {a b : Coeff}
    (ha : Synthesis.Moments a) (hb : Synthesis.Moments b) :
    Summable (raw m d a b) := by
  let B := ∑' k, Decay.weight k ^ 1 * ‖a k‖
  have hn (m : ℕ) (k : Mode) : 0 ≤ Decay.weight k ^ m * ‖a k‖ :=
    mul_nonneg (pow_nonneg (Decay.weight_pos _).le _) (norm_nonneg _)
  have hd (q : Mode) : |slot d q| * ‖a q‖ ≤ B := by
    refine le_trans ?_ ((ha 1).le_tsum q (fun j _ => hn 1 j))
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right ((slot_le d q).trans (Rate.freq_le q)) (norm_nonneg _)
  have h := (ha (2*m)).mul_of_nonneg hb.summable (hn _) (fun _ => norm_nonneg _)
  refine (h.mul_left (2 * B)).of_norm_bounded ?_
  rintro ⟨k,p⟩
  have hk := Decay.weight_pos k
  change ‖raw m d a b (k,p)‖ ≤ 2 * B * (Decay.weight k ^ (2*m) * ‖a k‖ * ‖b p‖)
  rw [raw,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) (Triad.weight_nonneg m k) :
      0 ≤ 2 * hsWeight m k),norm_star,advectTerm,norm_neg,norm_mul,norm_mul,
    norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul]
  calc
    _ ≤ 2 * Decay.weight k ^ (2*m) * ‖a k‖ * (‖b p‖ * B) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Rate.weight_le m k) (by norm_num)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _)) (by positivity) (by positivity)
    _ = _ := by ring

def pairing (m : ℕ) (g f : Field) (k : Mode) : ℝ :=
  2 * hsWeight m k * (star (fourier g k) * fourier f k).re

theorem inner_series (m : ℕ) (d : Bool) {g b : Field}
    (hg : SmoothPeriodic g) (hb : SmoothPeriodic b) (k : Mode) :
    (∑' p, raw m d (fourier g) (fourier b) (k,p)).re =
      pairing m g (advect d g b) k := by
  simp only [raw,tsum_mul_left,(advect_hasSum d hg hb k).tsum_eq, mul_assoc,
    Complex.re_ofReal_mul,pairing]

theorem pairing_summable (m : ℕ) (d : Bool) {g b : Field}
    (hg : SmoothPeriodic g) (hb : SmoothPeriodic b) :
    Summable (pairing m g (advect d g b)) := by
  have h := raw_summable m d (Synthesis.moments hg) (Synthesis.moments hb)
  exact (Complex.hasSum_re h.prod.hasSum).summable.congr (inner_series m d hg hb)

theorem hasSum_raw (m : ℕ) (d : Bool) {g b : Field}
    (hg : SmoothPeriodic g) (hb : SmoothPeriodic b) :
    HasSum (fun x => (raw m d (fourier g) (fourier b) x).re)
      (∑' k, pairing m g (advect d g b) k) := by
  have h := raw_summable m d (Synthesis.moments hg) (Synthesis.moments hb)
  have he : (∑' x, raw m d (fourier g) (fourier b) x).re =
      ∑' k, pairing m g (advect d g b) k := by
    rw [h.tsum_prod,Complex.re_tsum h.prod]
    exact tsum_congr (inner_series m d hg hb)
  rw [← he]
  exact Complex.hasSum_re h.hasSum

end Exterior
end GsqgSingular.OffCenter
