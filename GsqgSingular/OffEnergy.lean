/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffEnergySingle

@[expose] public section

/-! # Sobolev energy of a periodic scalar in a general smooth external field -/

noncomputable section
open scoped ContDiff
namespace GsqgSingular.OffCenter

open Exterior

variable {g : Field} {v : Point → Point}

private theorem components (hv : ContDiff ℝ ∞ v) (hp : Periodic v) :
    SmoothPeriodic (fun x => (v x).1) ∧ SmoothPeriodic (fun x => (v x).2) :=
  ⟨⟨hv.fst,fun x n => congrArg Prod.fst (hp x n)⟩,
    ⟨hv.snd,fun x n => congrArg Prod.snd (hp x n)⟩⟩

private theorem decompose (m : ℕ) (hg : SmoothPeriodic g) (hv : ContDiff ℝ ∞ v)
    (hp : Periodic v) (k : Mode) :
    2 * hsWeight m k * (star (fourier g k) *
      fourier (fun x => -(fderiv ℝ g x (v x))) k).re =
    pairing m g (advect false g (fun x => (v x).1)) k +
    pairing m g (advect true g (fun x => (v x).2)) k := by
  obtain ⟨h₁,h₂⟩ := components hv hp
  have he : (fun x => -(fderiv ℝ g x (v x))) =
      (fun x => advect false g (fun y => (v y).1) x +
        advect true g (fun y => (v y).2) x) := by
    funext x
    rw [EnergyUnique.gradient_components]
    simp [advect,axis,add_comm]
  unfold pairing
  rw [he,FourierDeriv.fourier_add (continuous_advect false hg h₁)
    (continuous_advect true hg h₂),mul_add, Complex.add_re,mul_add]

/-- Absolute convergence holds before cancellation, including when the
external field fails to preserve area. -/
theorem external_summable (m : ℕ) (hg : SmoothPeriodic g)
    (hv : ContDiff ℝ ∞ v) (hp : Periodic v) :
    Summable (fun k => 2 * hsWeight m k * (star (fourier g k) *
      fourier (fun x => -(fderiv ℝ g x (v x))) k).re) := by
  obtain ⟨h₁,h₂⟩ := components hv hp
  exact ((pairing_summable m false hg h₁).add
    (pairing_summable m true hg h₂)).congr fun k => (decompose m hg hv hp k).symm

/-- Constant advection is free. At order m ≥ 1 the coefficient
requires only m weighted powers on the velocity. -/
def extPrice (m : ℕ) (v : Point → Point) : ℝ :=
  ∑' k, price m k * (‖fourier (fun x => (v x).1) k‖ + ‖fourier (fun x => (v x).2) k‖)

theorem extPrice_nonneg (m : ℕ) (v : Point → Point) : 0 ≤ extPrice m v :=
  tsum_nonneg fun k => mul_nonneg (price_nonneg m k) (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem extPrice_summable (m : ℕ) (hv : ContDiff ℝ ∞ v) (hp : Periodic v) :
    Summable (fun k => price m k *
      (‖fourier (fun x => (v x).1) k‖ + ‖fourier (fun x => (v x).2) k‖)) :=
  (extWeight_summable m hv hp).of_nonneg_of_le
    (fun k => mul_nonneg (price_nonneg _ _) (by positivity))
    (fun k => mul_le_mul_of_nonneg_right (price_le m k) (by positivity))

theorem extPrice_le_prev (m : ℕ) (hv : ContDiff ℝ ∞ v) (hp : Periodic v) :
    extPrice m v ≤ extWeight (m-1) v :=
  (extPrice_summable m hv hp).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (price_le_prev m k) (by positivity))
    (extWeight_summable (m-1) hv hp)

theorem extPrice_le (m : ℕ) (hv : ContDiff ℝ ∞ v) (hp : Periodic v) :
    extPrice m v ≤ extWeight m v :=
  (extPrice_summable m hv hp).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (price_le m k) (by positivity))
    (extWeight_summable m hv hp)

theorem priceConstant_le (m : ℕ) : priceConstant m ≤ extConstant m := by
  unfold extConstant
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  cases m <;> norm_num [priceConstant]

/-- The bound uses no hypothesis on the divergence. -/
theorem external_refined (m : ℕ) (hg : SmoothPeriodic g)
    (hv : ContDiff ℝ ∞ v) (hp : Periodic v) :
    |∑' k, 2 * hsWeight m k * (star (fourier g k) *
      fourier (fun x => -(fderiv ℝ g x (v x))) k).re| ≤
      priceConstant m * extPrice m v * hsEnergy m (fourier g) := by
  obtain ⟨h₁,h₂⟩ := components hv hp
  simp_rw [decompose m hg hv hp]
  rw [(pairing_summable m false hg h₁).tsum_add
    (pairing_summable m true hg h₂)]
  refine (abs_add_le _ _).trans ((add_le_add (scalar_estimate m false hg h₁)
    (scalar_estimate m true hg h₂)).trans_eq ?_)
  have he : extPrice m v =
      (∑' p, velocityCost m (fourier (fun x => (v x).1)) p) +
      (∑' p, velocityCost m (fourier (fun x => (v x).2)) p) := by
    unfold extPrice
    simp_rw [mul_add]
    exact (velocityCost_summable m (Synthesis.moments h₁)).tsum_add
      (velocityCost_summable m (Synthesis.moments h₂))
  rw [he]
  ring

/-- The constant is independent of the frequencies present in either
input. The external field supplies m + 1 weighted powers, including
the possible divergence of the zeroth order transport operator. -/
theorem external_bound (m : ℕ) (hg : SmoothPeriodic g)
    (hv : ContDiff ℝ ∞ v) (hp : Periodic v) :
    |∑' k, 2 * hsWeight m k * (star (fourier g k) *
      fourier (fun x => -(fderiv ℝ g x (v x))) k).re| ≤
      extConstant m * extWeight m v * hsEnergy m (fourier g) := by
  refine (external_refined m hg hv hp).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg (energyCost_nonneg m (fourier g)))
  exact mul_le_mul (priceConstant_le m) (extPrice_le m hv hp)
    (extPrice_nonneg m v)
    (extConstant_pos m).le

end GsqgSingular.OffCenter
