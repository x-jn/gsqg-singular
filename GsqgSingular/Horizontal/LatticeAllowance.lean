/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeTime

@[expose] public section

/-!
# Two independent time allowances in the path norm

The maps below preserve the coefficient paths. Only the denominators
in (nl:mass) change. The estimate for the quadratic remainder places
the product of both allowances on the output, with no loss depending
on their minima or on the length of the interval.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {a b r : ℝ}

def allowance (W : Weights T) (w : C(T, ℝ)) (hw : ∀ t, 0 < w t) : Weights T :=
  { W with w := W.w * w, w_pos := fun t => mul_pos (W.w_pos t) (hw t) }

def reweight (G : Grid) (K : ℝ≥0∞) (W : Weights T)
    (w : C(T, ℝ)) (hw : ∀ t, 0 < w t) : Mask G K K W (allowance W w hw) where
  scalar _ := 1
  cost := ‖reciprocal w hw‖
  nonneg := norm_nonneg _
  scale _ := le_rfl
  factor j t := by
    rw [norm_one, one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((reciprocal w hw).norm_coe_le_norm t)
      ((atFreq W K (G.freq j)).factor_pos _ _).le)
    have he : reciprocal w hw t = (↑(w t) : ℂ)⁻¹ := rfl
    rw [factor_eq, factor_eq, he, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw t).le]
    change Real.exp (W.ρ t * height K (G.freq j)) / (W.w t * w t) ≤ _
    exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

theorem reweight_coeff (w : C(T, ℝ)) (hw : ∀ t, 0 < w t)
    (u : Space G K W E m) (j : ℤ) :
    coeff ((reweight G K W w hw).map E m u) j = coeff u j := by
  rw [Mask.coefficient]
  exact one_smul ℂ _

theorem reweight_norm (w : C(T, ℝ)) (hw : ∀ t, 0 < w t) (u : Space G K W E m) :
    ‖(reweight G K W w hw).map E m u‖ =
      ‖(clock G K W E m (reciprocal w hw)).map u‖ := by
  rw [norm_eq, clock_norm]
  refine tsum_congr fun j => iSup_congr fun t => ?_
  rw [reweight_coeff]
  rfl

omit [CompactSpace T] in
theorem reciprocal_mul (w z : C(T, ℝ)) (hw : ∀ t, 0 < w t) (hz : ∀ t, 0 < z t) :
    reciprocal (w*z) (fun t => mul_pos (hw t) (hz t)) = reciprocal w hw * reciprocal z hz := by
  refine ContinuousMap.ext fun t => ?_
  change (↑(w t*z t) : ℂ)⁻¹ = (↑(w t) : ℂ)⁻¹ * (↑(z t) : ℂ)⁻¹
  rw [Complex.ofReal_mul,mul_inv_rev,mul_comm]

namespace Expansion.Local
variable {F : Expansion G W E m b a} (h : F.Local)

include h in
theorem reweighted_lipschitz (w : C(T, ℝ)) (hw : ∀ t, 0 < w t) (hr : a*r < 1)
    {x y : Space G K W E m} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(reweight G K W w hw).map E m ((F.series K).sum x - (F.series K).sum y)‖ ≤
      Series.majorant (m+1) (b * 2^m * a) a r * ‖(reweight G K W w hw).map E m (x-y)‖ := by
  rw [reweight_norm, reweight_norm]
  exact h.lipschitz _ hr hx hy

include h in
theorem reweighted_remainder (w z : C(T, ℝ))
    (hw : ∀ t, 0 < w t) (hz : ∀ t, 0 < z t) (hr : a*r < 1)
    (x u v : Space G K W E m) (hx : ‖x‖ + (‖u‖ + ‖v‖) ≤ r) :
    let Q := (F.nonlinear K).sum
    ‖(reweight G K W (w*z) (fun t => mul_pos (hw t) (hz t))).map E m
      (Q (x+u) - Q (x+v) - fderiv ℂ Q x (u-v))‖ ≤
      Series.constant m b a r *
        (‖(reweight G K W w hw).map E m u‖ + ‖(reweight G K W w hw).map E m v‖) *
        ‖(reweight G K W z hz).map E m (u-v)‖ := by
  intro Q
  simp only [reweight_norm, reciprocal_mul w z hw hz]
  exact h.weighted _ _ hr x u v hx

end Expansion.Local
end GsqgSingular.Horizontal.Capped
