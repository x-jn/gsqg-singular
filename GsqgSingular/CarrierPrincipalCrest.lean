/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalVelocity
public import GsqgSingular.CarrierPrincipalField

@[expose] public section

/-!
# Direction of motion of the linear principal crest

In the final interval, the derivative at zero horizontal phase is
strictly negative on the full upper band. This is a statement about
the moving principal wave and includes both time endpoints.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
namespace GsqgSingular.Carrier.Principal
open Set Filter Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph Propagator WeightedStep
open Hyperplane (scaleMu scaleQ scaleQ_pos)
open scoped ENNReal

variable {α ε R M C d ν k : ℝ} {m i : ℕ} {φ : ℝ → ℝ} {P : Moving}
    {u v : Jet (domain ε) m}

def axis (U : C(P.Time, Jet (domain ε) m)) (y t : ℝ) : ℝ :=
  2 * (value 0 (extend U t) y).re

theorem axis_eq (h₀ : 0 < ε) (hε : ε ≤ 1/10) (G : Grid) (K : ℝ≥0∞)
    (U : C(P.Time, Jet (domain ε) m)) (t : P.Time) {y : ℝ} (hy : y ∈ domain ε) :
    axis (P := P) U y t = field (ell G K P.W h₀ hε U) t (0,y) := by
  rw [axis, extend_on _ t.property, ell_field h₀ hε G _ _ _ _ _ hy]
  simp [GraphKernel.phase]

theorem axis_derivative {U V : C(P.Time, Jet (domain ε) m)}
    (h : P.TimeDeriv U V) (t : P.Time) {y : ℝ} (hy : y ∈ domain ε) :
    HasDerivWithinAt (axis (P := P) U y) (2 * (value 0 (V t) y).re) (Icc P.a 0) t.val :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _
    (value_time P h t ⟨y,hy⟩)).const_mul 2

theorem crest_price (C : ℝ) (hν : 0 < ν) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, 2*C*scaleQ L ^ (-(1/4):ℝ) ≤ ν*scaleMu L*d := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Hyperplane.power_vs_scale (2*C/(ν*d)) 40 (by norm_num : (0:ℝ) < 1/4)] with L hL h
  have hQ := scaleQ_pos L
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hν hd)] at h
  rw [Real.rpow_neg hQ.le, scaleMu, mul_right_comm ν, ←div_eq_mul_inv,
    ←div_eq_mul_inv,div_le_div_iff₀ (Real.rpow_pos_of_pos hQ _) (pow_pos hL _),mul_comm (ν*d)]
  exact h

theorem crest_sign {y r δ : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hs : (value 0 u y).re ≤ -d) (he : ‖v - k • (r • u)‖ ≤ δ * r)
    (hp : 2*δ ≤ k*d) :
    2 * (value 0 v y).re ≤ -(k*d*r) := by
  have h := (le_abs_self (value 0 (v - k • (r • u)) y).re).trans
    ((Complex.abs_re_le_norm _).trans ((value_le _ _ _).trans
      ((norm_component_le _ _ _ _).trans he)))
  simp only [Horizontal.value_sub, Pi.sub_apply, value_real, Complex.sub_re,
    Complex.re_ofReal_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_right hp hr.le,
    mul_le_mul_of_nonneg_left hs (mul_pos hk hr).le]

theorem moving_crest (w : StripProfile α ε φ) (m : ℕ)
    (hν : 0 < ν) (hR : 0 ≤ R) (hM : 0 ≤ M) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, ∀ {E : ℝ} (A : Motion L E) (b c i : ℕ)
      (u : Jet (domain ε) m) (U : C(Icc A.s (0:ℝ), Jet (domain ε) m)),
      A.f ∈ Icc ν R → ‖u‖ ≤ M → (∀ y ∈ Band.I ε, (value 0 u y).re ≤ -d) →
      w.graphMatrix m (A.f,0) u = (A.f * scaleMu L) • u →
      let P := A.clock α b c
      InTime P i u U → P.TimeDeriv U (rate w A.scalePath A.shearPath U) →
      ∀ t : P.Time, (t:ℝ) ∈ P.J → ∀ y ∈ Band.I ε,
        ∃ v : ℝ, HasDerivWithinAt (axis (P := P) U y) v (Icc A.s 0) t.val ∧
          v ≤ -(A.f * scaleMu L * d * P.r t) ∧ -(A.f * scaleMu L * d * P.r t) < 0 := by
  obtain ⟨C,_,hs⟩ := moving_speed w m hR hM
  filter_upwards [crest_price C hν hd] with L hL
  intro E A b c i u U hf hu hd' he P h ht t hJ y hy
  have hμ := inv_pos.mpr (pow_pos A.positive 40)
  have hk : 0 < A.f * scaleMu L := mul_pos A.freq hμ
  have hr := P.r_pos t
  refine ⟨_,axis_derivative (P := P) ht t (show y ∈ domain ε from Or.inr hy),?_,
    neg_neg_of_pos (mul_pos (mul_pos hk hd) hr)⟩
  refine crest_sign hk hr (hd' y hy) (hs A b c i u U hf.2 hu he h t hJ) ?_
  rw [←mul_assoc]
  exact hL.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf.1 hμ.le) hd.le)

end GsqgSingular.Carrier.Principal
