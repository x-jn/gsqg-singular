module

public import GsqgSingular.PropagatorWaveCore
public import GsqgSingular.PropagatorWindowTrace
public import GsqgSingular.HyperplaneWaveBounds

@[expose] public section

/-! # Losses for the principal wave

On the double terminal interval one can pay a fixed power of L for
the jet estimate. Its small error is then absorbed in the difference
between the exponents 1/3 and 1/4 of Q. The transported trace from the
left endpoint is treated separately.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal.VerticalJet
open Hyperplane (Schedule scaleQ scaleQ_pos power_vs_scale radius radius_pos)

variable {ε α Q L C K p a b d k D I x y : ℝ} {φ : ℝ → ℝ} {M i j : ℕ}

theorem wave_pay_source (C K : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      C * (Real.sqrt (scaleQ L))⁻¹ * K * L^42 ≤ scaleQ L ^ (-(1/3):ℝ) := by
  filter_upwards [power_vs_scale (C*K) 42 (by norm_num : (0:ℝ) < 1/6)] with L h
  have hp := scaleQ_pos L
  have he : scaleQ L ^ (-(1/3):ℝ)*Real.sqrt (scaleQ L) = scaleQ L ^ (1/6:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp]
    norm_num
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀
    (Real.sqrt_pos.mpr hp),he]
  exact h

theorem wave_pay_jet (i : ℕ) :
    ∀ᶠ L : ℝ in atTop, L^i*(2*scaleQ L^(-(1/3):ℝ)) ≤ scaleQ L^(-(1/4):ℝ) := by
  filter_upwards [power_vs_scale 2 i (by norm_num : (0:ℝ) < 1/12)] with L h
  rw [← mul_assoc,mul_comm (L^i)]
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (scaleQ_pos L).le _)).trans_eq ?_
  rw [← Real.rpow_add (scaleQ_pos L)]
  norm_num

theorem wave_pay_tail (hL : 0 ≤ L) (hQ : 0 ≤ Q)
    (h₁ : 2*Q^j*x ≤ Q^(-(1/3):ℝ)/2*y) (h₂ : L^i*(2*Q^(-(1/3):ℝ)) ≤ Q^(-(1/4):ℝ))
    (hy : 0 ≤ y) :
    L^i * (Q^j*x + Q^(-(1/3):ℝ)*y) ≤ Q^(-(1/4):ℝ)*y := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ hy)
  rw [mul_assoc (L^i)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL _)
  linarith only [h₁,mul_nonneg (Real.rpow_nonneg hQ (-(1/3):ℝ)) hy]

def waveDegree (α : ℝ) (M n : ℕ) :=
  jetPower α M n 2 + (traceDegree α M n + ((30*n+200)+1))

theorem waveDegree_ge (α : ℝ) (M n : ℕ) : 30*n+200+1 ≤ waveDegree α M n := by
  unfold waveDegree
  omega

theorem wave_term (hQ : 4 ≤ Q) (hx : 0 ≤ x) (hy : y ≤ Real.sqrt 2) (j : ℕ) :
    2*Q^j*y*x ≤ Q^(j+1)*x := by
  have hq : 0 < Q := by linarith only [hQ]
  rw [pow_succ]
  refine mul_le_mul_of_nonneg_right ?_ hx
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (show 2*y ≤ Q by
    linarith only [hy,hQ,show Real.sqrt 2 ≤ 2 from Real.sqrt_le_self_iff.mpr (.inr one_le_two)]) (pow_nonneg hq.le j)).trans_eq
      (mul_comm Q _)

variable (w : StripProfile α ε φ) {S : Schedule a b d}
    {X : ℝ → Jet (domain ε) M} {x₀ : Jet (domain ε) M}

theorem wave_early (n : ℕ) (h : w.SpeedEstimate M C) (hC : C ∈ Icc 0 Q)
    (hQ : 4 ≤ Q) (hp : p ∈ Icc a b) (hlen : b-a ≤ Q^2)
    (hw : ∀ t ∈ Icc a b, S.lam t + S.shear t ≤ Q^n)
    (hX : Solves (w.jetField S M 1) 0 a b a x₀ X)
    (hi : ‖x₀‖ ≤ Q^(traceDegree α M n) * ‖w.embed M (X a)‖)
    (hI : 0 ≤ I) (hE : ∀ t ∈ Icc a p, ‖w.embed M (X t)‖ ≤ Q^(30*n+200+1)*I) :
    ∀ t ∈ Icc a p, ‖X t‖ ≤ Q^(waveDegree α M n)*I := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hq₀ := zero_lt_one.trans_le hq
  have ha := left_mem_Icc.mpr (hp.1.trans hp.2)
  have hw' (t : ℝ) (ht : t ∈ Icc a p) : S.lam t ≤ Q^n ∧ S.shear t ≤ Q^n := by
    have ht' := Icc_subset_Icc_right hp.2 ht
    exact ⟨(le_add_of_nonneg_right (S.shear_nonneg _ ht')).trans (hw t ht'),
      (le_add_of_nonneg_left (S.lam_nonneg _ ht')).trans (hw t ht')⟩
  let J := Q^(traceDegree α M n)*(Q^(30*n+200+1)*I)
  have hi' : ‖x₀‖ + (∫ _ in a..p, ‖(0 : Jet (domain ε) M)‖) ≤ J := by
    simp only [norm_zero,intervalIntegral.integral_zero,add_zero]
    exact hi.trans (mul_le_mul_of_nonneg_left (hE _ (left_mem_Icc.mpr hp.1)) (by positivity))
  have he' (t : ℝ) (ht : t ∈ Icc a p) : ‖w.embed M (X t)‖ ≤ J :=
    (hE t ht).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq))
  have hl : 1*(p-a) ≤ Q^2 := by rw [one_mul]; exact (sub_le_sub hp.2 le_rfl).trans hlen
  have hsol := w.jet_growth n 2 h hC hQ zero_le_one le_rfl hp.2 hw' hl
    (hX.restrict ha hp) (left_mem_Icc.mpr hp.1) intervalIntegrable_const hi' he'
  intro t ht
  refine (hsol t ht).trans_eq ?_
  unfold J waveDegree
  rw [pow_add Q (jetPower α M n 2),pow_add Q (traceDegree α M n)]
  ring

end GsqgSingular.Propagator.StripProfile
