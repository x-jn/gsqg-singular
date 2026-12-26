/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PropagatorClock
public import GsqgSingular.PropagatorJetMoving

@[expose] public section

/-!
# Constants for a moving strip

The early analytic cost and the change between two successive vertical
weights are treated separately. The bounds are independent of all
selected horizontal frequencies and of the moving initial time.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter Propagator Hyperplane
open scoped Real

variable {F L P f Q α s S E A : ℝ} {M b c d e : ℕ} {lam B : ℝ → ℝ}

theorem clock_pair_early (h : TimeChange.Evolution s Q S f E lam B)
    (hQ : 1 ≤ Q) (hS : 0 < S) :
    ∀ t ∈ Icc s (-S), lam t ≤ Q^⌈E⌉₊ ∧ B t ≤ Q^⌈E⌉₊ := by
  intro t ht
  have ht' := Icc_subset_Icc_right (neg_nonpos.mpr hS.le) ht
  have hc := clock_bound h hQ hS.le t ht'
  exact ⟨(le_add_of_nonneg_right (h.pos t ht').2.le).trans hc,
    (le_add_of_nonneg_left (h.pos t ht').1.le).trans hc⟩

theorem clock_pair_late (h : TimeChange.Evolution s Q S f E lam B)
    (hQ : 1 ≤ Q) (hS : 0 < S) (hf : 0 < f) (hF : f ≤ F) :
    ∀ t ∈ Icc (-S) 0, lam t ≤ F+1 ∧ B t ≤ F+1 := by
  intro t ht
  have ht' : t ∈ Icc (-2*S) 0 := Icc_subset_Icc_left (by linarith only [hS]) ht
  have ht'' : t ∈ Icc s 0 := Icc_subset_Icc_left h.start.le ht'
  have hq : 1 ≤ √Q := by simpa using Real.sqrt_le_sqrt hQ
  have hi := (inv_anti₀ zero_lt_one hq).trans_eq inv_one
  have hb := (clock_close h (zero_lt_one.trans_le hQ) t ht').trans hi
  constructor
  · linarith only [hF,hb,(h.pos t ht'').2,le_abs_self (lam t - f)]
  · linarith only [hf,hF,hb,abs_nonneg (lam t-f)]

theorem inverse_rate (hQ : 1 ≤ Q) (hp : P ∈ Icc 1 (L^20))
    (hL : L^20 ≤ Q) (hF : 0 < F) (hf : F ≤ f) (hQ' : 64/F ≤ Q) :
    1/rate f P (Q^2) ∈ Icc (0:ℝ) (Q^4) := by
  have hq := zero_lt_one.trans_le hQ
  have hP := zero_lt_one.trans_le hp.1
  have hf' := hF.trans_le hf
  refine ⟨(by unfold rate baseRadius; positivity),?_⟩
  have h₁ : 64 / f ≤ Q :=
    (div_le_div_of_nonneg_left (by norm_num) hF hf).trans hQ'
  calc
    _ = (64/f) * P * Q^2 := by unfold rate baseRadius; field_simp; ring
    _ ≤ Q * Q * Q^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul h₁ (hp.2.trans hL) hP.le hq.le) (sq_nonneg _)
    _ = _ := by ring

theorem jet_power (hL : 1 ≤ L) (hQ : 1 ≤ Q)
    (hsize : L^(40*singularOrder α) ≤ Q) (hbc : b+1 ≤ c) :
    Q^b ≤ jetRatio α L * Q^c := by
  have hl := zero_lt_one.trans_le hL
  have hq := zero_lt_one.trans_le hQ
  rw [jetRatio,one_div,inv_pow,← pow_mul,inv_mul_eq_div]
  apply (le_div_iff₀ (by positivity : 0 < L^(40*singularOrder α))).mpr
  refine (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ Q^b)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ hQ hbc

theorem trace_gain (hQ : 1 ≤ Q) (hF : 2 + lowFactor M F ≤ Q) (d : ℕ) :
    2 + lowFactor M F * Q^d ≤ Q^(d+1) := by
  have hq := zero_lt_one.trans_le hQ
  rw [pow_succ']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hF (pow_nonneg hq.le d))
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hQ)) le_rfl

/-- Exponents C₆=b and C₇=c. A single strict step between adjacent
powers pays the analytic cutoff and the change of radius. -/
theorem power_gap (hL : 1 ≤ L) (hl : 41 ≤ Real.log L)
    (hG : 4*(1 + lowFactor M F) ≤ L)
    (hA : 0 ≤ A) (hm : 0 < f) (hF : 2 + lowFactor M F ≤ scaleQ L)
    (hD : 3 + 2*A*(1/f) ≤ scaleQ L^e) (hgap : e*(M+1)+(d+1)+b+1 ≤ c) :
    earlyGain M F (scaleQ L^d) A f * scaleQ L^b ≤
      (1/L^40)/4 * scaleQ L^c := by
  have hq := scaleQ_pos L
  have he := trace_gain (scaleQ_ge_one L) hF d
  have h := earlyGain_gap (Q := scaleQ L) (d := e) (e := ((d+1:ℕ):ℝ))
    (C₆ := b) (C₇ := c) hL hl hG
    (pow_nonneg hq.le d) hA hm rfl
    (by rw [Real.rpow_natCast]; exact he)
    (by rw [Real.rpow_natCast]; exact hD)
    (by exact_mod_cast hgap)
  simpa only [Real.rpow_natCast] using h

end GsqgSingular.WeightedStep
