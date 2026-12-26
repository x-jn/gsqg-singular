/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileCap

@[expose] public section

/-!
# Infinite sums for capped energies

The coefficients have two finite Wiener moments. No summability at
the Sobolev order entering the cap is used to justify reindexing.
-/

noncomputable section
namespace GsqgSingular.FirstProfile.Cap

open Galerkin Galerkin.Rate

def Moment (a : Coeff) (j : ℕ) := Summable (fun k => Decay.weight k ^ j * ‖a k‖)
def moment (a : Coeff) (j : ℕ) := ∑' k, Decay.weight k ^ j * ‖a k‖

variable {a b : Coeff} {j i : ℕ} {α : ℝ}

theorem Moment.mono (h : Moment a j) (hij : i ≤ j) : Moment a i := by
  unfold Moment at *
  exact h.of_nonneg_of_le (fun k => mul_nonneg
    (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Decay.one_le_weight k) hij) (norm_nonneg _))

theorem Moment.norm (h : Moment a j) : Summable (fun k => ‖a k‖) := by
  simpa only [Moment,pow_zero,one_mul] using h.mono (Nat.zero_le j)

theorem moment_nn (a : Coeff) (j : ℕ) : 0 ≤ moment a j :=
  tsum_nonneg (fun k => mul_nonneg (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _))

theorem control_le (ha : 1 < α) (hu : α ≤ 2) (h : Moment a 2) :
    control α a ≤ moment a 2 := by
  have hp (k : Mode) : freq k ^ α * ‖a k‖ ≤ Decay.weight k ^ 2 * ‖a k‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow (freq_nonneg _) (Rate.freq_le _) (zero_lt_one.trans ha).le).trans
      (Real.rpow_le_rpow_of_exponent_le (Decay.one_le_weight k) hu)
  unfold Moment at h
  exact (h.of_nonneg_of_le (fun k =>
    mul_nonneg (Real.rpow_nonneg (freq_nonneg k) α) (norm_nonneg _)) hp).tsum_le_tsum hp h

variable (n : ℕ)

theorem summable_energy (m : ℕ) (h : Moment a j) :
    Summable (fun k => weight n m k * ‖a k‖^2) := by
  let B := ∑' k, ‖a k‖
  have hb (k) : ‖a k‖ ≤ B := h.norm.le_tsum k (fun _ _ => norm_nonneg _)
  refine ((h.norm.mul_left (n:ℝ)).mul_right B).of_nonneg_of_le
    (fun k => mul_nonneg (weight_nonneg _ _ _) (sq_nonneg _)) ?_
  intro k
  rw [sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    (hb k) (norm_nonneg _) (by positivity)

theorem energy_nn (m : ℕ) (a : Coeff) : 0 ≤ energy n m a :=
  tsum_nonneg (fun k => mul_nonneg (weight_nonneg n m k) (sq_nonneg _))

def rate (α : ℝ) (m : ℕ) (b a : Coeff) :=
  ∑' k, 2 * weight n m k * (star (a k) * rhs α b a k).re

def raw (α : ℝ) (m : ℕ) (b a : Coeff) (x : Mode × Mode) : ℂ :=
  ((2 * weight n m x.1 : ℝ) : ℂ) * star (a x.1) * rhsTerm α b a x.2 (x.1-x.2)

theorem summable_raw (hu : α ≤ 2) (m : ℕ) (ha : Moment a 1) (hb : Moment b 1) :
    Summable (raw n α m b a) := by
  let B := ∑' k, ‖a k‖
  have hB (k) : ‖a k‖ ≤ B := ha.norm.le_tsum k (fun _ _ => norm_nonneg _)
  have hB₀ := (norm_nonneg _).trans (hB 0)
  have hn (a : Coeff) (k : Mode) : 0 ≤ Decay.weight k ^ 1 * ‖a k‖ :=
    mul_nonneg (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _)
  unfold Moment at ha hb
  have h := ha.mul_of_nonneg hb (hn a) (hn b)
  refine (h.mul_left (2 * n * B)).of_norm_bounded ?_
  rintro ⟨k,p⟩
  have hdet : wedge p (k-p) = wedge p k := by
    have he := wedge_add_right p (k-p) p
    rwa [sub_add_cancel, wedge_self, add_zero, eq_comm] at he
  have hd := (abs_wedge_le p k).trans
    (mul_le_mul (Rate.freq_le p) (Rate.freq_le k) (freq_nonneg _) (Decay.weight_pos _).le)
  have hk := Decay.weight_pos k
  have hp := Decay.weight_pos p
  have hw := weight_nonneg n m k
  simp only [raw,rhsTerm,hdet,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hw,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * n * ‖a k‖ * (Decay.weight p * Decay.weight k * 1 * ‖b p‖ * B) := by
      gcongr
      · exact min_le_right _ _
      · exact Synthesis.symbol_bound α hu p
      · exact hB _
    _ = _ := by rw [pow_one,pow_one]; ring

theorem hasSum_raw (hu : α ≤ 2) (m : ℕ) (ha : Moment a 1) (hb : Moment b 1) :
    HasSum (fun x => (raw n α m b a x).re) (rate n α m b a) := by
  have H := summable_raw n hu m ha hb
  suffices (∑' x, raw n α m b a x).re = rate n α m b a by
    rw [← this]
    exact Complex.hasSum_re H.hasSum
  rw [H.tsum_prod, Complex.re_tsum H.prod]
  apply tsum_congr
  intro k
  simp only [raw, tsum_mul_left, mul_assoc, Complex.re_ofReal_mul, rhs]

theorem summable_rate (hu : α ≤ 2) (m : ℕ) (ha : Moment a 1) (hb : Moment b 1) :
    Summable (fun k => 2 * weight n m k * (star (a k) * rhs α b a k).re) := by
  have h := Complex.hasSum_re (summable_raw n hu m ha hb).prod.hasSum
  simpa only [raw, tsum_mul_left, mul_assoc, Complex.re_ofReal_mul, rhs] using h.summable

def single (α : ℝ) (m : ℕ) (b a : Coeff) (p q r : Mode) : ℝ :=
  weight n m r * wedge p q * symbol α p * (b p * a q * a r).re

theorem hasSum_single (hu : α ≤ 2) (m : ℕ) (ha : Moment a 1) (hb : Moment b 1)
    (hs : Synthesis.Symmetric a) :
    HasSum (fun x : Mode × Mode => single n α m b a x.1 x.2 (third x.1 x.2))
      (rate n α m b a / 2) := by
  let e := (Equiv.prodCongrRight (fun p : Mode => Equiv.addLeft p)).trans
    (Equiv.prodComm Mode Mode)
  have H := e.hasSum_iff.mpr (hasSum_raw n hu m ha hb)
  refine (H.div_const 2).congr_fun ?_
  rintro ⟨p,q⟩
  change single n α m b a p q (-p-q) = (raw n α m b a (p+q,p)).re / 2
  rw [single, raw, sub_eq_add_neg (-p) q, ← neg_add]
  have he : weight n m (-(p+q)) = weight n m (p+q) := by simp only [weight,hsWeight,freq_neg]
  simp only [rhsTerm, add_sub_cancel_left, Complex.star_def, hs (p+q), he]
  rw [show ((2 * weight n m (p+q) : ℝ) : ℂ) * a (-(p + q)) *
        ((wedge p q : ℂ) * (symbol α p : ℂ) * b p * a q) =
      ((2 * weight n m (p+q) * wedge p q * symbol α p : ℝ) : ℂ) *
        (b p * a q * a (-(p + q))) by push_cast; ring, Complex.re_ofReal_mul]
  ring

theorem single_sum (α : ℝ) (m : ℕ) (a : Coeff) {p q r : Mode} (h : p+q+r=0) :
    single n α m a a p q r + single n α m a a q p r + single n α m a a q r p +
    single n α m a a r q p + single n α m a a r p q + single n α m a a p r q =
      cycle n α m p q r * (a p * a q * a r).re := by
  have hq : wedge q r = wedge p q := by
    have hh := congrArg (wedge q) h
    rw [wedge_add_right, wedge_add_right, wedge_self, add_zero, wedge_zero_right,
      wedge_swap q p] at hh
    linarith only [hh]
  have hr : wedge r p = wedge p q := by
    have hh := congrArg (wedge · p) h
    rw [wedge_add_left, wedge_add_left, wedge_self, zero_add, wedge_zero_left,
      wedge_swap q p] at hh
    linarith only [hh]
  unfold single cycle
  rw [wedge_swap q p, wedge_swap r q, wedge_swap p r, hq, hr,
    show a q * a p * a r = a p * a q * a r by ring,
    show a q * a r * a p = a p * a q * a r by ring,
    show a r * a q * a p = a p * a q * a r by ring,
    show a r * a p * a q = a p * a q * a r by ring,
    show a p * a r * a q = a p * a q * a r by ring]
  ring

/-- All six orderings have the same sum. Their pointwise sum exposes
the two differences of weights and symbols. -/
theorem hasSum_cycle {α : ℝ} (hu : α ≤ 2) (m : ℕ) {a : Coeff}
    (ha : Moment a 1) (hs : Synthesis.Symmetric a) :
    HasSum (fun x : Mode × Mode => cycle n α m x.1 x.2 (third x.1 x.2) *
      (a x.1 * a x.2 * a (third x.1 x.2)).re) (3 * rate n α m a a) := by
  have H := permute (F := single n α m a a) (hasSum_single n hu m ha ha hs)
  rw [show 6 * (rate n α m a a / 2) = 3 * rate n α m a a by ring] at H
  exact H.congr_fun fun x => (single_sum n α m a (resonance x.1 x.2)).symm

theorem summable_control {α : ℝ} (hα : 1 < α) (hu : α ≤ 2)
    {a : Coeff} (ha : Moment a 2) :
    Summable (fun k => freq k ^ α * ‖a k‖) := by
  unfold Moment at ha
  refine ha.of_nonneg_of_le
    (fun k => mul_nonneg (Real.rpow_nonneg (freq_nonneg _) _) (norm_nonneg _)) ?_
  intro k
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow (freq_nonneg _) (freq_le _) (zero_lt_one.trans hα).le).trans
    (Real.rpow_le_rpow_of_exponent_le (Decay.one_le_weight k) hu)

theorem active {α : ℝ} (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    {a : Coeff} (ha : Moment a 2) (hs : Synthesis.Symmetric a) :
    |rate n α m a a| ≤ 4^m * control α a * energy n m a := by
  have hb : HasSum (fun k => freq k ^ α * ‖a k‖) (control α a) :=
    (summable_control hα hu ha).hasSum
  have hc : HasSum (fun k => weight n m k * ‖a k‖ ^ 2) (energy n m a) :=
    (summable_energy n m ha).hasSum
  have H := Rate.separated hb hc
    (fun k => mul_nonneg (Real.rpow_nonneg (freq_nonneg _) _) (norm_nonneg _))
    (fun k => mul_nonneg (weight_nonneg n m k) (sq_nonneg _)) m
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 3), ← abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3),
    ← Real.norm_eq_abs]
  refine (hasSum_cycle n hu m (ha.mono (by norm_num)) hs).norm_le_of_bounded H ?_
  rintro ⟨p,q⟩
  simp only [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
  rw [norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  exact cycle_bound_product n hα hu m a (Rate.resonance p q)

end GsqgSingular.FirstProfile.Cap
