/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileCapRate

@[expose] public section

/-!
# Transport by a time-dependent exterior stream

Only spatial moments of its Fourier coefficients enter. The choice β = 2
corresponds to an arbitrary smooth stream function, independent of the
active exponent.
-/

noncomputable section
namespace GsqgSingular.FirstProfile.Cap

open Galerkin Galerkin.Rate

variable {p q r : Mode} {β : ℝ}

theorem exterior_gap (m : ℕ) (h : p+q+r = 0) (hqr : freq q ≤ freq r) :
    freq q * (hsWeight m r - hsWeight m q) ≤
      4^m * Decay.weight p^(2*m+1) * hsWeight m q := by
  have hp := freq_nonneg p
  have hq := freq_nonneg q
  have hr := freq_nonneg r
  have hw := Decay.weight_pos p
  have ht : freq r ≤ freq p + freq q := by
    rw [eq_neg_of_add_eq_zero_right h, freq_neg]
    exact freq_add_le _ _
  rcases le_total (freq p) (freq q) with hpq | hpq
  · have H : freq q * (hsWeight m r - hsWeight m q) ≤
        (4^m-1) * freq p * hsWeight m q := Triad.weight_gap m hp hpq hqr ht
    refine H.trans (mul_le_mul_of_nonneg_right ?_ (Triad.weight_nonneg m q))
    exact mul_le_mul (sub_le_self _ zero_le_one)
      ((Rate.freq_le _).trans (le_self_pow₀ (Decay.one_le_weight p) (by omega))) hp (by positivity)
  · have H : hsWeight m r ≤ 4^m * Decay.weight p^(2*m) := by
      calc
        _ ≤ (4 * (1 + freq p ^ 2))^m := by
          apply pow_le_pow_left₀ (by positivity)
          nlinarith [pow_le_pow_left₀ hr (show freq r ≤ 2 * freq p by linarith) 2]
        _ = 4^m * hsWeight m p := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (Rate.weight_le _ _) (by positivity)
    have hwq : 1 ≤ hsWeight m q := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
    calc
      _ ≤ freq q * hsWeight m r := mul_le_mul_of_nonneg_left
        (sub_le_self _ (Triad.weight_nonneg m q)) hq
      _ ≤ Decay.weight p * (4^m * Decay.weight p^(2*m)) :=
        mul_le_mul (hpq.trans (Rate.freq_le _)) H (Triad.weight_nonneg m r) hw.le
      _ = 4^m * Decay.weight p^(2*m+1) := by rw [pow_succ]; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hwq

variable (n : ℕ)

theorem wedge_gap (m : ℕ) (h : p+q+r = 0) (hqr : freq q ≤ freq r) :
    |wedge p q| * (weight n m r - weight n m q) ≤
      4^m * Decay.weight p^(2*m+2) * weight n m q := by
  have hp := Decay.weight_pos p
  have hd := (abs_wedge_le p q).trans
    (mul_le_mul_of_nonneg_right (Rate.freq_le _) (freq_nonneg _))
  refine (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr (weight_le n m hqr))).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (gap n (freq_nonneg _) (by positivity) (exterior_gap m h hqr)) hp.le).trans_eq
      (by rw [show 2*m+2 = 2*m+1+1 by omega,pow_succ _ (2*m+1)]; ring)

theorem pair_sorted (m : ℕ) (a b : Coeff) (hu : β ≤ 2) (h : p+q+r = 0)
    (hqr : freq q ≤ freq r) :
    |single n β m b a p q r + single n β m b a p r q| ≤
      4^m * (Decay.weight p^(2*m+2) * ‖b p‖) *
        (weight n m q * ‖a q‖^2 + weight n m r * ‖a r‖^2) := by
  have he : wedge p r = -wedge p q := by
    have H := congrArg (wedge p) h
    rw [wedge_add_right,wedge_add_right,wedge_self,zero_add,wedge_zero_right] at H
    exact eq_neg_of_add_eq_zero_right H
  have eq : single n β m b a p q r + single n β m b a p r q =
      (wedge p q * (weight n m r - weight n m q)) * symbol β p * (b p * a q * a r).re := by
    unfold single
    rw [he,mul_right_comm (b p) (a r) (a q)]
    ring
  have hw := weight_nonneg n m q
  have hl := weight_le n m hqr
  have hp := Decay.weight_pos p
  have hy : weight n m q * (‖a q‖ * ‖a r‖) ≤
      weight n m q * ‖a q‖^2 + weight n m r * ‖a r‖^2 := by
    exact le_trans (mul_le_mul_of_nonneg_left
      (show ‖a q‖ * ‖a r‖ ≤ ‖a q‖^2 + ‖a r‖^2 by
        nlinarith [sq_nonneg (‖a q‖ - ‖a r‖)]) hw)
      (by rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (sq_nonneg _)))
  rw [eq,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
  calc
    _ ≤ 4^m * Decay.weight p^(2*m+2) * weight n m q * 1 * ‖b p * a q * a r‖ :=
      mul_le_mul (mul_le_mul (wedge_gap n m h hqr) (Synthesis.symbol_bound _ hu _)
        (abs_nonneg _) (by positivity)) (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
    _ = 4^m * (Decay.weight p^(2*m+2) * ‖b p‖) * (weight n m q * (‖a q‖ * ‖a r‖)) := by
      rw [norm_mul,norm_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)

theorem pair (m : ℕ) (a b : Coeff) (hu : β ≤ 2) (h : p+q+r = 0) :
    |single n β m b a p q r + single n β m b a p r q| ≤
      4^m * (Decay.weight p^(2*m+2) * ‖b p‖) *
        (weight n m q * ‖a q‖^2 + weight n m r * ‖a r‖^2) := by
  rcases le_total (freq q) (freq r) with hl | hl
  · exact pair_sorted n m a b hu h hl
  · have he : p+r+q = 0 := by rwa [add_right_comm]
    rw [add_comm,add_comm (weight n m q * _)]
    exact pair_sorted n m a b hu he hl

theorem pair_sum {F : Mode → Mode → Mode → ℝ} {v : ℝ}
    (h : HasSum (fun x : Mode × Mode => F x.1 x.2 (third x.1 x.2)) v) :
    HasSum (fun x : Mode × Mode => F x.1 x.2 (third x.1 x.2) +
      F x.1 (third x.1 x.2) x.2) (v+v) := by
  let t := Equiv.prodCongrRight (fun k : Mode => Equiv.subLeft (-k))
  have ht := t.hasSum_iff.mpr h
  refine (h.add ht).congr_fun ?_
  rintro ⟨p,q⟩
  change F p q (-p-q) + F p (-p-q) q = F p q (-p-q) + F p (-p-q) (-p-(-p-q))
  rw [sub_sub_cancel]

theorem passive (hu : β ≤ 2) (m : ℕ) {a b : Coeff} (ha : Moment a 1)
    (hb : Moment b (2*m+2)) (hs : Synthesis.Symmetric a) :
    |rate n β m b a| ≤ 2*4^m * moment b (2*m+2) * energy n m a := by
  have A := pair_sum (F := single n β m b a)
    (hasSum_single n hu m ha (hb.mono (by omega)) hs)
  rw [add_halves] at A
  have H : HasSum (fun k => Decay.weight k^(2*m+2) * ‖b k‖) (moment b (2*m+2)) :=
    Summable.hasSum hb
  have K : HasSum (fun k => weight n m k * ‖a k‖^2) (energy n m a) :=
    (summable_energy n m ha).hasSum
  have G := H.mul K (H.summable.mul_of_nonneg K.summable
    (fun k => mul_nonneg (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _))
    (fun k => mul_nonneg (weight_nonneg n m k) (sq_nonneg _)))
  have L := (pair_sum (F := fun p q _ => Decay.weight p^(2*m+2) * ‖b p‖ *
    (weight n m q * ‖a q‖^2)) G).mul_left ((4:ℝ)^m)
  rw [← Real.norm_eq_abs]
  refine (A.norm_le_of_bounded L ?_).trans_eq (by ring)
  rintro ⟨p,q⟩
  rw [Real.norm_eq_abs]
  exact (pair n m a b hu (resonance p q)).trans_eq (by ring)

end GsqgSingular.FirstProfile.Cap
