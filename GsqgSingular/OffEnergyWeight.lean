/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffEnergyDefs
public import GsqgSingular.RateSum

@[expose] public section

/-! # Pairing the differentiated and tested frequencies of a transport term -/

noncomputable section
open scoped ContDiff
namespace GsqgSingular.OffCenter

namespace Exterior

open Galerkin

/-- Components of angular frequencies. -/
def slot (d : Bool) (k : Mode) : ℝ := if d then k.2 else k.1

theorem slot_le (d : Bool) (k : Mode) : |slot d k| ≤ freq k := by
  cases d
  · exact abs_fst_le_freq k
  · exact abs_snd_le_freq k

theorem slot_add (d : Bool) (p q : Mode) : slot d (p+q) = slot d p + slot d q := by
  cases d <;> simp [slot]

theorem slot_sum (d : Bool) {p q r : Mode} (h : p+q+r=0) :
    |slot d q + slot d r| ≤ freq p := by
  have h₁ := congrArg (slot d) h
  rw [slot_add,slot_add,show slot d 0 = 0 by simp [slot],add_assoc] at h₁
  rw [eq_neg_of_add_eq_zero_right h₁,abs_neg]
  exact slot_le d p

/-- The zero Fourier mode costs nothing. Only m powers are needed for m ≥ 1. -/
def price (m : ℕ) (p : Mode) : ℝ := freq p * Decay.weight p ^ (m-1)

theorem price_nonneg (m : ℕ) (p : Mode) : 0 ≤ price m p :=
  mul_nonneg (freq_nonneg _) (pow_nonneg (Decay.weight_pos _).le _)

theorem price_le_prev (m : ℕ) (k : Mode) : price m k ≤ Decay.weight k ^ (m-1+1) := by
  rw [pow_succ',price]
  exact mul_le_mul_of_nonneg_right (Rate.freq_le k) (pow_nonneg (Decay.weight_pos k).le _)

theorem price_le_max (m : ℕ) (k : Mode) : price m k ≤ Decay.weight k ^ max m 1 := by
  rw [show max m 1 = m-1+1 by omega]
  exact price_le_prev m k

theorem price_le (m : ℕ) (p : Mode) : price m p ≤ Decay.weight p ^ (m+1) :=
  (price_le_prev m p).trans (pow_le_pow_right₀ (Decay.one_le_weight p)
    (by omega))

def rad (k : Mode) : ℝ := Real.sqrt (1 + freq k ^ 2)
theorem rad_sq (k : Mode) : rad k ^ 2 = 1 + freq k ^ 2 :=
  Real.sq_sqrt (by positivity)
theorem rad_nonneg (k : Mode) : 0 ≤ rad k := Real.sqrt_nonneg _
theorem rad_ge (k : Mode) : 1 ≤ rad k := by
  refine le_of_sq_le_sq ?_ (rad_nonneg k)
  rw [rad_sq,one_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)
theorem rad_freq (k : Mode) : freq k ≤ rad k := by
  refine le_of_sq_le_sq ?_ (rad_nonneg k)
  rw [rad_sq]
  exact le_add_of_nonneg_left zero_le_one

theorem rad_pow (k : Mode) (m : ℕ) : rad k ^ (2*m) = hsWeight m k := by
  rw [pow_mul,rad_sq,hsWeight]
theorem rad_half (k : Mode) (m : ℕ) : Real.sqrt (hsWeight m k) = rad k ^ m := by
  rw [←rad_pow,Nat.mul_comm, pow_mul,Real.sqrt_sq (pow_nonneg (rad_nonneg _) _)]


theorem rad_gap {p q r : Mode} (h : p+q+r=0) : rad r ≤ rad q + freq p := by
  have hr := freq_add_le p q
  rw [eq_neg_of_add_eq_zero_left h,freq_neg] at hr
  have hq := rad_freq q
  have hp := freq_nonneg p
  refine le_of_sq_le_sq ?_ (add_nonneg (rad_nonneg _) hp)
  rw [rad_sq,add_sq,rad_sq]
  linarith only [pow_le_pow_left₀ (freq_nonneg r) hr 2,mul_le_mul_of_nonneg_right hq hp]

theorem rad_factor {p q r : Mode} (h : p+q+r=0) :
    rad r ≤ Decay.weight p * rad q := by
  have hf : freq p ≤ |(p.1:ℝ)| + |(p.2:ℝ)| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [freq_sq, add_sq, sq_abs, sq_abs]
    linarith only [mul_nonneg (abs_nonneg (p.1:ℝ)) (abs_nonneg (p.2:ℝ))]
  have h₁ := le_mul_of_one_le_right (by positivity : 0 ≤ |(p.1:ℝ)| + |(p.2:ℝ)|) (rad_ge q)
  unfold Decay.weight
  linarith only [rad_gap h,hf,h₁]


/-- At order one the two components obey a joint exact identity. -/
def slotOne (d : Bool) (q r : Mode) : ℝ :=
  hsWeight 1 r * slot d q + hsWeight 1 q * slot d r

theorem inversion_identity {p q r : Mode} (h : p+q+r=0) :
    (slotOne false q r)^2 + (slotOne true q r)^2 + (hsWeight 1 q - hsWeight 1 r)^2 =
      freq p ^ 2 * hsWeight 1 q * hsWeight 1 r := by
  rw [add_assoc] at h
  rw [eq_neg_of_add_eq_zero_left h,freq_neg]
  simp only [slotOne,hsWeight,slot,Bool.false_eq_true,ite_false,ite_true,
    pow_one, freq_sq,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

theorem order_one (d : Bool) {p q r : Mode} (h : p+q+r=0) :
    |slotOne d q r| ≤ freq p * rad q * rad r := by
  have hq := rad_nonneg q
  have hr := rad_nonneg r
  have hp := freq_nonneg p
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,rad_sq,rad_sq]
  have h₁ := inversion_identity h
  have h₂ := sq_nonneg (hsWeight 1 q - hsWeight 1 r)
  simp only [hsWeight,pow_one] at h₁ h₂
  cases d
  · linarith only [h₁,h₂,sq_nonneg (slotOne true q r)]
  · linarith only [h₁,h₂,sq_nonneg (slotOne false q r)]

theorem sharp_increment (m : ℕ) {x y z W : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyz : y ≤ z)
    (hxy : z ≤ y+x) (hw : 1 ≤ W) (hwz : z ≤ W*y) :
    |z^(2*m) - y^(2*m)| * z ≤ 2 * (m:ℝ) * x * W^m * y^m * z^m := by
  by_cases hm : m = 0
  · simp [hm]
  have hz := hy.trans hyz
  have hw₀ := zero_le_one.trans hw
  have hd := abs_pow_sub_pow_le z y (2*m)
  rw [abs_of_nonneg (sub_nonneg.mpr hyz),abs_of_nonneg hz,abs_of_nonneg hy,
    max_eq_left hyz,Nat.cast_mul,Nat.cast_ofNat] at hd
  calc
    _ ≤ (x * (2*(m:ℝ)) * z^(2*m-1)) * z :=
      mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show z-y ≤ x by linarith only [hxy]) (by positivity))
        (by positivity))) hz
    _ = 2 * (m:ℝ) * x * z^m * z^m := by
      rw [mul_assoc _ (z^(2*m-1)),←pow_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ 2*m),two_mul m,pow_add]
      ring
    _ ≤ 2 * (m:ℝ) * x * ((W*y)^m) * z^m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hwz m) (by positivity))
        (by positivity)
    _ = _ := by rw [mul_pow]; ring

def priceConstant : ℕ → ℝ
  | 0 => 1
  | m+1 => 2 * (m:ℝ) + 1

theorem priceConstant_pos (m : ℕ) : 0 < priceConstant m := by
  cases m <;> simp only [priceConstant] <;> positivity

theorem sharp_sorted_bound (m : ℕ) (d : Bool) {p q r : Mode}
    (h : p+q+r=0) (hqr : rad q ≤ rad r) :
    |hsWeight m r * slot d q + hsWeight m q * slot d r| ≤
      priceConstant m * price m p *
        Real.sqrt (hsWeight m q) * Real.sqrt (hsWeight m r) := by
  rw [rad_half,rad_half]
  cases m with
  | zero => simpa [priceConstant,price,hsWeight] using slot_sum d h
  | succ m =>
    have hx := freq_nonneg p
    have hy := rad_nonneg q
    have hz := rad_nonneg r
    have hw := Decay.weight_pos p
    have hpow : rad q^(2*m) ≤ Decay.weight p^m * rad q^m * rad r^m := by
      rw [two_mul,pow_add]
      exact mul_le_mul
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (Decay.one_le_weight p)))
        (pow_le_pow_left₀ hy hqr _) (by positivity) (by positivity)
    have h₁ := mul_le_mul hpow (order_one d h) (abs_nonneg _) (by positivity)
    rw [←abs_of_nonneg (pow_nonneg hy (2*m)),←abs_mul] at h₁
    have hi := sharp_increment m hx hy hqr (rad_gap h) (Decay.one_le_weight p) (rad_factor h)
    have h₂ := mul_le_mul hi (mul_le_mul_of_nonneg_left
      ((slot_le d q).trans (rad_freq q)) hz) (by positivity) (by positivity)
    have h₂' :
        |(rad r^(2*m) - rad q^(2*m)) * hsWeight 1 r * slot d q| ≤
        2 * (m:ℝ) * freq p * Decay.weight p^m * rad q^m * rad r^m *
          (rad r * rad q) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Triad.weight_nonneg _ _)]
      refine le_trans (le_of_eq ?_) h₂
      rw [hsWeight,pow_one,←rad_sq]
      ring
    have he : hsWeight (m+1) r * slot d q + hsWeight (m+1) q * slot d r =
        (rad r^(2*m)-rad q^(2*m))*hsWeight 1 r*slot d q + rad q^(2*m)*slotOne d q r := by
      rw [rad_pow,rad_pow,slotOne]
      simp only [hsWeight,pow_succ]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add h₂' h₁).trans_eq ?_)
    simp only [priceConstant,price,Nat.add_sub_cancel,pow_succ]
    ring

theorem sharp_bound (m : ℕ) (d : Bool) {p q r : Mode} (h : p+q+r=0) :
    |hsWeight m r * slot d q + hsWeight m q * slot d r| ≤
      priceConstant m * price m p *
        Real.sqrt (hsWeight m q) * Real.sqrt (hsWeight m r) := by
  rcases le_total (rad q) (rad r) with hqr | hrq
  · exact sharp_sorted_bound m d h hqr
  rw [add_comm (hsWeight m r * slot d q),
    mul_right_comm _ (Real.sqrt (hsWeight m q)) (Real.sqrt (hsWeight m r))]
  exact sharp_sorted_bound m d (by rw [add_right_comm]; exact h) hrq

end Exterior
end GsqgSingular.OffCenter

