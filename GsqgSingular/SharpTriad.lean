/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TriadBound
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-!
# The angular constant in the cubic Sobolev rate

We pair the Jacobian determinant with the radial increment before
applying a triangle inequality.
-/

noncomputable section
open Real
namespace GsqgSingular.Cubic

variable {α x y z a b : ℝ} {p q r : Mode}

theorem root_gap (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) :
    b^4 + b^2*a^2 + a^4 ≤ 3*a*b^3 := by
  have aux : 0 ≤ (2*a-b)*b^2 + b*a^2 + a^3 :=
    add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _))
      (mul_nonneg (ha.trans hab) (sq_nonneg _))) (pow_nonneg ha _)
  linarith only [mul_nonneg (sub_nonneg.mpr hab) aux]

theorem weight_gap (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 2*y) :
    ((1+z^2)^3 - (1+y^2)^3) * (1+y^2) ≤
      3*(z^2-y^2)*sqrt ((1+y^2)^3)*sqrt ((1+z^2)^3) := by
  let a := sqrt (1+y^2)
  let b := sqrt (1+z^2)
  have ha := sqrt_nonneg (1+y^2)
  have hb := sqrt_nonneg (1+z^2)
  have ha₂ : a^2 = 1+y^2 := sq_sqrt (by positivity)
  have hb₂ : b^2 = 1+z^2 := sq_sqrt (by positivity)
  have hab : a ≤ b := sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hy hyz 2) _)
  have hba : b ≤ 2*a := by
    apply le_of_sq_le_sq _ (show 0 ≤ 2*a by unfold a; positivity)
    rw [mul_pow,hb₂,ha₂]
    linarith only [pow_le_pow_left₀ (hy.trans hyz) hz 2]

  have h := root_gap ha hab hba
  have he : (1+z^2)^2 + (1+z^2)*(1+y^2) + (1+y^2)^2 ≤ 3*a*b^3 := by
    rw [← ha₂,← hb₂]
    convert h using 1
    ring
  have hgap := sub_nonneg.mpr (pow_le_pow_left₀ hy hyz 2)
  have e₁ : sqrt ((1+y^2)^3) = a^3 := by
    rw [← ha₂,← pow_mul,mul_comm (2:ℕ),pow_mul, sqrt_sq (pow_nonneg ha _)]
  have e₂ : sqrt ((1+z^2)^3) = b^3 := by
    rw [← hb₂,← pow_mul,mul_comm (2:ℕ),pow_mul, sqrt_sq (pow_nonneg hb _)]
  rw [e₁,e₂]
  calc
    _ = (z^2-y^2)*((1+z^2)^2 + (1+z^2)*(1+y^2) + (1+y^2)^2)*a^2 := by
      rw [ha₂]
      ring
    _ ≤ (z^2-y^2)*(3*a*b^3)*a^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hgap) (sq_nonneg _)
    _ = _ := by ring

def inner (p q : Mode) : ℝ := (p.1:ℝ)*q.1 + (p.2:ℝ)*q.2

theorem area (p q : Mode) :
    |wedge p q|^2 + inner p q ^ 2 = freq p ^ 2 * freq q ^ 2 := by
  rw [sq_abs, freq_sq, freq_sq]
  unfold wedge inner
  ring

theorem radial (h : p+q+r = 0) :
    freq r ^ 2 - freq q ^ 2 = freq p ^ 2 + 2*inner p q := by
  rw [eq_neg_of_add_eq_zero_right h, freq_neg, freq_sq, freq_sq, freq_sq]
  simp only [Prod.fst_add,Prod.snd_add,Int.cast_add,inner]
  ring

theorem area_gap (h : p+q+r = 0) (hpq : freq p ≤ freq q) :
    |wedge p q| * (freq r ^ 2 - freq q ^ 2) * (freq q - freq p) ≤
      freq p ^ 2 * freq q * (1 + freq q ^ 2) := by
  have a : |wedge p q| * 2 * inner p q ≤ freq p ^ 2 * freq q ^ 2 := by
    linarith only [area p q,sq_nonneg (|wedge p q|-inner p q)]
  have b := mul_le_mul_of_nonneg_right (abs_wedge_le p q) (sq_nonneg (freq p))
  rw [radial h]
  calc
    _ ≤ (freq p ^ 2 * freq q * (freq p + freq q)) * (freq q - freq p) :=
      mul_le_mul_of_nonneg_right (by linarith only [a,b]) (sub_nonneg.mpr hpq)
    _ = freq p ^ 2 * freq q * (freq q ^ 2 - freq p ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (freq p)])
      (mul_nonneg (sq_nonneg _) (freq_nonneg _))

theorem symbol_gain (ha : 1 < α) (hx : 0 < x) (hxy : x ≤ y) :
    y * (x^(α-2) - y^(α-2)) ≤ (y-x) * x^(α-2) := by
  have hy := hx.trans_le hxy
  have h := Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr ha.le)
  rw [show α-1 = α-2+1 by ring, Real.rpow_add hx,Real.rpow_add hy,
    Real.rpow_one,Real.rpow_one] at h
  linarith only [h]

theorem area_weight (h : p+q+r = 0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    |wedge p q| * (hsWeight 3 r - hsWeight 3 q) * (freq q - freq p) ≤
      3 * freq p ^ 2 * freq q * sqrt (hsWeight 3 q) * sqrt (hsWeight 3 r) := by
  have hz : freq r ≤ 2 * freq q := by
    rw [eq_neg_of_add_eq_zero_right h, freq_neg]
    linarith only [freq_add_le p q,hpq]
  have hg : (hsWeight 3 r - hsWeight 3 q)*(1+freq q^2) ≤
      3*(freq r^2-freq q^2)*sqrt (hsWeight 3 q)*sqrt (hsWeight 3 r) :=
    weight_gap (freq_nonneg q) hqr hz
  apply le_of_mul_le_mul_right _ (show 0 < 1+freq q^2 by positivity)
  calc
    _ = |wedge p q| * (freq q-freq p) *
        ((hsWeight 3 r-hsWeight 3 q)*(1+freq q^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hpq))
    _ = |wedge p q| * (freq r^2-freq q^2) * (freq q-freq p) *
        (3 * sqrt (hsWeight 3 q) * sqrt (hsWeight 3 r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (area_gap h hpq) (by positivity)
    _ = _ := by ring

theorem sorted (ha : 1 < α) (hu : α ≤ 2) (h : p+q+r = 0)
    (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    |cycle α 3 p q r| ≤
      3 * (freq p^α * sqrt (hsWeight 3 q) * sqrt (hsWeight 3 r)) := by
  have ha₀ := Real.rpow_nonneg (freq_nonneg p) α
  by_cases hp : p = 0
  · rw [hp,cycle,wedge_zero_left,zero_mul,abs_zero]
    rw [hp] at ha₀
    positivity
  have hx := freq_pos hp
  have hy := hx.trans_le hpq
  have hq : q ≠ 0 := fun h => by rw [h,freq_zero] at hy; exact lt_irrefl _ hy
  have hr : r ≠ 0 := fun h => by
    rw [h,freq_zero] at hqr
    exact hy.not_ge hqr
  have hm : 0 ≤ symbol α p - symbol α q := by
    rw [symbol_eq_freq α hp, symbol_eq_freq α hq]
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hx hpq (sub_nonpos.mpr hu))
  have hn : symbol α r - symbol α q ≤ 0 := by
    rw [symbol_eq_freq α hr, symbol_eq_freq α hq]
    exact sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hy hqr (sub_nonpos.mpr hu))
  have h₁ := sub_nonneg.mpr (Triad.weight_le 3 hqr)
  have h₂ := sub_nonneg.mpr (Triad.weight_le 3 hpq)
  have hs : freq q * (symbol α p - symbol α q) ≤ (freq q-freq p)*freq p^(α-2) := by
    rw [symbol_eq_freq α hp, symbol_eq_freq α hq]
    exact symbol_gain ha hx hpq
  have hid : freq p ^ 2 * freq p ^ (α - 2) = freq p ^ α := by
    rw [← Real.rpow_two, ← Real.rpow_add hx, add_sub_cancel]

  let M := 3 * (freq p^α * sqrt (hsWeight 3 q) * sqrt (hsWeight 3 r))
  let u := (hsWeight 3 r - hsWeight 3 q) * (symbol α p - symbol α q)
  let v := (hsWeight 3 q - hsWeight 3 p) * (symbol α r - symbol α q)
  have hp₁ : 0 ≤ u := mul_nonneg h₁ hm
  have hp₂ : v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h₂ hn
  have hlo : |wedge p q| * u ≤ M := by
    apply le_of_mul_le_mul_right _ hy
    calc
      _ = |wedge p q| * (hsWeight 3 r - hsWeight 3 q) *
          (freq q * (symbol α p - symbol α q)) := by unfold u; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg (abs_nonneg _) h₁)
      _ = |wedge p q| * (hsWeight 3 r - hsWeight 3 q) * (freq q - freq p) *
          freq p^(α-2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (area_weight h hpq hqr) (by positivity)
      _ = _ := by unfold M; rw [← hid]; ring
  have hhi : |wedge p q| * |v| ≤ M := by
    rw [← abs_mul]
    have hb : hsWeight 3 q ≤ sqrt (hsWeight 3 q) * sqrt (hsWeight 3 r) :=
      (Real.mul_self_sqrt (Triad.weight_nonneg _ _)).symm.le.trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Triad.weight_le _ hqr))
          (Real.sqrt_nonneg _))
    refine (Triad.high_block hu 3 h hpq (abs_drift_le ha hu q p)).trans ?_
    unfold M
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (show 2-α ≤ 3 by linarith) ha₀) hb
      (Triad.weight_nonneg _ _) (by positivity)).trans_eq (by ring)
  change |wedge p q * (u + v)| ≤ M
  rw [abs_mul]
  rcases le_total 0 (u+v) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hp₂] : u + v ≤ u)
      (abs_nonneg _)).trans hlo
  rw [abs_of_nonpos hneg]
  rw [abs_of_nonpos hp₂] at hhi
  exact (mul_le_mul_of_nonneg_left (by linarith only [hp₁] : -(u+v) ≤ -v)
    (abs_nonneg _)).trans hhi

end GsqgSingular.Cubic
