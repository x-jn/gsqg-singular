/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszEverywhere

@[expose] public section

/-!
# Two distant vertical translates through fourth order

Keeping the translates paired cancels the odd Taylor coefficients
before the estimate. There is no expansion at a singular radius.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz

variable {q r x : ℝ}

def rowSum (q r x : ℝ) := (r+x)^(-q) + (r-x)^(-q)
def rowDiff (q r x : ℝ) := (r-x)^(-q) - (r+x)^(-q)

theorem row_derivatives (q : ℝ) (hr : 10 < r) (hx : |x| ≤ 5) :
    HasDerivAt (rowSum q r) (q * rowDiff (q+1) r x) x ∧
    HasDerivAt (rowDiff q r) (q * rowSum (q+1) r x) x := by
  have h₁ := (hasDerivAt_rpow_const (x:=r+x) (p:=-q)
    (Or.inl (by linarith [(abs_le.mp hx).1] : r+x ≠ 0))).comp x
      ((hasDerivAt_id' x).const_add r)
  have h₂ := (hasDerivAt_rpow_const (x:=r-x) (p:=-q)
    (Or.inl (by linarith [(abs_le.mp hx).2] : r-x ≠ 0))).comp x
      ((hasDerivAt_id' x).const_sub r)
  constructor
  · convert! h₁.add h₂ using 1
    simp only [rowDiff,show -(q+1) = -q-1 by ring]
    ring
  convert! h₂.sub h₁ using 1
  simp only [rowSum,show -(q+1) = -q-1 by ring]
  ring

theorem rowSum_le (hq : 0 < q) (hr : 10 < r) (hx : |x| ≤ 5) :
    ‖rowSum q r x‖ ≤ 2*(1/2:ℝ)^(-q)*r^(-q) := by
  have hr' : 0 < r := by linarith
  have h₁ : 1/2*r ≤ r+x := by linarith [(abs_le.mp hx).1]
  have h₂ : 1/2*r ≤ r-x := by linarith [(abs_le.mp hx).2]
  have h₀ : 0 < 1/2*r := by positivity
  rw [rowSum,Real.norm_of_nonneg (add_nonneg
    (rpow_nonneg (h₀.le.trans h₁) _) (rpow_nonneg (h₀.le.trans h₂) _)),
    mul_assoc,← mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hr'.le,two_mul]
  exact add_le_add (rpow_le_rpow_of_nonpos h₀ h₁ (neg_nonpos.mpr hq.le))
    (rpow_le_rpow_of_nonpos h₀ h₂ (neg_nonpos.mpr hq.le))

theorem row_integrate {f g : ℝ → ℝ} {M : ℝ} (hx : |x| ≤ 5)
    (hf : ∀ v, |v| ≤ 5 → HasDerivAt f (g v) v)
    (hg : ∀ v, |v| ≤ 5 → ‖g v‖ ≤ M) : ‖f x - f 0‖ ≤ M * 5 := by
  have hM := (norm_nonneg _).trans (hg 0 (by norm_num))
  have h := (convex_Icc (-5:ℝ) 5).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=g) (fun v hv => (hf v (abs_le.mpr hv)).hasDerivWithinAt)
    (fun v hv => hg v (abs_le.mpr hv)) (show (0:ℝ) ∈ Icc (-5:ℝ) 5 by norm_num)
    (abs_le.mp hx)
  rw [sub_zero,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hx hM)

theorem row_first (hq : 0 < q) (hr : 10 < r) (hx : |x| ≤ 5) :
    ‖rowDiff q r x‖ ≤ q * (2*(1/2:ℝ)^(-(q+1))*r^(-(q+1))) * 5 := by
  have hh := row_integrate (f:=rowDiff q r) (g:=fun v => q*rowSum (q+1) r v) hx
    (fun v hv => (row_derivatives q hr hv).2)
    (fun v hv => by
      rw [norm_mul,Real.norm_of_nonneg hq.le]
      exact mul_le_mul_of_nonneg_left (rowSum_le (by positivity) hr hv) hq.le)
  simpa only [show rowDiff q r 0 = 0 by simp [rowDiff],sub_zero] using hh

def rowPrice (q : ℝ) := q * (q+1) * (q+2) * (q+3) * 2 * (1/2:ℝ)^(-(q+4)) * 5^4

theorem rowPrice_pos (hq : 0 < q) : 0 < rowPrice q := by unfold rowPrice; positivity

theorem row_quadratic (hq : 0 < q) (hr : 10 < r) (hx : |x| ≤ 5) :
    |rowSum q r x - rowSum q r 0 - q*(q+1)*r^(-(q+2))*x^2| ≤
      rowPrice q * r^(-(q+4)) := by
  let M := (q+3) * (2*(1/2:ℝ)^(-(q+4))*r^(-(q+4))) * 5
  have h₃ (v : ℝ) (hv : |v| ≤ 5) : ‖rowDiff (q+3) r v‖ ≤ M := by
    simpa only [M,show q+3+1=q+4 by ring] using
      row_first (by positivity : 0 < q+3) hr hv
  have h₂ (v : ℝ) (hv : |v| ≤ 5) :
      ‖rowSum (q+2) r v - rowSum (q+2) r 0‖ ≤ (q+2)*M*5 := by
    apply row_integrate (g:=fun z => (q+2) * rowDiff (q+3) r z) hv
    · intro z hz
      simpa only [show q+2+1=q+3 by ring] using (row_derivatives (q+2) hr hz).1
    intro z hz
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ q+2)]
    exact mul_le_mul_of_nonneg_left (h₃ z hz) (by positivity)
  let F := fun v => rowDiff (q+1) r v - ((q+1)*rowSum (q+2) r 0) * v
  have h₁ (v : ℝ) (hv : |v| ≤ 5) : ‖F v‖ ≤ (q+1)*((q+2)*M*5)*5 := by
    have h₀ : F 0 = 0 := by simp [F,rowDiff]
    rw [← sub_zero (F v),← h₀]
    apply row_integrate (g:=fun z => (q+1)*(rowSum (q+2) r z - rowSum (q+2) r 0)) hv
    · intro z hz
      rw [mul_sub]
      have hh := (row_derivatives (q+1) hr hz).2
      rw [show q+1+1=q+2 by ring] at hh
      exact hh.sub (hasDerivAt_const_mul _)
    intro z hz
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ q+1)]
    exact mul_le_mul_of_nonneg_left (h₂ z hz) (by positivity)
  let A := q*(q+1)*r^(-(q+2))
  let H := fun v => rowSum q r v - A*v^2
  have hH (v : ℝ) (hv : |v| ≤ 5) : HasDerivAt H (q*F v) v := by
    have hh := ((hasDerivAt_id' v).pow 2).const_mul A
    convert! ((row_derivatives q hr hv).1.sub hh) using 1
    simp only [F,A,rowSum,add_zero,sub_zero,Nat.cast_ofNat,show 2-1=1 by rfl,pow_one]
    ring
  have h := row_integrate (f:=H) (g:=fun v => q*F v) hx hH (fun v hv => by
    rw [norm_mul,Real.norm_of_nonneg hq.le]
    exact mul_le_mul_of_nonneg_left (h₁ v hv) hq.le)
  rw [Real.norm_eq_abs] at h
  simp only [H,A,M,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    sub_zero] at h
  rw [rowPrice,sub_right_comm]
  exact h.trans_eq (by ring)

end GsqgSingular.Riesz
