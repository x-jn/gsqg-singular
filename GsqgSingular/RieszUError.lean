/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszUSum

@[expose] public section

/-!
# Moving-period bound (fs:Uerror)

The observation set includes the active density bands. The uniform
constant depends on the singular exponent and the fixed derivative
order. It is independent of the density, its derivatives and the period.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α L y ε : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def shearError (ν : Measure ℝ) (α L y : ℝ) :=
  periodicU ν (α-1) L y - Band.U ν (α-1) y

def shearRate (ν : Measure ℝ) (α L y : ℝ) :=
  L * deriv (fun t => periodicU ν (α-1) t y) L

private theorem scales (hL : 10*π < L) : 0 < L ∧ 0 < 2*π/L ∧ 2*π/L < 1/5 := by
  have h₀ : 0 < L := by linarith [pi_pos]
  exact ⟨h₀,by positivity,(div_lt_iff₀ h₀).mpr (by linarith)⟩

theorem shearError_eq (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hL : 10*π < L) (hy : |y| < 7/2) (j : ℕ) :
    iteratedDeriv j (shearError ν α L) y = averaged ν α false (2*π/L) j y := by
  obtain ⟨h₀,hd,hd'⟩ := scales hL
  induction j generalizing y with
  | zero =>
    rw [iteratedDeriv_zero]
    exact periodicU_eq ha hb he p hd hd'.le (div_mul_cancel₀ _ h₀.ne') hy
  | succ j ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (averaged_deriv ha hb he p hd hd'.le false j hy).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hy)] with v hv
    exact ih hv

theorem shearError_vertical (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hL : 10*π < L) (hy : |y| < 7/2) (j : ℕ) :
    HasDerivAt (iteratedDeriv j (shearError ν α L))
      (iteratedDeriv (j+1) (shearError ν α L) y) y := by
  obtain ⟨_,hd,hd'⟩ := scales hL
  rw [shearError_eq ha hb he p hL hy (j+1)]
  apply (averaged_deriv ha hb he p hd hd'.le false j hy).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hy)] with v hv
  exact shearError_eq ha hb he p hL hv j

theorem shearError_parameter (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hL : 10*π < L) (hy : |y| < 7/2) (j : ℕ) :
    HasDerivAt (fun t => iteratedDeriv j (shearError ν α t) y)
      (-averaged ν α true (2*π/L) j y / L) L := by
  obtain ⟨h₀,hd,hd'⟩ := scales hL
  have H := (averaged_parameter ha hb he p hd hd' j hy).comp L
    ((hasDerivAt_const L (2*π)).div (hasDerivAt_id' L) h₀.ne')
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun t => averaged ν α false (2*π/t) j y) ?_ ?_
  · convert H using 1
    · rfl
    field_simp
    ring
  filter_upwards [lt_mem_nhds hL] with t ht
  exact shearError_eq ha hb he p ht hy j

theorem periodicU_parameter (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hL : 10*π < L) (hy : |y| < 7/2) :
    HasDerivAt (fun t => periodicU ν (α-1) t y)
      (-averaged ν α true (2*π/L) 0 y / L) L := by
  simpa [shearError] using (shearError_parameter ha hb he p hL hy 0).add_const (Band.U ν (α-1) y)

theorem shearRate_eq (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hL : 10*π < L) (hy : |y| < 7/2) (j : ℕ) :
    iteratedDeriv j (shearRate ν α L) y = -averaged ν α true (2*π/L) j y := by
  obtain ⟨h₀,hd,hd'⟩ := scales hL
  induction j generalizing y with
  | zero =>
    rw [iteratedDeriv_zero,shearRate,(periodicU_parameter ha hb he p hL hy).deriv,
      mul_div_cancel₀ _ h₀.ne']
  | succ j ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (averaged_deriv ha hb he p hd hd'.le true j hy).neg.congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hy)] with v hv
    exact ih hv

theorem shearRate_vertical (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hL : 10*π < L) (hy : |y| < 7/2) (j : ℕ) :
    HasDerivAt (iteratedDeriv j (shearRate ν α L))
      (iteratedDeriv (j+1) (shearRate ν α L) y) y := by
  obtain ⟨_,hd,hd'⟩ := scales hL
  rw [shearRate_eq ha hb he p hL hy (j+1)]
  apply (averaged_deriv ha hb he p hd hd'.le true j hy).neg.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hy)] with v hv
  exact shearRate_eq ha hb he p hL hv j

theorem shearRate_commute (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hL : 10*π < L) (hy : |y| < 7/2) (j : ℕ) :
    HasDerivAt (fun t => iteratedDeriv j (shearError ν α t) y)
      (iteratedDeriv j (shearRate ν α L) y / L) L := by
  rw [shearRate_eq ha hb he p hL hy j]
  exact shearError_parameter ha hb he p hL hy j

/-- The estimate in (fs:Uerror) with q = α - 1, including the
logarithmic derivative of the moving period. -/
theorem shearError_bound (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hL : 10*π < L) (hy : |y| ≤ 3) (j : ℕ) :
    |iteratedDeriv j (shearError ν α L) y| + |iteratedDeriv j (shearRate ν α L) y| ≤
    (20 * Cboth α (j+1) * (2*π)^(α+1)) * L^(-(α-1)-2) := by
  obtain ⟨h₀,hd,hd'⟩ := scales hL
  have hy' : |y| < 7/2 := by linarith
  rw [shearError_eq ha hb he p hL hy',shearRate_eq ha hb he p hL hy',abs_neg]
  have h (b : Bool) := averaged_bound ha hb he p hd hd'.le b j hy'
  refine (add_le_add (h false) (h true)).trans_eq ?_
  rw [div_rpow two_pi_pos.le h₀.le,
    show -(α-1)-2 = -(α+1) by ring,rpow_neg h₀.le]
  ring

end GsqgSingular.Riesz
