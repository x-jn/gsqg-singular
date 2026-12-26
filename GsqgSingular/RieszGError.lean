/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszExpJet

@[expose] public section

/-!
# The moving-period derivative of the frozen kernel

The period and the horizontal frequency vary together. At fixed
angular index the only parameter dependence is through an exact
dilation, including at the diagonal.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz

variable {α v δ l a : ℝ} {m k : ℤ} {n : ℕ}

/-- The smooth difference at a fixed angular index. -/
def angularError (α : ℝ) (m : ℤ) (δ v : ℝ) :=
  periodicBlock (α-1) (2*π/δ) (δ*m) v - block (α-1) (δ*m) v

def angularJet (α : ℝ) (m : ℤ) (δ : ℝ) (j : ℕ) (v : ℝ) :=
  δ^(α-1+(j:ℝ)) * (unitModeJet α m j (δ*v)).re

private theorem jet_real (ha : 1 < α) (hb : α < 2)
    (m : ℤ) (j : ℕ) (hv : |v| ≤ 1) :
    HasDerivAt (fun x => (unitModeJet α m j x).re)
      (unitModeJet α m (j+1) v).re v :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt v
    (unitModeJet_deriv ha hb m (by linarith [two_le_pi]) j)

theorem angularJet_vertical (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (m : ℤ) (j : ℕ) (hv : |δ*v| ≤ 1) :
    HasDerivAt (angularJet α m δ j) (angularJet α m δ (j+1) v) v := by
  have hd := (jet_real ha hb m j hv).comp v ((hasDerivAt_id' v).const_mul δ)
  rw [mul_one] at hd
  unfold angularJet
  rw [Nat.cast_add,Nat.cast_one,← add_assoc,rpow_add_one hδ.ne',mul_right_comm]
  simpa only [mul_assoc,Function.comp_def] using hd.const_mul (δ^(α-1+(j:ℝ)))

theorem angularJet_parameter (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (m : ℤ) (j : ℕ) (hv : |δ*v| ≤ 1) :
    HasDerivAt (fun t => angularJet α m t j v)
      (((α-1+j)*angularJet α m δ j v + v*angularJet α m δ (j+1) v) / δ) δ := by
  have hd := (jet_real ha hb m j hv).comp δ ((hasDerivAt_id' δ).mul_const v)
  have ht := (hasDerivAt_rpow_const (p:=α-1+j) (Or.inl hδ.ne')).mul hd
  convert! ht using 1
  simp only [angularJet,Function.comp_def,Nat.cast_add,Nat.cast_one,← add_assoc,
    rpow_add_one hδ.ne',rpow_sub_one hδ.ne']
  field_simp

theorem angularError_eq (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hm : m ≠ 0) (j : ℕ) (hv : |δ*v| < 1) :
    iteratedDeriv j (angularError α m δ) v = angularJet α m δ j v := by
  induction j generalizing v with
  | zero =>
    rw [iteratedDeriv_zero,angularError,angularJet,Nat.cast_zero,add_zero]
    exact periodicBlock_sharp ha hb hδ (mul_div_cancel₀ _ hδ.ne') hm hv.le
  | succ j ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (angularJet_vertical ha hb hδ m j hv.le).congr_of_eventuallyEq
    have hc : ContinuousAt (fun x => |δ*x|) v := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds hv)] with x hx
    exact ih hx

theorem angularJet_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hm : m ≠ 0) (j : ℕ) (hv : |δ*v| ≤ 1) :
    |angularJet α m δ j v| ≤ angularConstant α j * exp (-|(m:ℝ)|/4) := by
  rw [angularJet,abs_mul,abs_of_nonneg (rpow_nonneg hδ.le _)]
  have hs : 0 ≤ α-1+(j:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  exact (mul_le_of_le_one_left (abs_nonneg _) (rpow_le_one hδ.le hδ' hs)).trans
    ((Complex.abs_re_le_norm _).trans (unitModeJet_exp ha hb hm hv j))

/-- Difference of the translated kernel sum and the central kernel in
(fs:period-Gerror), for harmonic k and period 2π n/l. -/
def harmonicError (α : ℝ) (n : ℕ) (k : ℤ) (l v : ℝ) :=
  periodicBlock (α-1) (2*π*n/l) (|(k:ℝ)| * l) v - block (α-1) (|(k:ℝ)| * l) v

theorem harmonicError_eq (α : ℝ) (hn : 0 < n) (k : ℤ) (l : ℝ) :
    harmonicError α n k l = angularError α (k*n) (l/n) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  funext y
  have he : |l/(n:ℝ)*((k*n:ℤ):ℝ)| = abs (|(k:ℝ)| * l) := by
    rw [show l/(n:ℝ)*((k*n:ℤ):ℝ) = k*l by push_cast; field_simp]
    rw [abs_mul,abs_mul,abs_abs]
  simp only [harmonicError,angularError,periodicBlock,periodFold,block,
    show 2*π/(l/(n:ℝ)) = 2*π*n/l by rw [div_div_eq_mul_div],he]

theorem harmonicError_vertical (ha : 1 < α) (hb : α < 2)
    (hn : 0 < n) (hk : k ≠ 0) (hl : 0 < l) (hv : |l/n*v| < 1) (j : ℕ) :
    HasDerivAt (iteratedDeriv j (harmonicError α n k l))
      (iteratedDeriv (j+1) (harmonicError α n k l) v) v := by
  have hm : k*n ≠ (0:ℤ) := mul_ne_zero hk (by positivity)
  have hδ : 0 < l/n := by positivity
  rw [harmonicError_eq α hn,angularError_eq ha hb hδ hm _ hv]
  apply (angularJet_vertical ha hb hδ _ j hv.le).congr_of_eventuallyEq
  have hc : ContinuousAt (fun x => |l/n*x|) v := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds hv)] with x hx
  exact angularError_eq ha hb hδ hm j hx

theorem harmonicError_parameter (ha : 1 < α) (hb : α < 2)
    (hn : 0 < n) (hk : k ≠ 0) (hl : 0 < l) (hv : |l/n*v| < 1) (j : ℕ) :
    HasDerivAt (fun t => iteratedDeriv j (harmonicError α n k t) v)
      (((α-1+j)*iteratedDeriv j (harmonicError α n k l) v +
        v*iteratedDeriv (j+1) (harmonicError α n k l) v) / l) l := by
  have hm : k*n ≠ (0:ℤ) := mul_ne_zero hk (by positivity)
  have hδ : 0 < l/n := by positivity
  have hd := (angularJet_parameter ha hb hδ (k*n) j hv.le).comp l
    ((hasDerivAt_id' l).div_const (n:ℝ))
  simp only [harmonicError_eq α hn,angularError_eq ha hb hδ hm _ hv]
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun t => angularJet α (k*n) (t/n) j v) ?_ ?_
  · convert hd using 1
    · rfl
    field_simp
  · have hc : ContinuousAt (fun t : ℝ => |t/n*v|) l := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds hv),lt_mem_nhds hl] with t ht ht'
    exact angularError_eq ha hb (div_pos ht' (by positivity)) hm j ht

end GsqgSingular.Riesz
