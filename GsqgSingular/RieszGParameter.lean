/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszGError

@[expose] public section

/-!
# Uniform estimate (fs:period-Gerror)

The order of vertical differentiation is fixed before the period,
the harmonic, the frequency and the point. The derivative in the
moving frequency can be taken on either side of the vertical jet.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α v l a : ℝ} {k : ℤ} {n : ℕ}

def harmonicRate (α : ℝ) (n : ℕ) (k : ℤ) (l v : ℝ) :=
  deriv (fun t => harmonicError α n k t v) l

private def rate (α : ℝ) (n : ℕ) (k : ℤ) (l : ℝ) (j : ℕ) (v : ℝ) :=
  ((α-1+j)*iteratedDeriv j (harmonicError α n k l) v +
        v*iteratedDeriv (j+1) (harmonicError α n k l) v) / l

private theorem rate_deriv (ha : 1 < α) (hb : α < 2)
    (hn : 0 < n) (hk : k ≠ 0) (hl : 0 < l) (hv : |l/n*v| < 1) (j : ℕ) :
    HasDerivAt (rate α n k l j) (rate α n k l (j+1) v) v := by
  have hd := harmonicError_vertical ha hb hn hk hl hv
  have h := (((hd j).const_mul (α-1+j)).add
    ((hasDerivAt_id' v).mul (hd (j+1)))).div_const l
  convert! h using 1
  simp only [rate,Nat.cast_add,Nat.cast_one]
  ring

private theorem harmonicRate_eq (ha : 1 < α) (hb : α < 2)
    (hn : 0 < n) (hk : k ≠ 0) (hl : 0 < l) (hv : |l/n*v| < 1) (j : ℕ) :
    iteratedDeriv j (harmonicRate α n k l) v = rate α n k l j v := by
  induction j generalizing v with
  | zero =>
    simpa only [iteratedDeriv_zero,harmonicRate,rate] using
      (harmonicError_parameter ha hb hn hk hl hv 0).deriv
  | succ j ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (rate_deriv ha hb hn hk hl hv j).congr_of_eventuallyEq
    have hc : ContinuousAt (fun x => |l/n*x|) v := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds hv)] with x hx
    exact ih hx

theorem harmonicRate_vertical (ha : 1 < α) (hb : α < 2)
    (hn : 0 < n) (hk : k ≠ 0) (hl : 0 < l) (hv : |l/n*v| < 1) (j : ℕ) :
    HasDerivAt (iteratedDeriv j (harmonicRate α n k l))
      (iteratedDeriv (j+1) (harmonicRate α n k l) v) v := by
  rw [harmonicRate_eq ha hb hn hk hl hv (j+1)]
  apply (rate_deriv ha hb hn hk hl hv j).congr_of_eventuallyEq
  have hc : ContinuousAt (fun x => |l/n*x|) v := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds hv)] with x hx
  exact harmonicRate_eq ha hb hn hk hl hx j

theorem harmonicRate_commute (ha : 1 < α) (hb : α < 2)
    (hn : 0 < n) (hk : k ≠ 0) (hl : 0 < l) (hv : |l/n*v| < 1) (j : ℕ) :
    HasDerivAt (fun t => iteratedDeriv j (harmonicError α n k t) v)
      (iteratedDeriv j (harmonicRate α n k l) v) l := by
  rw [harmonicRate_eq ha hb hn hk hl hv]
  exact harmonicError_parameter ha hb hn hk hl hv j

private theorem angular_window (hn : 0 < n) (hl : 0 < l)
    (hs : 4*l < n) (hv : |v| ≤ 4) : l/n ≤ 1 ∧ |l/n*v| < 1 := by
  have hp : (0:ℝ) < n := by positivity
  constructor
  · exact (div_le_iff₀ hp).mpr (by linarith)
  rw [abs_mul,abs_of_pos (div_pos hl hp),div_mul_eq_mul_div,div_lt_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hv hl.le,hs]

theorem harmonicError_exp (ha : 1 < α) (hb : α < 2) (hn : 0 < n)
    (hk : k ≠ 0) (hl : 0 < l) (hs : 4*l < n) (hv : |v| ≤ 4) (j : ℕ) :
    |iteratedDeriv j (harmonicError α n k l) v| ≤
      angularConstant α j * exp (-(|(k:ℝ)| * n)/4) := by
  obtain ⟨hδ',hx⟩ := angular_window hn hl hs hv
  have hm : k*n ≠ (0:ℤ) := mul_ne_zero hk (by positivity)
  have hδ : 0 < l/n := by positivity
  rw [harmonicError_eq α hn,angularError_eq ha hb hδ hm j hx]
  have he : |((k*n:ℤ):ℝ)| = |(k:ℝ)| * n := by
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos (by positivity : (0:ℝ)<n)]
  rw [← he]
  exact angularJet_bound ha hb hδ hδ' hm j hx.le

/-- Formula (fs:period-Gerror). The same rate one quarter works in
every order. The frequency stays above any prescribed a > 0. -/
theorem harmonicError_bound (ha : 1 < α) (hb : α < 2) (ha' : 0 < a) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {k : ℤ} {l v : ℝ}, 0 < n → k ≠ 0 → a ≤ l →
      4*l < n → |v| ≤ 4 →
      |iteratedDeriv j (harmonicError α n k l) v| +
      |iteratedDeriv j (harmonicRate α n k l) v| ≤ C * exp (-(|(k:ℝ)| * n)/4) := by
  let A := angularConstant α j
  let B := angularConstant α (j+1)
  have hA : 0 < A := angularConstant_pos ha hb _
  have hB : 0 < B := angularConstant_pos ha hb _
  have hp : 0 < α-1+j := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  refine ⟨A + ((α-1+j)*A + 4*B)/a,by positivity,?_⟩
  intro n k l v hn hk h₀ hs hv
  have hl := ha'.trans_le h₀
  have hx := (angular_window hn hl hs hv).2
  have ht := harmonicError_exp ha hb hn hk hl hs hv
  rw [harmonicRate_eq ha hb hn hk hl hx j,rate,abs_div,abs_of_pos hl,add_mul A]
  apply add_le_add (ht j)
  apply le_trans (div_le_div_of_nonneg_right (abs_add_le _ _) hl.le)
  rw [abs_mul,abs_mul,abs_of_pos hp]
  have he := add_le_add (mul_le_mul_of_nonneg_left (ht j) hp.le)
    (mul_le_mul hv (ht (j+1)) (abs_nonneg _) (by norm_num))
  exact (div_le_div₀ (by change 0 ≤ (α-1+j)* (A * _) + 4*(B * _); positivity) he ha' h₀).trans_eq
    (by unfold A B; ring)

end GsqgSingular.Riesz
