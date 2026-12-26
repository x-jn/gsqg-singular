/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszExp
public import GsqgSingular.RieszLandau

@[expose] public section

/-!
# Exponential decay in every fixed vertical derivative

The power of the exponential is independent of the vertical derivative
order. Constants may grow with that order. The interpolation is used
only on the smooth image error, including at zero.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz

variable {α v δ L : ℝ} {m : ℤ}

def angularConstant (α : ℝ) (n : ℕ) :=
  (8:ℝ)^((2*n)^2) * (tailConstant (α-1) + modeConstant α * 3^(2*n) * (2*n).factorial)

theorem angularConstant_pos (ha : 1 < α) (hb : α < 2) (n : ℕ) : 0 < angularConstant α n := by
  have hu := tailConstant_nonneg (q:=α-1) ⟨by linarith,by linarith⟩
  have hm := modeConstant_pos ha hb
  unfold angularConstant
  positivity

theorem unitModeJet_exp (ha : 1 < α) (hb : α < 2) (hm : m ≠ 0) (hv : |v| ≤ 1) (n : ℕ) :
    ‖unitModeJet α m n v‖ ≤ angularConstant α n * exp (-|(m:ℝ)|/4) := by
  let A := tailConstant (α-1) + modeConstant α * 3^(2*n) * (2*n).factorial
  have hu := tailConstant_nonneg (q:=α-1) ⟨by linarith,by linarith⟩
  have hc := modeConstant_pos ha hb
  have hA : 0 < A := by unfold A; positivity
  have h₀ : tailConstant (α-1) ≤ A := le_add_of_nonneg_right (by positivity)
  by_cases hn : n = 0
  · subst n
    apply (unitModeJet_exp_zero ha hb hm hv).trans
    have ht : exp (-|(m:ℝ)|/2) ≤ exp (-|(m:ℝ)|/4) := exp_le_exp.mpr (by linarith [abs_nonneg (m:ℝ)])
    exact mul_le_mul (by simpa [angularConstant,A] using h₀) ht (exp_pos _).le
      (angularConstant_pos ha hb _).le
  let h := exp (-|(m:ℝ)|/(4*n))
  have hh : 0 < h := exp_pos _
  have hh' : h ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by positivity))
  have he : h^n = exp (-|(m:ℝ)|/4) := by
    unfold h
    rw [← exp_natCast_mul]
    congr 1
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have he' : h^(2*n) = exp (-|(m:ℝ)|/2) := by
    rw [two_mul,pow_add,he,← exp_add]
    congr 1
    ring
  have hd (i : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
      HasDerivAt (unitModeJet α m i) (unitModeJet α m (i+1) x) x :=
    unitModeJet_deriv ha hb _ (by linarith [two_le_pi]) i
  rw [← he]
  apply jet_interpolation hd n hA.le hh hh' _ _ hv
  · intro x hx
    rw [he']
    exact (unitModeJet_exp_zero ha hb hm hx).trans
      (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le)
  · intro x hx
    exact (unitModeJet_bound ha hb _ (v:=x) (by linarith [two_le_pi]) _).trans
      (le_add_of_nonneg_left hu)

/-- Exact dilation law for the frozen kernel, with the same diagonal
representative on both sides. -/
theorem block_scale (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (k v : ℝ) :
    block (α-1) (δ*k) v = δ^(α-1) * block (α-1) k (δ*v) := by
  by_cases hv : v = 0
  · simp [block,Band.G,hv]
  have he (x : ℝ) :
      wave (δ*k) x * (G α x v:ℂ) = δ^α • (wave k (δ*x) * (G α (δ*x) (δ*v):ℂ)) := by
    rw [← scale_plane α hδ x v,Complex.real_smul,
      show wave (δ*k) x = wave k (δ*x) by unfold wave; congr 1; push_cast; ring]
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [block,block,Complex.ofReal_mul,← horizontal ha hb _ hv,
    ← horizontal ha hb _ (mul_ne_zero hδ.ne' hv)]
  simp_rw [he]
  rw [integral_smul,Measure.integral_comp_mul_left
    (fun t => wave k t * (G α t (δ*v):ℂ)),abs_of_pos (inv_pos.mpr hδ),
    smul_smul,← div_eq_mul_inv,← rpow_sub_one hδ.ne',Complex.real_smul]

/-- The noncentral image sum is smooth through the diagonal. The
central term has the value fixed by Band.G at coincidence. -/
theorem block_translate_sum (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hm : m ≠ 0) (hv : |δ*v| ≤ 1) :
    HasSum (fun a : ℤ => block (α-1) (δ*m) (v+(a:ℝ)*L))
      (block (α-1) (δ*m) v + δ^(α-1) * (unitModeJet α m 0 (δ*v)).re) := by
  have h₁ := Complex.hasSum_re (unitModeJet_tail ha hb hm hv)
  have h₀ := hasSum_ite_eq (0:ℤ) (block (α-1) (δ*m) v)
  refine (h₀.add (h₁.mul_left (δ^(α-1)))).congr_fun fun a => ?_
  by_cases hj : a = 0
  · simp [hj,tailMode]
  rw [block_scale ha hb hδ m (v+(a:ℝ)*L),
    show δ*(v+(a:ℝ)*L) = δ*v+(a:ℝ)*(2*π) by rw [← hper]; ring]
  simp only [tailMode,ite_eq_right hj,zero_add,Complex.ofReal_re]

theorem periodicBlock_sharp (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hm : m ≠ 0) (hv : |δ*v| ≤ 1) :
    periodicBlock (α-1) L (δ*m) v - block (α-1) (δ*m) v =
      δ^(α-1) * (unitModeJet α m 0 (δ*v)).re := by
  rw [periodicBlock,periodFold,(block_translate_sum ha hb hδ hper hm hv).tsum_eq,add_sub_cancel_left]

end GsqgSingular.Riesz
