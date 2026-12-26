/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszFold

@[expose] public section

/-!
# Uniform exponential error for angular modes

A fraction of the two real heat exponents pays for exponential decay.
The remaining Gaussian gives an integrable majorant. We work at period
2π and only rescale after estimating the derivatives.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {q α v k : ℝ} {m j : ℤ}

theorem G_exp_le (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hv : 0 < v) :
    Band.G q k v ≤ exp (-(k*v)/2) * Band.base q (v/2) := by
  rw [Band.G_integral hq k hv,Band.base_integral hq (half_pos hv),mul_left_comm,
    ← integral_const_mul (exp (-(k*v)/2))]
  apply mul_le_mul_of_nonneg_left _ (Band.pref_pos hq).le
  refine setIntegral_mono_on (Band.G_density_integrable hq k hv)
    ((Band.heat_integrable hq (half_pos hv)).const_mul _) measurableSet_Ioi ?_
  intro u hu
  have hu' : 0 < u := hu
  rw [Band.heat,Band.heat,Band.damp,mul_assoc,← exp_add,mul_left_comm (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hu'.le _)
  apply exp_le_exp.mpr
  field_simp
  nlinarith [sq_nonneg (v*u-k),sq_nonneg (v*u)]

theorem block_continuousAt (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hv : v ≠ 0) :
    ContinuousAt (block q k) v := by
  have hc : ContinuousAt (fun t : ℝ => Band.d q / |t|^q - Band.L q |k| |t|) v :=
    (continuousAt_const.div (continuous_abs.continuousAt.rpow_const (Or.inr hq.1.le))
      (rpow_pos_of_pos (abs_pos.mpr hv) _).ne').sub
        ((Band.L_continuous hq |k|).comp continuous_abs).continuousAt
  apply hc.congr
  filter_upwards [eventually_ne_nhds hv] with t ht
  rw [block,Band.G,ite_eq_right (abs_pos.mpr ht).ne',Band.base_eq (abs_pos.mpr ht)]

private theorem one_le_integer_abs (hj : j ≠ 0) : (1:ℝ) ≤ |(j:ℝ)| := by
  exact_mod_cast (show (1:ℤ) ≤ |j| from abs_pos.mpr hj)

private theorem unit_away (hv : |v| ≤ 1) (hj : j ≠ 0) :
    3 * |(j:ℝ)| ≤ |v+(j:ℝ)*(2*π)| := by
  have ht : |(j:ℝ)*(2*π)| ≤ |v+(j:ℝ)*(2*π)| + |v| := by
    simpa using abs_sub (v+(j:ℝ)*(2*π)) v
  rw [abs_mul,abs_of_pos two_pi_pos] at ht
  linarith only [ht,one_le_integer_abs hj,hv,
    mul_le_mul_of_nonneg_left two_le_pi (abs_nonneg (j:ℝ))]

def tailMode (q : ℝ) (m j : ℤ) (v : ℝ) : ℂ :=
  if j = 0 then 0 else (block q m (v+(j:ℝ)*(2*π)):ℂ)

def weightExp (j : ℤ) := exp (-|(j:ℝ)|)

theorem weightExp_summable : Summable weightExp := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [weightExp] using Real.summable_exp_neg_nat

theorem tailMode_bound (hq : q ∈ Ioo (0:ℝ) 1) (hm : m ≠ 0) (j : ℤ) (hv : |v| ≤ 1) :
    ‖tailMode q m j v‖ ≤ Band.d q * exp (-|(m:ℝ)|/2) * weightExp j := by
  have hd := Band.d_pos hq
  by_cases hj : j = 0
  · rw [tailMode,ite_eq_left hj,norm_zero,weightExp]
    positivity
  let V := |v+(j:ℝ)*(2*π)|
  have hm' := one_le_integer_abs hm
  have hj' := one_le_integer_abs hj
  have h₁ : 3*|(j:ℝ)| ≤ V := unit_away hv hj
  have hv' : 0 < V := by linarith
  have h₂ : -( |(m:ℝ)| * V )/2 ≤ -|(m:ℝ)|/2 + -|(j:ℝ)| := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg (m:ℝ)),
      mul_le_mul_of_nonneg_left hj' (abs_nonneg (m:ℝ)),
      mul_le_mul_of_nonneg_right hm' (abs_nonneg (j:ℝ))]
  have h₃ : Band.base q (V/2) ≤ Band.d q := by
    rw [Band.base_eq (half_pos hv')]
    exact div_le_self hd.le (Real.one_le_rpow (by linarith) hq.1.le)
  rw [tailMode,ite_eq_right hj,Complex.norm_real,Real.norm_of_nonneg (block_nonneg hq _ _)]
  refine (G_exp_le hq |(m:ℝ)| hv').trans
    ((mul_le_mul (exp_le_exp.mpr h₂) h₃ (Band.base_nonneg hq (half_pos hv').le) (by positivity)).trans_eq ?_)
  rw [exp_add,weightExp]
  ring

private theorem tailMode_continuous (hq : q ∈ Ioo (0:ℝ) 1) (m j : ℤ) :
    ContinuousOn (tailMode q m j) (Icc (-1) 1) := by
  by_cases hj : j = 0
  · unfold tailMode
    simp only [ite_eq_left hj]
    exact continuousOn_const
  intro v hv
  have hn : v+(j:ℝ)*(2*π) ≠ 0 := abs_pos.mp (lt_of_lt_of_le
    (by linarith [one_le_integer_abs hj]) (unit_away (abs_le.mpr hv) hj))
  have h : ContinuousAt (fun x => block q m (x+(j:ℝ)*(2*π))) v :=
    (block_continuousAt hq m hn).comp (f:=fun x => x+(j:ℝ)*(2*π)) (continuousAt_id.add continuousAt_const)
  unfold tailMode
  simp only [ite_eq_right hj]
  exact (Complex.continuous_ofReal.continuousAt.comp h).continuousWithinAt

private theorem tailMode_sum_ne (ha : 1 < α) (hb : α < 2) (hm : m ≠ 0)
    (hv : |v| ≤ 1) (hne : v ≠ 0) :
    HasSum (fun j => tailMode (α-1) m j v) (unitModeJet α m 0 v) := by
  have hs := modeError_hasSum ha hb zero_lt_one two_pi_pos (one_mul _) hm
    (v:=v) (by linarith [two_le_pi]) hne
  simpa [tailMode,modeError,modeErrorJet] using hs

/-- Summation of all noncentral images, including their continuous
extension at the central diagonal. -/
theorem unitModeJet_tail (ha : 1 < α) (hb : α < 2) (hm : m ≠ 0) (hv : |v| ≤ 1) :
    HasSum (fun j => tailMode (α-1) m j v) (unitModeJet α m 0 v) := by
  by_cases hne : v ≠ 0
  · exact tailMode_sum_ne ha hb hm hv hne
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  let D := Band.d (α-1) * exp (-|(m:ℝ)|/2)
  have hs := weightExp_summable.mul_left D
  have hbnd (j : ℤ) (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
      ‖tailMode (α-1) m j y‖ ≤ D * weightExp j := tailMode_bound hq hm j (abs_le.mpr hy)
  have hc := continuousOn_tsum (tailMode_continuous hq m) hs hbnd
  have he : v = 0 := not_ne_iff.mp hne
  subst v
  have hn : Icc (-1:ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  have hu := (unitModeJet_deriv ha hb m (v:=0) (by simpa using pi_pos) 0).continuousAt
  have ht := (hc.continuousAt hn).tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have ht' : Tendsto (unitModeJet α m 0) (𝓝[≠] 0)
      (𝓝 (∑' j, tailMode (α-1) m j 0)) := by
    refine ht.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with y hy hy'
    exact (tailMode_sum_ne ha hb hm (abs_le.mpr hy) hy').tsum_eq
  rw [← tendsto_nhds_unique ht' (hu.tendsto.mono_left nhdsWithin_le_nhds)]
  exact (hs.of_norm_bounded fun j => hbnd j 0 (mem_of_mem_nhds hn)).hasSum

def tailConstant (q : ℝ) := Band.d q * ∑' j, weightExp j

theorem tailConstant_nonneg (hq : q ∈ Ioo (0:ℝ) 1) : 0 ≤ tailConstant q :=
  mul_nonneg (Band.d_pos hq).le (tsum_nonneg fun _ => (exp_pos _).le)

theorem unitModeJet_exp_zero (ha : 1 < α) (hb : α < 2) (hm : m ≠ 0) (hv : |v| ≤ 1) :
    ‖unitModeJet α m 0 v‖ ≤ tailConstant (α-1) * exp (-|(m:ℝ)|/2) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hs := unitModeJet_tail ha hb hm hv
  have hu := hs.summable.norm
  rw [← hs.tsum_eq]
  apply (norm_tsum_le_tsum_norm hu).trans
  exact (hu.tsum_le_tsum (fun j => tailMode_bound hq hm j hv)
    (weightExp_summable.mul_left _)).trans_eq (by rw [tsum_mul_left,tailConstant]; ring)

end GsqgSingular.Riesz
