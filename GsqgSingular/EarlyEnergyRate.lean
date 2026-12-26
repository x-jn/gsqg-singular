/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyWeights
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# The backward scale and time-dependent jet weights

The auxiliary integral absorbs all sign changes of the dilation
coefficient. Only the later-to-earlier scale ratio is used in its upper
bound. The nonnegative remainder of the logarithmic weight derivative
will be discarded in the backward differential inequality.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word)

structure Clock where
  T : ℝ
  N : ℝ
  P : ℝ
  S : ℝ
  H : ℝ
  p : ℝ → ℝ
  χ : ℝ → ℝ
  time : 0 ≤ T
  nOne : 1 ≤ N
  pOne : 1 ≤ P
  hNonneg : 0 ≤ H
  budget : P * (1 + 2*H*T) ≤ S
  cont : ContinuousOn p (Icc 0 T)
  chi : ContinuousOn χ (Icc 0 T)
  pos : ∀ t ∈ Icc 0 T, 0 < p t
  endp : p T = 1
  deriv : ∀ t ∈ Ioo 0 T, HasDerivAt p (2*χ t*p t) t
  cost : ∀ t ∈ Icc 0 T, |χ t| ≤ H
  ratio : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc t T, p t / p s ≤ P

namespace Clock
variable (c : Clock) {t : ℝ}

def speed (t : ℝ) := 2 * |c.χ t| / c.p t
def aux (t : ℝ) := 1 + ∫ r in t..c.T, c.speed r
def K (t : ℝ) := c.p t * c.aux t
def h (t : ℝ) := (c.N * c.aux t)⁻¹
def gain (t : ℝ) := c.speed t / c.aux t
def dotK (t : ℝ) := 2*c.χ t*c.K t - c.p t*c.speed t

theorem p_upper (ht : t ∈ Icc 0 c.T) : c.p t ≤ c.P := by
  simpa only [c.endp, div_one] using c.ratio t ht c.T (right_mem_Icc.mpr ht.2)

theorem speed_nonneg (ht : t ∈ Icc 0 c.T) : 0 ≤ c.speed t :=
  div_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (c.pos _ ht).le

theorem speed_cont : ContinuousOn c.speed (Icc 0 c.T) :=
  (continuousOn_const.mul c.chi.abs).div c.cont (fun _ hr => (c.pos _ hr).ne')

theorem aux_cont : ContinuousOn c.aux (Icc 0 c.T) := by
  have hi : IntegrableOn c.speed (uIcc 0 c.T) := by
    rw [uIcc_of_le c.time]
    exact c.speed_cont.integrableOn_compact isCompact_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le c.time] at hc
  exact continuousOn_const.add hc

theorem aux_end : c.aux c.T = 1 := by simp [aux]

theorem aux_one (ht : t ∈ Icc 0 c.T) : 1 ≤ c.aux t :=
  le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2
    (fun _ hr => c.speed_nonneg (Icc_subset_Icc_left ht.1 hr)))

theorem aux_pos (ht : t ∈ Icc 0 c.T) : 0 < c.aux t :=
  zero_lt_one.trans_le (c.aux_one ht)

theorem aux_deriv (ht : t ∈ Ioo 0 c.T) : HasDerivAt c.aux (-c.speed t) t :=
  (intervalIntegral.integral_hasDerivAt_left
    ((c.speed_cont.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le)
    ((c.speed_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (c.speed_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add 1

theorem K_cont : ContinuousOn c.K (Icc 0 c.T) := c.cont.mul c.aux_cont

theorem K_deriv (ht : t ∈ Ioo 0 c.T) : HasDerivAt c.K (c.dotK t) t := by
  refine ((c.deriv t ht).mul (c.aux_deriv ht)).congr_deriv ?_
  unfold dotK K
  ring

theorem dotK_le (ht : t ∈ Icc 0 c.T) : c.dotK t ≤ 2*c.χ t*c.K t :=
  sub_le_self _ (mul_nonneg (c.pos _ ht).le (c.speed_nonneg ht))


theorem K_low (ht : t ∈ Icc 0 c.T) : 1 ≤ c.K t := by
  let f := fun r => c.aux r - (c.p r)⁻¹
  have hder : ∀ r ∈ Ioo 0 c.T, ∃ z, HasDerivAt f z r ∧ z ≤ 0 := by
    intro r hr
    have hr' := Ioo_subset_Icc_self hr
    have hp := c.pos _ hr'
    refine ⟨_, (c.aux_deriv hr).sub ((c.deriv r hr).inv hp.ne'), ?_⟩
    unfold speed
    field_simp
    linarith only [le_abs_self (c.χ r)]
  have ha : AntitoneOn f (Icc 0 c.T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact c.aux_cont.sub (c.cont.inv₀ fun _ hr => (c.pos _ hr).ne')
    · intro r hr
      rw [interior_Icc] at hr
      obtain ⟨_,hd,_⟩ := hder r hr
      exact hd.differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      obtain ⟨_,hd,hl⟩ := hder r hr
      rw [hd.deriv]
      exact hl
  have he := ha ht (right_mem_Icc.mpr c.time) ht.2
  simp only [f, c.aux_end, c.endp, inv_one, sub_self, sub_nonneg] at he
  have hp := c.pos _ ht
  rw [← one_div] at he
  exact (div_le_iff₀' hp).mp he

theorem K_high (ht : t ∈ Icc 0 c.T) : c.K t ≤ c.S := by
  have hc := (c.speed_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc
    (μ := volume) ht.2
  have hp := c.pos _ ht
  have hP := zero_le_one.trans c.pOne
  have hg := c.hNonneg
  have h : (∫ r in t..c.T, c.p t * c.speed r) ≤ ∫ _ in t..c.T, 2*c.H*c.P := by
    refine intervalIntegral.integral_mono_on ht.2 (hc.const_mul _)
      intervalIntegrable_const ?_
    intro r hr
    have hr' := Icc_subset_Icc_left ht.1 hr
    rw [speed, show c.p t * (2 * |c.χ r| / c.p r) =
      2 * |c.χ r| * (c.p t / c.p r) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (c.cost r hr') zero_le_two)
      (c.ratio t ht r hr) (div_nonneg hp.le (c.pos _ hr').le) (by positivity)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  rw [K, aux, mul_add, mul_one]
  refine le_trans ?_ c.budget
  have hu := mul_le_mul_of_nonneg_right (sub_le_self c.T ht.1)
    (by positivity : 0 ≤ 2*c.H*c.P)
  exact (add_le_add (c.p_upper ht) (h.trans hu)).trans_eq (by ring)

theorem h_pos (ht : t ∈ Icc 0 c.T) : 0 < c.h t :=
  inv_pos.mpr (mul_pos (zero_lt_one.trans_le c.nOne) (c.aux_pos ht))

theorem h_cont : ContinuousOn c.h (Icc 0 c.T) :=
  (continuousOn_const.mul c.aux_cont).inv₀
    (fun _ ht => (mul_pos (zero_lt_one.trans_le c.nOne) (c.aux_pos ht)).ne')

theorem h_deriv (ht : t ∈ Ioo 0 c.T) :
    HasDerivAt c.h (c.gain t * c.h t) t := by
  have hN := zero_lt_one.trans_le c.nOne
  have ha := c.aux_pos (Ioo_subset_Icc_self ht)
  refine (((c.aux_deriv ht).const_mul c.N).inv (mul_pos hN ha).ne').congr_deriv ?_
  unfold gain h
  field_simp

theorem gain₀ (ht : t ∈ Icc 0 c.T) : 0 ≤ c.gain t :=
  div_nonneg (c.speed_nonneg ht) (c.aux_pos ht).le

theorem scale (ht : t ∈ Icc 0 c.T) :
    Scale (c.p t) (c.h t) c.P c.N (c.N*c.S) := by
  have hN := zero_lt_one.trans_le c.nOne
  have ha := c.aux_pos ht
  refine ⟨c.h_pos ht, inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    c.nOne (c.aux_one ht)), c.nOne, ?_, ?_, c.pOne, c.p_upper ht⟩
  · have hl := c.K_low ht
    unfold K at hl
    unfold h
    field_simp
    rwa [mul_comm]
  · have hh := c.K_high ht
    unfold K at hh
    unfold h
    field_simp
    exact hh

end Clock


variable {p h : ℝ → ℝ} {t y z : ℝ}

/-- The log derivative form is harmless at degree zero because the
underlying length is positive. -/
theorem power_rate (_hp : 0 < p t) (hd : HasDerivAt p (y * p t) t) (i : ℕ) :
    HasDerivAt (fun r => p r ^ i) ((i:ℝ) * y * p t ^ i) t := by
  refine (hd.pow i).congr_deriv ?_
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

def logRate (χ gain : ℝ) (w : Word) :=
  (2*(w.count false:ℝ) - 1)*χ + (w.count true:ℝ)*gain

theorem weight_rate (hp : 0 < p t) (hh : 0 < h t)
    (hd : HasDerivAt p (2*y*p t) t) (he : HasDerivAt h (z*h t) t) (w : Word) :
    HasDerivAt (fun r => wt (p r) (h r) w ^ 2)
      (2 * logRate y z w * wt (p t) (h t) w ^ 2) t := by
  have hF := (power_rate hp hd (w.count false)).mul (power_rate hh he (w.count true))
  have hd' := ((hF.pow 2).div hd hp.ne')
  have heq {r : ℝ} (hr : 0 < p r) :
      wt (p r) (h r) w ^ 2 = factor (p r) (h r) w ^ 2 / p r := by
    rw [wt, div_pow, Real.sq_sqrt hr.le]
  refine (hd'.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hp)] with r hr
    exact heq hr
  · rw [heq hp]
    simp only [logRate, factor, Pi.pow_apply, Pi.mul_apply]
    norm_num
    field_simp
    ring

theorem Clock.wt_cont (c : Clock) (w : Word) :
    ContinuousOn (fun t => wt (c.p t) (c.h t) w) (Icc 0 c.T) :=
  ((c.cont.pow _).mul (c.h_cont.pow _)).div (c.cont.sqrt)
    fun _ ht => (Real.sqrt_pos.mpr (c.pos _ ht)).ne'

end GsqgSingular.EarlyEnergy
