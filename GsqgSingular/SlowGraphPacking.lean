/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphFrame
public import GsqgSingular.SlowGraphKernel

@[expose] public section

/-!
# Closing the nonlinear bound with the moving coefficients

The powers in the contraction estimate are independent of the strip and the
exterior path. No bound uniform over all vertical orders is needed.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.SlowGraph
open Causal StripTimes

variable {α A ε H l T R lo : ℝ} {a m : ℕ}

theorem numerical_cost {x d v b F s : ℝ}
    (hx : 3 ≤ x) (hd : 0 ≤ d) (hd' : d ≤ x)
    (_hv : 0 ≤ v) (hv' : v ≤ x^4) (hb : 0 ≤ b) (hb' : b ≤ x^3)
    (hF : 0 ≤ F) (hF' : F ≤ x)
    (hp : 4*productCost m ≤ x) (hm : 2*(m+1:ℝ) ≤ x)
    (hs : s ≤ 1) :
    v * F * d^m + 4*productCost m * (s + (m+1:ℝ)*(b*2)) ≤ x^(m+6) := by
  have he : 1 ≤ x := by linarith
  have hx' := zero_lt_one.trans_le he
  have hvf : v * F * d^m ≤ x^(m+5) := calc
    _ ≤ x^4 * x * x^m := mul_le_mul
      (mul_le_mul hv' hF' hF (by positivity)) (pow_le_pow_left₀ hd hd' m)
      (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring
  have hrow : s + (m+1:ℝ)*(b*2) ≤ 2*x^4 := by
    have h := mul_le_mul hm hb' hb hx'.le
    linarith only [hs,h,one_le_pow₀ he (n := 4)]
  have hsum : v * F * d^m + 4*productCost m * (s + (m+1:ℝ)*(b*2)) ≤ x^(m+6) := by
    have h₁ := mul_le_mul_of_nonneg_left hrow
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (productCost_nonneg m))
    have h₂ := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2*x^4)
    have h₃ : x^5 ≤ x^(m+5) := pow_le_pow_right₀ he (by omega)
    have h₄ := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^(m+5))
    rw [show m+6 = (m+5)+1 by omega, pow_succ]
    linarith only [hvf,h₁,h₂,h₃,h₄]
  exact hsum

theorem numerical {x u d T v b F s : ℝ}
    (hx : 3 ≤ x) (hu : 2*x^(m+10) ≤ u) (hd : 0 ≤ d) (hd' : d ≤ x)
    (hT : 0 ≤ T) (hT' : T ≤ x)
    (_hv : 0 ≤ v) (hv' : v ≤ x^4) (hb : 0 ≤ b) (hb' : b ≤ x^3)
    (hF : 0 ≤ F) (hF' : F ≤ x)
    (hp : 4*productCost m ≤ x) (hm : 2*(m+1:ℝ) ≤ x)
    (hs : s ≤ 1) :
    d / u * T * (v * F * d^m + 4*productCost m * (s + (m+1:ℝ)*(b*2))) ≤ 1/2 := by
  have he : 1 ≤ x := by linarith
  have hx' := zero_lt_one.trans_le he
  have hu' := lt_of_lt_of_le (by positivity : 0 < 2*x^(m+10)) hu
  have hsum := numerical_cost (m := m) hx hd hd' _hv hv' hb hb' hF hF' hp hm hs
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ d/u*T)).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hu']
  have hdt := mul_le_mul hd' hT' hT hx'.le
  calc
    _ ≤ x*x*x^(m+6) := mul_le_mul_of_nonneg_right hdt (by positivity)
    _ = x^(m+8) := by rw [pow_add, pow_add]; ring
    _ ≤ x^(m+10) := pow_le_pow_right₀ he (by omega)
    _ ≤ _ := by linarith

/-- A single threshold for the finitely many requested orders. -/
structure Ready (P : Profile α ε m) (A H lo R : ℝ) (a : ℕ) (l : ℝ) : Prop where
  frequency : 0 < lo
  large : 1 ≤ l
  three : 3 ≤ q l
  kernel : P.fixedCost ≤ q l
  shear : 4*H ≤ q l
  distortion : l^2 ≤ q l
  time : nextScale l^40 ≤ q l
  vertical : 2*(m+1:ℝ) ≤ q l
  product : 4*productCost m ≤ q l
  unit : 2*q l^(m+10) ≤ unitScale α A l
  spatial : 2*(a:ℝ)*q l ≤ unitScale α A l
  analytic : 2*R*q l ≤ unitScale α A l * lo
  small : q l^m * sizeScale l ≤ 1/32
  small₁ : q l * sizeScale l ≤ 1/32
  cutoff : 8 ≤ PacketBudget.radius α 20 l

theorem ready (P : Profile α ε m) (A H : ℝ) (hlo : 0 < lo) (R : ℝ) (a : ℕ) :
    ∀ᶠ l in atTop, Ready P A H lo R a l := by
  have h {K : ℝ} (hK : 0 < K) := unit_large (zero_lt_one.trans P.lower) P.upper A hK
  filter_upwards [eventually_ge_atTop 1, tendsto_q.eventually_ge_atTop 3,
    tendsto_q.eventually_ge_atTop P.fixedCost, tendsto_q.eventually_ge_atTop (4*H),
    distortion_small, time_small, tendsto_q.eventually_ge_atTop (2*(m+1:ℝ)),
    tendsto_q.eventually_ge_atTop (4*productCost m), h (by norm_num : (0:ℝ)<2) (m+10),
    h (by positivity : 0 < 2*(a:ℝ)+1) 1, h (by positivity : 0 < 2*|R|/lo+1) 1,
    size_small m, size_small 1, radius_eight (zero_lt_one.trans P.lower) P.upper]
    with l hl hq hk hs hd ht hm hp hu h₁ h₂ h₃ h₄ hc
  rw [pow_one] at h₁ h₂ h₄
  refine ⟨hlo,hl,hq,hk,hs,hd,ht,hm,hp,hu,?_,?_,h₃,h₄,hc⟩
  · linarith only [h₁,hq]
  · rw [← div_le_iff₀ hlo, mul_div_right_comm]
    refine (mul_le_mul_of_nonneg_right ?_ (q_pos l).le).trans h₂
    exact (div_le_div_of_nonneg_right (by linarith only [le_abs_self R]) hlo.le).trans
      (le_add_of_nonneg_right zero_le_one)

namespace Ready

variable {P : Profile α ε m} (h : Ready P A H lo R a l)
include h

theorem reserve (S : Strip T H l) (hlo : lo ≤ S.f) :
    (S.clock α A h.large).Reserve R a := by
  have hl := zero_lt_one.trans_le h.large
  refine Clock.reserve_of_floor _ a (S.frequency_lower h.large hlo) ?_ ?_
  · change 2*R ≤ unitScale α A l * (lo/l^2)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    by_cases hR : 0 ≤ R
    · exact (mul_le_mul_of_nonneg_left h.distortion (by positivity)).trans h.analytic
    · have hunit := SlowGraph.unit_pos α A l
      have hd := h.frequency
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg l)).trans
        (mul_nonneg hunit.le hd.le)
  · exact (mul_le_mul_of_nonneg_left h.distortion (by positivity)).trans h.spatial

theorem distorted : (l^2)^m * sizeScale l ≤ 1/32 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg l) h.distortion m)
    (size_pos l).le).trans h.small

theorem exterior : 2*productCost m * sizeScale l ≤ 1 := by
  have hp : 2*productCost m ≤ q l := by linarith [h.product, productCost_nonneg m]
  exact (mul_le_mul_of_nonneg_right hp (size_pos l).le).trans
    (h.small₁.trans (by norm_num))

theorem size_le : sizeScale l ≤ 1/32 :=
  (le_mul_of_one_le_left (size_pos l).le (q_ge_one _)).trans h.small₁

theorem contract (S : Strip T H l) (d : ℝ) {s : ℝ} (hs : s ≤ 1) :
    let C := S.clock α A h.large
    C.cost * (Clock.selfCost (P.kernel d) (Clock.complexify (S.speedPath α)) C +
        4*productCost m*(s + (m+1:ℝ)*(‖S.shearPath‖*2))) ≤ 1/2 :=
  numerical (m := m) (v := ‖Clock.complexify (S.speedPath α)‖)
    (b := ‖S.shearPath‖) (F := P.fixedCost) h.three h.unit (sq_nonneg l) h.distortion S.time.le (S.length.trans h.time)
    (norm_nonneg _) ((Clock.complexify_norm _).trans
      (S.speedPath_bound (zero_lt_one.trans P.lower) P.upper h.large h.distortion))
    (norm_nonneg _) (S.shearPath_bound h.shear) P.fixedCost_nonneg h.kernel
    h.product h.vertical hs

end Ready
end GsqgSingular.SlowGraph
