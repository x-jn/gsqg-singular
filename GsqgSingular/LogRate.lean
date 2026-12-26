/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RateSum
public import GsqgSingular.LogTriad

@[expose] public section

/-!
# A logarithmic energy budget at the inactive endpoint

The derivative in the real Sobolev order supplies exactly the weight
needed to retain the factor 2−α. Every sum used below is absolutely
convergent for coefficients with all polynomial moments.
-/

noncomputable section
namespace GsqgSingular.LogRate
open Galerkin LogTriad

def energy (s : ℝ) (a : Coeff) : ℝ := ∑' k, wt s k * ‖a k‖^2
def cost (s : ℝ) (a : Coeff) : ℝ := ∑' k, dw s k * ‖a k‖^2
def rate (α s : ℝ) (a : Coeff) : ℝ :=
  ∑' k, 2 * wt s k * (star (a k) * rhs α a a k).re

theorem factor_bound (k : Mode) : factor k ≤ 1 + freq k ^ 2 := by
  unfold factor
  linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + freq k ^ 2)]

theorem cost_nonneg (s : ℝ) (a : Coeff) : 0 ≤ cost s a :=
  tsum_nonneg fun k => mul_nonneg (dw_pos s k).le (sq_nonneg _)

theorem energy_nonneg (s : ℝ) (a : Coeff) : 0 ≤ energy s a :=
  tsum_nonneg fun k => mul_nonneg (wt_pos s k).le (sq_nonneg _)

theorem nat_weight (m : ℕ) (k : Mode) :
    wt m k = Real.exp m * hsWeight m k := by
  rw [wt, factor, mul_add, mul_one, Real.exp_add, Real.exp_natCast_mul,
    Real.exp_log (by positivity), hsWeight]

theorem energy_five (a : Coeff) : energy 5 a = Real.exp 5 * hsEnergy 5 a := by
  have hn (k : Mode) : wt 5 k = Real.exp 5 * hsWeight 5 k := by
    simpa using nat_weight 5 k
  simp only [energy, hsEnergy, hn, mul_assoc, tsum_mul_left]

variable {s α : ℝ} {a : Coeff}

theorem order_mono {r : ℝ} (h : s ≤ r) (k : Mode) : wt s k ≤ wt r k :=
  Real.exp_monotone (mul_le_mul_of_nonneg_right h (factor_pos k).le)

theorem weight_upper (hs₁ : s ≤ 5) (k : Mode) :
    wt s k ≤ Real.exp 5 * hsWeight 5 k :=
  (order_mono hs₁ k).trans_eq (by simpa using nat_weight 5 k)

theorem cost_upper (hs₁ : s ≤ 5) (k : Mode) :
    dw s k ≤ Real.exp 5 * hsWeight 6 k := by
  refine (mul_le_mul (factor_bound k) (weight_upper hs₁ k) (wt_pos s k).le
    (by positivity)).trans_eq ?_
  simp only [hsWeight]
  ring

theorem summable_cost (hs₁ : s ≤ 5) (ha : Synthesis.Moments a) :
    Summable (fun k => dw s k * ‖a k‖ ^ 2) := by
  refine ((Rate.summable_hs 6 ha).mul_left (Real.exp 5)).of_nonneg_of_le
    (fun k => mul_nonneg (dw_pos _ _).le (sq_nonneg _)) ?_
  intro k
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cost_upper hs₁ k) (sq_nonneg _)

theorem summable_energy (hs₁ : s ≤ 5) (ha : Synthesis.Moments a) :
    Summable (fun k => wt s k * ‖a k‖ ^ 2) :=
  (summable_cost hs₁ ha).of_nonneg_of_le
    (fun k => mul_nonneg (wt_pos s k).le (sq_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (wt_le_dw s k) (sq_nonneg _))

theorem hs4_le (hs₀ : 4 ≤ s) (hs₁ : s ≤ 5) (ha : Synthesis.Moments a) :
    hsEnergy 4 a ≤ energy s a := by
  refine (Rate.summable_hs 4 ha).tsum_le_tsum (fun k => ?_) (summable_energy hs₁ ha)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he : wt 4 k = Real.exp 4 * hsWeight 4 k := by simpa using nat_weight 4 k
  refine le_trans ?_ (order_mono hs₀ k)
  rw [he]
  exact le_mul_of_one_le_left (Triad.weight_nonneg _ _) (Real.one_le_exp (by norm_num))

private def raw (α s : ℝ) (a : Coeff) (x : Mode × Mode) : ℂ :=
  ((2 * wt s x.1 : ℝ) : ℂ) * star (a x.1) * rhsTerm α a a x.2 (x.1 - x.2)

private theorem summable_raw (hu : α ≤ 2) (hs₁ : s ≤ 5) (ha : Synthesis.Moments a) :
    Summable (raw α s a) := by
  refine ((Rate.summable_raw hu 5 ha).norm.mul_left (Real.exp 5)).of_norm_bounded ?_
  rintro ⟨k,p⟩
  simp only [raw, Rate.raw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wt_pos s k).le, abs_of_nonneg (Triad.weight_nonneg 5 k)]
  rw [← mul_assoc (Real.exp 5), ← mul_assoc (Real.exp 5), mul_left_comm (Real.exp 5) |2|]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_upper hs₁ _) (abs_nonneg _)) (norm_nonneg _))
      (norm_nonneg _)

private theorem hasSum_raw (hu : α ≤ 2) (hs₁ : s ≤ 5) (ha : Synthesis.Moments a) :
    HasSum (fun x => (raw α s a x).re) (rate α s a) := by
  have H := summable_raw hu hs₁ ha
  suffices (∑' x, raw α s a x).re = rate α s a by
    rw [← this]
    exact Complex.hasSum_re H.hasSum
  rw [H.tsum_prod, Complex.re_tsum H.prod]
  apply tsum_congr
  intro k
  simp only [raw, tsum_mul_left, mul_assoc, Complex.re_ofReal_mul, rhs]

theorem summable_rate (hu : α ≤ 2) (hs₁ : s ≤ 5) (ha : Synthesis.Moments a) :
    Summable (fun k => 2 * wt s k * (star (a k) * rhs α a a k).re) := by
  have h := Complex.hasSum_re (summable_raw hu hs₁ ha).prod.hasSum
  simpa only [raw, tsum_mul_left, mul_assoc, Complex.re_ofReal_mul, rhs] using h.summable

/-- A single ordering of the input pair and the reflected output mode. -/
private def single (α s : ℝ) (a : Coeff) (p q r : Mode) : ℝ :=
  wt s r * wedge p q * symbol α p * (a p * a q * a r).re

private theorem hasSum_single (hu : α ≤ 2) (hs₁ : s ≤ 5)
    (ha : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    HasSum (fun x : Mode × Mode => single α s a x.1 x.2 (Rate.third x.1 x.2))
      (rate α s a / 2) := by
  let e := (Equiv.prodCongrRight (fun p : Mode => Equiv.addLeft p)).trans
    (Equiv.prodComm Mode Mode)
  have H := e.hasSum_iff.mpr (hasSum_raw hu hs₁ ha)
  refine (H.div_const 2).congr_fun ?_
  rintro ⟨p,q⟩
  change single α s a p q (-p-q) = (raw α s a (p+q,p)).re / 2
  rw [single, raw, sub_eq_add_neg (-p) q, ← neg_add]
  simp only [rhsTerm, add_sub_cancel_left, Complex.star_def, hs (p+q),
    show wt s (-(p+q)) = wt s (p+q) by simp only [wt, factor, freq_neg]]
  rw [show ((2 * wt s (p+q) : ℝ) : ℂ) * a (-(p + q)) *
        ((wedge p q : ℂ) * (symbol α p : ℂ) * a p * a q) =
      ((2 * wt s (p+q) * wedge p q * symbol α p : ℝ) : ℂ) *
        (a p * a q * a (-(p + q))) by push_cast; ring, Complex.re_ofReal_mul]
  ring

private theorem single_sum (α s : ℝ) (a : Coeff) {p q r : Mode} (h : p+q+r=0) :
    single α s a p q r + single α s a q p r + single α s a q r p +
    single α s a r q p + single α s a r p q + single α s a p r q =
      cyc α s p q r * (a p * a q * a r).re := by
  have hq := Triad.wedge_rot h
  have hr : wedge r p = wedge p q := by
    have hh := congrArg (wedge · p) h
    rw [wedge_add_left, wedge_add_left, wedge_self, zero_add, wedge_zero_left,
      wedge_swap q p] at hh
    linarith only [hh]
  unfold single cyc
  rw [wedge_swap q p, wedge_swap r q, wedge_swap p r, hq, hr,
    show a q * a p * a r = a p * a q * a r by ring,
    show a q * a r * a p = a p * a q * a r by ring,
    show a r * a q * a p = a p * a q * a r by ring,
    show a r * a p * a q = a p * a q * a r by ring,
    show a p * a r * a q = a p * a q * a r by ring]
  ring

/-- All six orderings have the same sum. Their pointwise sum exposes
the two differences of weights and symbols. -/
private theorem hasSum_cycle (hu : α ≤ 2) (hs₁ : s ≤ 5)
    (ha : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    HasSum (fun x : Mode × Mode => cyc α s x.1 x.2 (Rate.third x.1 x.2) *
      (a x.1 * a x.2 * a (Rate.third x.1 x.2)).re) (3 * rate α s a) := by
  have H := Rate.permute (F := single α s a) (hasSum_single hu hs₁ ha hs)
  rw [show 6 * (rate α s a / 2) = 3 * rate α s a by ring] at H
  exact H.congr_fun fun x => (single_sum α s a (Rate.resonance x.1 x.2)).symm

/-- Retain endpoint degeneration in the real-order energy rate. -/
theorem abs_rate_le_nonneg (hα : 1 < α) (hu : α ≤ 2) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 5)
    (ha : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    |rate α s a| ≤ (2 - α) * 1024 * control α a * cost s a := by
  have hb : HasSum (fun k => freq k ^ α * ‖a k‖) (control α a) :=
    (Rate.summable_control hα hu ha).hasSum
  have hc : HasSum (fun k => dw s k * ‖a k‖ ^ 2) (cost s a) :=
    (summable_cost hs₁ ha).hasSum
  have H := (Rate.separated hb hc
    (fun k => mul_nonneg (Real.rpow_nonneg (freq_nonneg _) _) (norm_nonneg _))
    (fun k => mul_nonneg (dw_pos s k).le (sq_nonneg _)) 5).mul_left (2 - α)
  rw [show (2 - α) * (3 * (4 ^ 5 * control α a * cost s a)) =
    3 * ((2 - α) * 1024 * control α a * cost s a) by ring] at H
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 3), ← abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3),
    ← Real.norm_eq_abs]
  refine (hasSum_cycle hu hs₁ ha hs).norm_le_of_bounded H ?_
  rintro ⟨p,q⟩
  simp only [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
  rw [norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  exact (LogTriad.cycle_bound_product_nonneg hα hu hs₀ hs₁ a (Rate.resonance p q)).trans_eq (by ring)

theorem abs_rate_le (hα : 1 < α) (hu : α ≤ 2) (hs₀ : 4 ≤ s) (hs₁ : s ≤ 5)
    (ha : Synthesis.Moments a) (hs : Synthesis.Symmetric a) :
    |rate α s a| ≤ (2 - α) * 1024 * control α a * cost s a :=
  abs_rate_le_nonneg hα hu (by linarith only [hs₀]) hs₁ ha hs

end GsqgSingular.LogRate
