/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartPowers
public import GsqgSingular.LateGraphTerminal
public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# Power margins at the chosen length and time scales
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open StripTimes PacketBudget Filter

structure Margins (P : Moving) (R J e δ θ : ℝ) : Prop where
  early : Margin R e θ
  late : Margin J δ θ
  nested : J ≤ R
  cutoff : R^16*e ≤ δ
  earlyRadius : P.re ≤ e
  lateRadius : J^2*P.r₀ ≤ 1/512
  last : δ ≤ 1/512
  two : 2 ≤ J

namespace Margins

variable {P : Moving} {R J e δ θ : ℝ} (h : Margins P R J e δ θ)
include h

theorem scale (n : ℕ) (hn : n ≤ 16) : R^n * e ≤ δ :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.early.1 hn) h.early.2.1).trans h.cutoff

theorem tiny : R*e ≤ δ := by simpa using h.scale 1 (by decide)

theorem tiny' : e ≤ δ := by simpa using h.scale 0 (by decide)

theorem small : e ≤ 1 := h.tiny'.trans (h.last.trans (by norm_num))

theorem nonneg : 0 ≤ θ := h.early.2.1.trans (h.early.direct le_rfl)

theorem small_late : P.r₀ ≤ 1 :=
  (le_mul_of_one_le_left P.rpos.le (one_le_pow₀ h.late.1)).trans (h.lateRadius.trans (by norm_num))

theorem small_count : P.D ≤ R → P.D * P.re ≤ 1 := by
  intro hD
  exact (mul_le_mul hD h.earlyRadius P.re_pos.le h.early.pos.le).trans
    (h.tiny.trans (h.last.trans (by norm_num)))

theorem small_plain {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ R) (hb' : b ≤ J) (hx : x ≤ R) (hy : y ≤ J) :
    a * P.re * x + b * P.r₀ * y ≤ 1/256 := by
  have hr := h.early.pos
  have hj := h.late.pos
  have he := h.early.2.1
  have hre := P.re_pos
  have hr₀ := P.rpos
  have hi : a * P.re * x ≤ R^2 * e := calc
    _ ≤ a * P.re * R := by gcongr
    _ ≤ R * e * R := by gcongr; exact h.earlyRadius
    _ = _ := by ring
  have hl : b * P.r₀ * y ≤ J^2 * P.r₀ := calc
    _ ≤ b * P.r₀ * J := by gcongr
    _ ≤ J * P.r₀ * J := by gcongr
    _ = _ := by ring
  exact (add_le_add (hi.trans ((h.scale 2 (by decide)).trans h.last))
    (hl.trans h.lateRadius)).trans (by norm_num)

end Margins

def share (β L : ℝ) := 1/32 * L ^ (-2 * β)
def omitted (β L : ℝ) := L ^ (-3 * β)

variable {β α c₀ E L : ℝ}

theorem late_margin (hβ : 1000 ≤ β) (hL : 3200000 ≤ L) :
    Margin (L^2) (omitted β L) (share β L) ∧
    omitted β L ≤ 1/512 ∧ (L^2)^2 * (1/L^78) ≤ 1/512 := by
  have hl : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le hl
  have h : L⁻¹ ≤ 1/512 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨⟨one_le_pow₀ hl, (rpow_pos_of_pos hp _).le,?_⟩,?_,?_⟩
  · unfold share omitted
    rw [mul_assoc,← pow_mul,← Real.rpow_natCast,← Real.rpow_add hp]
    calc
      _ ≤ 100000 * L ^ (-2*β - 1) := by
        gcongr
        push_cast
        linarith
      _ = (100000 / L) * L ^ (-2*β) := by rw [Real.rpow_sub_one hp.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr
        (by linarith)) (Real.rpow_pos_of_pos hp _).le
  · refine le_trans ?_ h
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  · refine le_trans ?_ h
    rw [← pow_mul,← mul_div_assoc,mul_one,← one_div L]
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    rw [one_mul,← pow_succ]
    exact pow_le_pow_right₀ hl (by decide)

theorem early_margin {R : ℝ} (hR : 1 ≤ R) {e : ℝ} (he : 0 ≤ e)
    (h : R^16 * e ≤ omitted β L) (hl : Margin (L^2) (omitted β L) (share β L)) :
    Margin R e (share β L) := by
  refine ⟨hR,he,le_trans ?_ hl.2.2⟩
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h.trans (le_mul_of_one_le_left hl.2.1 (one_le_pow₀ hl.1))) (by norm_num)

theorem frequencies (β : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ (-(1/4):ℝ) ≤ omitted β (nextScale l) := by
  filter_upwards [tendsto_next.eventually_gt_atTop 0,
    (polynomial_little_o (3*β) (by norm_num : (0:ℝ)<1/4)).def zero_lt_one] with l hl h
  have hq := q_pos l
  change ‖nextScale l ^ (3*β)‖ ≤ 1 * ‖q l ^ (1/4:ℝ)‖ at h
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at h
  rw [omitted,neg_mul,Real.rpow_neg hq.le,Real.rpow_neg hl.le]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hl _) h

theorem tiny_cost (n : ℕ) (β : ℝ) :
    ∀ᶠ l : ℝ in atTop, (q l ^ n)^16 * epsilon l ≤ omitted β (nextScale l) := by
  filter_upwards [frequencies β,
    (epsilon_little_o ((↑(n*16):ℝ)+1/4) zero_lt_one).def zero_lt_one] with l ho h
  have hq := q_pos l
  have he := epsilon_pos l
  change ‖q l ^ ((↑(n*16):ℝ)+1/4) * epsilon l ^ (1:ℝ)‖ ≤ 1*‖(1:ℝ)‖ at h
  rw [Real.rpow_one,Real.norm_of_nonneg (by positivity),norm_one,mul_one,
    Real.rpow_add hq,Real.rpow_natCast,pow_mul,mul_right_comm] at h
  refine le_trans ?_ ho
  rw [Real.rpow_neg hq.le,← one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hq _)).mpr h

theorem early_radius (A : Motion L E) (α : ℝ) (b c : ℕ) (hc : c₀ ≤ A.c₀)
    {e : ℝ} (he : exp (-c₀ * L) ≤ e) :
    (A.clock α b c).re ≤ e := by
  let P := A.clock α b c
  have hr : P.r₀ ≤ 1 := by
    change 1 / L^78 ≤ 1
    exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ A.large)).trans_eq one_div_one
  change P.r₀ * exp (P.h * -P.S) ≤ _
  refine (mul_le_of_le_one_left (exp_pos _).le hr).trans (le_trans ?_ he)
  unfold P
  rw [mul_neg, A.growth_duration, neg_mul, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hc A.positive.le

theorem time_margins (hβ : 1000 ≤ β) (hc : 0 < c₀) (α : ℝ) (b c n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E, c₀ ≤ A.c₀ →
      Margins (A.clock α b c) (q l ^ (n+1)) (nextScale l^2)
        (epsilon l) (omitted β (nextScale l)) (share β (nextScale l)) := by
  filter_upwards [tendsto_next.eventually_ge_atTop 3200000,
    tendsto_next.eventually (Hyperplane.scaleQ_large 2), tiny_cost (n+1) β,
    linear_decay hc 0] with l hL hq he h₀ A hA
  have hL₀ := A.positive
  have hp := epsilon_pos l
  have he' : epsilon l ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Real.rpow_pos_of_pos hL₀ _).le)
  obtain ⟨hl,hd,hr⟩ := late_margin hβ hL
  rw [Real.rpow_zero, one_mul] at h₀
  exact ⟨early_margin (one_le_pow₀ (q_ge_one l)) hp.le he hl,hl,
    le_trans (show nextScale l ^ 2 ≤ q l from hq)
      (le_self_pow₀ (q_ge_one l) (Nat.succ_ne_zero _)), he,
    early_radius A α b c hA (h₀.trans (pow_le_of_le_one hp.le he' (by decide))),
    hr, hd,(show 2 ≤ nextScale l by linarith).trans (le_self_pow₀ A.large (by decide))⟩

end GsqgSingular.LateStart
