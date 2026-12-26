/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetScale

@[expose] public section

/-!
# Normalizing the two residuals

The two time intervals use different denominators. The estimate on
the late interval must hold down to its moving left endpoint. The
hypothesis on the forcing rate is kept separate from the choice of
the initial scale.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter StripTimes

def start (l : ℝ) := nextScale l ^ (-78:ℝ)
def edge (c l : ℝ) := start l * exp (-c * nextScale l)
def remote (α l : ℝ) := radius α 20 l / radius α 30 l + radius α 20 l ^ (-(α-1))
def forcing (c l : ℝ) := exp (-(c/2)*nextScale l)

def early (α c d l : ℝ) :=
  (epsilon l ^ 3 + edge c l + remote α l) * edge c l + forcing d l

def late (α A d l r : ℝ) :=
  (epsilon l ^ 3 + q l ^ A * remote α l) * r +
  (q l ^ (-1/4:ℝ) + nextScale l ^ (2:ℝ) * q l ^ (-1/2:ℝ)) * r^2 +
  forcing d l

theorem tendsto_next : Tendsto nextScale atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)

theorem epsilon_small {η : ℝ} (hη : 0 < η) (A B : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A * epsilon l ^ 3 ≤ η * q l ^ B := by
  have hs := (epsilon_little_o (A-B) (by norm_num : (0:ℝ)<3)).def hη
  filter_upwards [hs] with l h
  have hq := q_pos l
  have he := epsilon_pos l
  change ‖q l ^ (A-B) * epsilon l ^ (3:ℝ)‖ ≤ η * ‖(1:ℝ)‖ at h
  rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one, Real.rpow_sub hq,
    div_mul_eq_mul_div, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hq _)).mp h

theorem linear_decay {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A * exp (-c * nextScale l) ≤ epsilon l ^ 3 := by
  filter_upwards [eventually_gt_atTop 0, log_losses 0 A 3
    (by norm_num : (0:ℝ) < 5/4) (by norm_num : (1:ℝ)/12 < 5/4) hc] with l hl h
  rw [epsilon_eq hl, Real.rpow_def_of_pos (q_pos l), ← Real.exp_add,
    ← Real.exp_natCast_mul, Real.exp_le_exp, nextScale]
  push_cast
  linarith only [h]

theorem remote_small {α : ℝ} (ha : 1 < α) (hu : α < 2) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A * remote α l ≤ epsilon l ^ 3 := by
  have hp := zero_lt_one.trans ha
  have hx : 0 < (1 - (α-1)/30) - (1 - (α-1)/20) := by linarith
  have hy : 0 < (1 - (α-1)/20) * (α-1) := mul_pos (by linarith) (by linarith)
  have h := ((width_little_o hp hx A 3).add (width_little_o hp hy A 3)).def zero_lt_one
  filter_upwards [h] with l hl
  change ‖q l ^ A * width α l ^ (-((1 - (α-1)/30) - (1 - (α-1)/20))) +
    q l ^ A * width α l ^ (-((1 - (α-1)/20) * (α-1)))‖ ≤
    1 * ‖epsilon l ^ (3:ℝ)‖ at hl
  have hw := width_pos α l
  have hq := q_pos l
  have he := epsilon_pos l
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    neg_sub, Real.rpow_sub hw, ← mul_neg, Real.rpow_mul hw.le, ← mul_add,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hl
  exact hl

/-- The small denominator r_e is used explicitly. In fact the
separation c < d/2 suffices for this scalar part of the argument. -/
theorem edge_bounds {c d : ℝ} (hc : 0 < c) (hd : c < d/2) :
    ∀ᶠ l : ℝ in atTop, 0 < edge c l ∧ edge c l ≤ start l ∧ start l ≤ 1 ∧
      1 ≤ q l * start l ∧ edge c l ≤ epsilon l ^ 3 ∧
      forcing d l ≤ epsilon l ^ 3 * edge c l * start l := by
  filter_upwards [tendsto_next.eventually_ge_atTop 1,
    linear_decay hc 0, linear_decay (sub_pos.mpr hd) 1,
    (polynomial_little_o 78 zero_lt_one).def zero_lt_one,
    (polynomial_little_o 156 zero_lt_one).def zero_lt_one] with l hL hE hD h₁ h₂
  have hq := q_pos l
  have hp := zero_lt_one.trans_le hL
  have hs : 0 < start l := Real.rpow_pos_of_pos hp _
  have hs₁ : start l ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hc₁ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hp.le)
  have power {x : ℝ} (h : ‖nextScale l ^ x‖ ≤ 1 * ‖q l ^ (1:ℝ)‖) :
      nextScale l ^ x ≤ q l := by
    rwa [Real.rpow_one, one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg hq.le] at h
  rw [Real.rpow_zero, one_mul] at hE
  rw [Real.rpow_one] at hD
  refine ⟨mul_pos hs (exp_pos _), mul_le_of_le_one_right hs.le hc₁,
    hs₁, ?_, (mul_le_of_le_one_left (exp_pos _).le hs₁).trans hE, ?_⟩
  · rw [start, Real.rpow_neg hp.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hp _)).mpr (power h₁)
  · have hm := (mul_le_mul_of_nonneg_right (power h₂) (exp_pos _).le).trans hD
    have hn := mul_le_mul_of_nonneg_right hm
      (show 0 ≤ start l * exp (-c * nextScale l) * start l by positivity)
    refine le_trans (le_of_eq ?_) (hn.trans_eq (mul_assoc _ _ _).symm)
    have hid : nextScale l ^ (156:ℝ) * (start l * start l) = 1 := by
      rw [start, ← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num
    have hex : exp (-(d/2-c) * nextScale l) * exp (-c * nextScale l) = forcing d l := by
      rw [← Real.exp_add, forcing]
      congr 1
      ring
    calc
      forcing d l = (nextScale l ^ (156:ℝ) * (start l * start l)) *
          (exp (-(d/2-c) * nextScale l) * exp (-c * nextScale l)) := by
        rw [hid,one_mul,hex]
      _ = _ := by ring

theorem quadratic_coeff :
    ∀ᶠ l : ℝ in atTop,
      q l ^ (-1/4:ℝ) + nextScale l ^ (2:ℝ) * q l ^ (-1/2:ℝ) ≤ 2 * q l ^ (-1/4:ℝ) := by
  filter_upwards [tendsto_next.eventually_gt_atTop 0,
    (polynomial_little_o 2 (by norm_num : (0:ℝ)<1/4)).def zero_lt_one] with l hl h
  have hq := q_pos l
  change ‖nextScale l ^ (2:ℝ)‖ ≤ 1 * ‖q l ^ (1/4:ℝ)‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),one_mul] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hq (-1/2:ℝ)).le
  rw [← Real.rpow_add hq, show (1/4:ℝ)+(-1/2) = -1/4 by norm_num] at h'
  linarith only [h']

private theorem normalize_early {e a v r t F : ℝ} (he : 0 ≤ e) (hr : 0 < r)
    (hr' : r ≤ e) (ht : t ≤ 1) (hv : v ≤ e) (hF : F ≤ e*r*t) (ha : 0 ≤ a) :
    a * (((e + r + v)*r + F)/r) ≤ 4 * (a*e) := by
  rw [show 4 * (a*e) = a*(4*e) by ring]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [div_le_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_right hr' hr.le, mul_le_mul_of_nonneg_right hv hr.le,
    hF,mul_le_of_le_one_right (mul_nonneg he hr.le) ht]

private theorem normalize_late {e v Q P a r r₀ t F : ℝ}
    (he : 0 ≤ e) (ha : 0 < a) (har : a ≤ r) (hr₀ : r ≤ r₀) (hs : r₀ ≤ 1)
    (hQ : 1 ≤ Q*r₀) (hP : 0 ≤ P) (hv : v ≤ e) (ht : t ≤ 2*P)
    (hF : F ≤ e*a*r₀) :
    ((e + v)*r + t*r^2 + F)/(r₀*r) ≤ 3*(Q*e) + 2*P := by
  have hr := ha.trans_le har
  have hp := hr.trans_le hr₀
  have h₁ := mul_le_mul_of_nonneg_left hQ (mul_nonneg he hr.le)
  have h₂ := mul_le_mul_of_nonneg_left har (mul_nonneg he hp.le)
  have h₃ := mul_le_mul_of_nonneg_left hr₀ (mul_nonneg hP hr.le)
  rw [div_le_iff₀ (mul_pos hp hr)]
  linarith only [h₁,h₂,h₃,hF,mul_le_mul_of_nonneg_right hv hr.le,
    mul_le_mul_of_nonneg_right ht (sq_nonneg r),mul_le_of_le_one_right
      (mul_nonneg he hr.le) hs]

/-- Before adding the carrier defect, both source bounds together
cost Q^(-1/6), uniformly down to the left endpoint r = r_e. -/
theorem source_bound {α c d G : ℝ} (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hd : c < d/2) (hG : 0 < G) (A : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ r : ℝ, edge c l ≤ r → r ≤ start l →
      q l ^ A * (early α c d l / edge c l) +
        G * (late α A d l r / (start l*r)) ≤ q l ^ (-1/6:ℝ) := by
  have hq := power_small (2*G) (by norm_num : (-1/4:ℝ) < -1/6)
    (by norm_num : (0:ℝ)<1/2)
  filter_upwards [edge_bounds hc hd, remote_small ha hu 0, remote_small ha hu A,
    quadratic_coeff, epsilon_small (by norm_num : (0:ℝ)<1/16) A (-1/6),
    epsilon_small (by positivity : 0 < (1/4)/(3*G)) 1 (-1/6), tendsto_q.eventually hq]
    with l h hr₁ hr₂ hq' he₁ he₂ hsm r har hrr
  obtain ⟨he,_,hs,hQ,hr,hF⟩ := h
  rw [Real.rpow_zero,one_mul] at hr₁
  rw [Real.rpow_one] at he₂
  have hep := pow_nonneg (epsilon_pos l).le 3
  have h₁ := normalize_early hep he hr hs hr₁ hF (Real.rpow_pos_of_pos (q_pos l) A).le
  have h₂ := normalize_late hep he har hrr hs hQ
    (Real.rpow_pos_of_pos (q_pos l) (-1/4:ℝ)).le hr₂ hq' hF
  have h₃ := mul_le_mul_of_nonneg_left he₂ (show 0 ≤ 3*G by positivity)
  rw [← mul_assoc (3*G) ((1/4)/(3*G)) _, mul_div_cancel₀ _ (by positivity : 3*G ≠ 0)] at h₃
  unfold early late
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hG.le, he₁, h₃, hsm]

end GsqgSingular.PacketBudget
