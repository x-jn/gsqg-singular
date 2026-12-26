/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetTime
public import GsqgSingular.ScalesUniform
public import GsqgSingular.TimeChange
public import GsqgSingular.Stretch

@[expose] public section

/-!
# The displacement and moving-frequency budgets

The phase is evaluated at the instantaneous frequency. Only the
coefficient of its cosine is compared with the final frequency.
-/

noncomputable section
open Filter Real Set
namespace GsqgSingular.OldField
open StripTimes PacketBudget Scales

variable {α A B c G l r f S s₀ ξ a t T C H Q₀ : ℝ}
    {g lam Y W V : ℝ → ℝ}

theorem negative_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ (-(n:ℝ)) = (x⁻¹)^n := by
  rw [Real.rpow_neg hx,Real.rpow_natCast,inv_pow]

theorem late_wave (hl : 0 < l) (hf : 0 < f) {s : ℝ}
    (hs : s ∈ Icc (-FirstScale.duration c f (nextScale l)) 0) :
    Stretch.wave (nextScale l)⁻¹ f s ∈ Icc (edge c l) (start l) := by
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have h := late_range hl hf hs
  rw [start,show (-78:ℝ) = -((78:ℕ):ℝ) by norm_num,negative_nat hL.le,
    FirstScale.growth,div_eq_mul_inv,← inv_pow] at h
  rw [start,show (-78:ℝ) = -((78:ℕ):ℝ) by norm_num,negative_nat hL.le]
  exact h

theorem late_frequency (h : TimeChange.Evolution s₀ Q₀ S f H lam Y)
    {s : ℝ} (hs : s ∈ Icc (-2*S) 0) :
    |lam s-f| ≤ Q₀ ^ (-(1/2):ℝ) :=
  (le_add_of_nonneg_right (h.pos s ⟨h.start.le.trans hs.1,hs.2⟩).2.le).trans (h.terminal s hs)

theorem physical_frequency (h : TimeChange.Late a T α C l Q₀ S f g Y W V A)
    (ht : t ∈ Icc a T) (hs : TimeChange.clock T V t ∈ Icc (-2*S) 0) :
    |TimeChange.freq f T g t-f| ≤ Q₀ ^ (-(1/2):ℝ) := by
  have h₀ := late_frequency h.coefficients hs
  rw [Function.comp_apply,h.rescale.left ht] at h₀
  exact h₀

theorem epsilon_cost (hG : 0 < G) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, G * epsilon l ^ 2 ≤ ((q l)⁻¹)^n := by
  filter_upwards [eps_small (inv_pos.mpr hG) n,tendsto_next.eventually_gt_atTop 0]
    with l he hL
  have hq := q_pos l
  have hs : epsilon l ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hL.le _))
  have he' : epsilon l ^ 2 ≤ epsilon l :=
    pow_le_of_le_one (epsilon_pos l).le hs (by decide)
  rw [Real.rpow_natCast,← one_div,le_div_iff₀ hG] at he
  rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left he' (mul_pos hG (pow_pos hq n)).le]

def packetCost (α A B c G P l r : ℝ) :=
  G * ((nextScale l^(A-B) + nextScale l^(-76:ℝ) +
    q l ^ (-1/4:ℝ) + q l ^ P / PacketBudget.radius α 30 l)*r +
    q l ^ P * (edge c l + epsilon l ^ 3))

theorem eventually_packet (ha : 1 < α) (hu : α < 2) (hA : 0 ≤ A)
    (hB : B = 10*(A+100)) (hc : 0 < c) (hG : 0 < G) (P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      Q b (i+1) ^ (-(1/2):ℝ) ≤ ((L b (i+1))⁻¹)^30 ∧
      ∀ r : ℝ, 0 ≤ r → packetCost α A B c G P (L b i) r ≤
        ((L b (i+1))⁻¹)^40*r + ((Q b (i+1))⁻¹)^510 := by
  have h₁ := neg_power_small zero_lt_one zero_lt_one (by norm_num : (0:ℝ) < 1/2) 30
  filter_upwards [eventually_all_L h₁, eventually_all_L (central_budget ha hu hA hB hc hG P),
    eventually_all_L (epsilon_cost zero_lt_one 510), eventually_all_L (eventually_ge_atTop 1)]
    with b hf hcost hε hl i
  constructor
  · have h := hf i
    rw [one_mul,one_mul,q_scales,next_scales,
      show (-30:ℝ) = -((30:ℕ):ℝ) by norm_num,negative_nat (L_pos _ _).le] at h
    exact h
  intro r hr
  have he := hε i
  rw [one_mul,q_scales] at he
  have h := hcost i r hr
  change packetCost α A B c G P (L b i) r ≤ _ at h
  rw [next_scales] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hr) he)
  rw [← negative_nat (L_pos _ _).le]
  exact Real.rpow_le_rpow_of_exponent_le (hl _) (by norm_num)

theorem eventually_early (hG : 0 < G) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      G * (epsilon (L b i)^2 + forcing (4*c) (L b i)) ≤ ((Q b (i+1))⁻¹)^510 := by
  filter_upwards [eventually_all_L (epsilon_cost (mul_pos zero_lt_two hG) 510),
    eventually_all_L (edge_bounds hc (by linarith : c < (4*c)/2))] with b hb he i
  have h := hb i
  rw [q_scales] at h
  have hL : 0 < nextScale (L b i) := Real.rpow_pos_of_pos (L_pos _ _) _
  have hε := epsilon_pos (L b i)
  have hs : epsilon (L b i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hL.le _))
  obtain ⟨hp,he₀,h₀,_,_,hcost⟩ := he i
  have hle : forcing (4*c) (L b i) ≤ epsilon (L b i)^2 :=
    hcost.trans ((mul_le_of_le_one_right (by positivity) h₀).trans
      ((mul_le_of_le_one_right (by positivity) (he₀.trans h₀)).trans
        (pow_le_pow_of_le_one hε.le hs (by decide))))
  linarith only [h,mul_le_mul_of_nonneg_left hle hG.le]

end GsqgSingular.OldField
end
