/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetLatticeSum

@[expose] public section

/-!
# The compact cutoff on a varying lattice

After the substitution t = Δ|k| the normalized step is h = Δ/B.
The middle harmonic range admits a single telescoping logarithmic
majorant. It also covers the zero coefficient, where no reciprocal
of the frequency is taken.
-/

noncomputable section
namespace GsqgSingular.PacketBudget

open Real Filter Finset StripTimes

def momentCost (b : ℕ) (c : ℝ) :=
  (2:ℝ)^(b+2) * (1 + (Nat.factorial (2*(b+2)):ℝ)/c^(2*(b+2)))

theorem moment_pos (b : ℕ) {c : ℝ} (hc : 0 < c) : 0 < momentCost b c := by
  unfold momentCost
  positivity

theorem gevrey_polynomial {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (b : ℕ) :
    (1+x)^b * exp (-c*√x) ≤ momentCost b c * (1/(1+x))^2 := by
  have hp : 0 < 1+x := by positivity
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    mul_right_comm,← pow_add,neg_mul,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  let n := 2*(b+2)
  have hf : 0 < (Nat.factorial n:ℝ) := by positivity
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (c*√x)
    (mul_nonneg hc.le (Real.sqrt_nonneg x)) n)
  have h₁ : x^(b+2) ≤ ((Nat.factorial n:ℝ)/c^n)*exp (c*√x) := by
    rw [mul_pow, show (√x)^n = x^(b+2) by rw [show n = 2*(b+2) by rfl,
      pow_mul,Real.sq_sqrt hx]] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [h]
  have h₃ : (1+x)^(b+2) ≤ 2^(b+2)*(1+x^(b+2)) := by
    rcases le_total x 1 with h₀|h₀
    · exact (pow_le_pow_left₀ hp.le (show 1+x ≤ 2 by linarith) _).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    · refine (pow_le_pow_left₀ hp.le (show 1+x ≤ 2*x by linarith) _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change _ ≤ 2^(b+2) * (1+(Nat.factorial n:ℝ)/c^n) * exp (c*√x)
  rw [mul_assoc]
  refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [h₁, Real.one_le_exp (mul_nonneg hc.le (Real.sqrt_nonneg x))]

def dropLog (x t : ℝ) := log (1+t) - log (x+t)

theorem mesh_log_step {x h t : ℝ} (hh : 0 < h) (hx : h ≤ x)
    (hu : x ≤ 1/2) (ht : 0 ≤ t) :
    h / ((x+t)*(1+t)) ≤ 4 * (dropLog x t - dropLog x (t+h)) := by
  have hp := hh.trans_le hx
  have h₁ : x+t+h ≤ 4*(1-x)*(x+t) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-2*x) (by positivity : 0 ≤ x+t)]
  have h₂ := Real.log_le_sub_one_of_pos
    (by positivity : 0 < ((1+t+h)*(x+t))/((1+t)*(x+t+h)))
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h₂
  calc
    _ ≤ 4*(h*(1-x)/((1+t)*(x+t+h))) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ h*(1+t))]
    _ = 4*(1-((1+t+h)*(x+t))/((1+t)*(x+t+h))) := by
      field_simp
      ring
    _ ≤ _ := by
      rw [dropLog,dropLog,← add_assoc,← add_assoc x]
      linarith only [h₂]

theorem log_mesh {x h C : ℝ} {f : ℕ → ℝ} (hh : 0 < h)
    (hx : h ≤ x) (hu : x ≤ 1/2) (hc : 0 ≤ C) (hf : ∀ n, 0 ≤ f n)
    (hbound : ∀ n : ℕ, f n ≤ C * (h / ((x+n*h)*(1+n*h)))) :
    Summable f ∧ ∑' n, f n ≤ 4*C*log x⁻¹ := by
  let V (n : ℕ) := dropLog x (n*h)
  have hp := hh.trans_le hx
  have hm (n : ℕ) : f n ≤ 4*C*(V n-V (n+1)) := by
    dsimp only [V]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (hbound n).trans ?_
    rw [mul_comm 4 C,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mesh_log_step hh hx hu (by positivity)) hc
  have hs (N : ℕ) : ∑ n ∈ range N, f n ≤ 4*C*log x⁻¹ := by
    have h₀ : V 0 = log x⁻¹ := by simp [V,dropLog]
    have h₁ : 0 ≤ V N :=
      sub_nonneg.mpr (Real.log_le_log (by positivity : 0 < x+N*h) (by linarith))
    calc
      _ ≤ ∑ n ∈ range N, 4*C*(V n-V (n+1)) := sum_le_sum fun n _ => hm n
      _ = 4*C*(V 0 - V N) := by rw [← mul_sum,sum_range_sub']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨summable_of_sum_range_le hf hs, Real.tsum_le_of_sum_range_le hf hs⟩

def plateau (M t : ℝ) := if t = 0 then M else min M t⁻¹

theorem plateau_nonneg {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) : 0 ≤ plateau M t := by
  unfold plateau
  split
  · exact hM
  · exact le_min hM (inv_nonneg.mpr ht)

theorem plateau_bound {M t : ℝ} (hM : 0 < M) (_ht : 0 ≤ t) :
    plateau M t ≤ 2 / (M⁻¹+t) := by
  have hx : 0 < M⁻¹+t := by positivity
  rw [le_div_iff₀ hx]
  rcases le_total t M⁻¹ with h|h
  · have hp : plateau M t ≤ M := by unfold plateau; split; exact le_rfl; exact min_le_left _ _
    refine (mul_le_mul hp (add_le_add le_rfl h) hx.le hM.le).trans ?_
    rw [mul_add,mul_inv_cancel₀ hM.ne']
    norm_num
  · have hp := (inv_pos.mpr hM).trans_le h
    rw [plateau,ite_eq_right hp.ne']
    refine (mul_le_mul (min_le_right _ _) (add_le_add h le_rfl) hx.le (inv_pos.mpr hp).le).trans ?_
    rw [mul_add,inv_mul_cancel₀ hp.ne']
    norm_num

theorem plateau_sum {M h c : ℝ} {f : ℕ → ℝ} (b : ℕ)
    (hh : 0 < h) (hx : h ≤ M⁻¹) (hu : 2 ≤ M) (hc : 0 < c)
    (hf : ∀ n, 0 ≤ f n)
    (hb : ∀ n : ℕ, f n ≤ h * plateau M (n*h) * ((1+n*h)^b * exp (-c*√(n*h)))) :
    Summable f ∧ ∑' n, f n ≤ 8 * momentCost b c * log M := by
  have hp : 0 < M := by linarith
  have hm := moment_pos b hc
  have hu' : M⁻¹ ≤ 1/2 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hu
  have hv (n : ℕ) : f n ≤ 2*momentCost b c * (h / ((M⁻¹+n*h)*(1+n*h))) := by
    have ht : 0 ≤ n*h := by positivity
    refine (hb n).trans ?_
    have h₁ := gevrey_polynomial hc ht b
    have h₂ := plateau_bound hp ht
    have h₃ : (1/(1+n*h))^2 ≤ 1/(1+n*h) :=
      pow_le_of_le_one (by positivity) (by rw [div_le_one (by positivity)]; linarith)
        (by decide)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hh.le)
       (h₁.trans (mul_le_mul_of_nonneg_left h₃ hm.le)) (by positivity) (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨hs,hv'⟩ := log_mesh hh hx hu' (by positivity) hf hv
  rw [inv_inv] at hv'
  exact ⟨hs,by linarith only [hv']⟩

theorem gevrey_sum {h c : ℝ} (hh : 0 < h) (hu : h ≤ 1) (hc : 0 < c) (b : ℕ) :
    Summable (fun n : ℕ => h * ((1+n*h)^b * exp (-c*√(n*h)))) ∧
      ∑' n : ℕ, h * ((1+n*h)^b * exp (-c*√(n*h))) ≤ momentCost b c * 2 := by
  obtain ⟨hs,hv⟩ := mesh_series zero_lt_one hh hu le_rfl
  have hm := moment_pos b hc
  have hmaj (n : ℕ) : h * ((1+n*h)^b * exp (-c*√(n*h))) ≤
      momentCost b c * (h * (1/(1+n*h))^2) := by
    rw [mul_left_comm (momentCost b c)]
    exact mul_le_mul_of_nonneg_left (gevrey_polynomial hc (by positivity) b) hh.le
  have hw := hs.mul_left (momentCost b c)
  have ht := Summable.of_nonneg_of_le (fun _ => by positivity) hmaj hw
  refine ⟨ht,(ht.tsum_le_tsum hmaj hw).trans ?_⟩
  rw [tsum_mul_left]
  rw [mul_one] at hv
  exact mul_le_mul_of_nonneg_left hv hm.le
end GsqgSingular.PacketBudget
