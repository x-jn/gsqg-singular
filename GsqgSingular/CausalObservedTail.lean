/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedRates
public import GsqgSingular.CausalObservedJets
public import GsqgSingular.TrialVelocity

@[expose] public section

/-!
# Uniform smallness of the forcing by all younger layers

This proof of both estimates in `gc:youngspeed` concerns the actual
velocity, including when the auxiliary clock slows down. It uses the
scaled derivative bounds but neither a comparison field nor an
assumption on the locations of the supports.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.Causal.Observed
open FiniteHistory Scales PV
open LayerScale (Growth Lengths width)

variable {α b D P first C c t : ℝ} {n i : ℕ} {g : Lengths}

theorem sharp_separation (C P D : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {first c t : ℝ} {n : ℕ} {g : Lengths},
      L b 0 ^ (-P) ≤ first → Growth b c C n g → t ∈ Icc 0 (T b) →
      ∀ i < n, width b first g (i+1) t * Q b (i+1)^(D+4) ≤
        width b first g i t * exp (-(7/10) * L b i ^ (9/10:ℝ)) := by
  have h₀ := uniform_log_cost (p := 9/10) (q := 0) (ε := 3/10)
    (by norm_num) (by norm_num) (by norm_num) (log 2) P ((D+4) * (25/16)) 0
  have h₁ := uniform_log_cost (p := 9/8) (q := 1) (ε := 3/10)
    (by norm_num) (by norm_num) (by norm_num) (2*log 2) 0 ((D+4) * (25/16)^2) (C+1)
  filter_upwards [eventually_gt_atTop 0,h₀,h₁] with b hb h0 h1
  intro first c t n g hf hg ht i hi
  have hv := hg.pos hi.le ht
  have hq := Real.rpow_pos_of_pos (Q_pos b (i+1)) (D+4)
  have hδ : width b first g (i+1) t ≤ 2 * w b i := by
    have hlow : 1 ≤ 2 * g i t := by
      rw [← hg.initial i hi.le]
      exact hg.ratio i hi.le 0 t le_rfl ht.1 ht.2
    exact (div_le_iff₀ hv).mpr ((le_mul_of_one_le_right (w_pos b i).le hlow).trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_right hδ hq.le).trans ?_
  cases i with
  | zero =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (exp_pos _).le)
    have hw := w_pos b 0
    rw [← Real.log_le_log_iff (by positivity)
      (mul_pos (Real.rpow_pos_of_pos (L_pos _ _) _) (exp_pos _)),
      log_mul (by positivity) hq.ne',log_mul (by norm_num) hw.ne',
      log_mul (Real.rpow_pos_of_pos (L_pos _ _) _).ne' (exp_pos _).ne',
      log_rpow (L_pos _ _), log_rpow (Q_pos _ _),log_w, log_Q,log_L_succ,log_exp]
    linarith only [h0 0]
  | succ j =>
    have hj : j ≤ n := by omega
    have hgi := hg.pos hj ht
    rw [LayerScale.width_succ, div_mul_eq_mul_div, le_div_iff₀ hgi]
    have hw := w_pos b (j+1)
    refine (mul_le_mul_of_nonneg_left (hg.upper hj ht) (by positivity)).trans ?_
    have hh := h1 j
    rw [Real.rpow_one] at hh
    have hl : L b j ^ (9/10:ℝ) ≤ L b j :=
      Real.rpow_le_self_of_one_le (one_lt_L hb j).le (by norm_num)
    rw [← Real.log_le_log_iff (by positivity) (mul_pos (w_pos _ _) (exp_pos _)),
      log_mul (by positivity) (by positivity),log_mul (by positivity) hq.ne',
      log_mul (by norm_num) hw.ne',log_mul (by norm_num) (exp_pos _).ne',
      log_mul (w_pos _ _).ne' (exp_pos _).ne',log_exp,log_exp,log_rpow (Q_pos _ _),
      log_Q,log_L_succ,log_L_succ,log_w,log_w,L_succ,
      ← Real.rpow_mul (L_pos _ _).le,show (5/4:ℝ)*(9/10) = 9/8 by norm_num]
    linarith only [hh,hl]

private theorem sharp_cost (α D : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i, 2 * velocityCost α * (8 * H b i * globalBound b D i) ≤
      Q b i^(D+4) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (32 * velocityCost α)] with b hb hk
  intro i
  have hq := Q_pos b i
  have hK : 32 * velocityCost α ≤ Q b i := by
    apply hk.trans
    refine le_trans ?_ ((Q_strictMono (zero_lt_one.trans_le hb)).monotone (Nat.zero_le i))
    rw [Q,L_zero,Real.log_exp]
    nlinarith only [Real.add_one_le_exp (b^2),hb]
  have he : Q b i^(D+4) = Q b i * Q b i^3 * Q b i^D := by
    rw [show D+4 = (1+3)+D by ring,Real.rpow_add hq,Real.rpow_add hq,Real.rpow_one,
      show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  rw [he,globalBound]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul hK (H_le_Q_cube b i) (H_pos b i).le hq.le) (Real.rpow_nonneg hq.le D))
  exact le_of_eq (by ring)

/-- The first factor controls the physical forcing in the trajectory
budget. The second compares it to the preceding width. -/
theorem younger_speed (ha : 1 < α) (hu : α < 2) (hD : 0 ≤ D) (C P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {first c S : ℝ} {n : ℕ} {g : Lengths}
      {W : ℕ → Schauder.Window} {lo hi : ℕ → ℝ}
      (B : ℝ) (x : Schauder.Trials W lo hi),
      L b 0 ^ (-P) ≤ first → Growth b c C n g → S ≤ T b →
      (∀ j ≤ n, Schauder.amplitude x j = LayerScale.amplitude α b first g j) →
      (∀ t ∈ Icc 0 S, ∀ j ≤ n, GlobalEnergy.SupBound (width b first g j t) 4
        (strip ha hu.le B (T_pos b) n x j t) (Q b j^D)) →
      ∀ i < n, ∀ t ∈ Icc 0 S, ∀ z,
      radius (Clock.physicalVelocity ha hu.le B (datum n x) t z -
        speed ha hu.le B (T_pos b) n x i t z) ≤ width b first g (i+1) t * Q b (i+1)^(D+4) ∧
      width b first g (i+1) t * Q b (i+1)^(D+4) ≤
        width b first g i t * exp (-(7/10) * L b i ^ (9/10:ℝ)) := by
  filter_upwards [sharp_cost α D,separated C P D,sharp_separation C P D] with b hk hw hsep
  intro first c S n g W lo hi B x hfirst hg hS he hj i hi t ht z
  have ht' : t ∈ Icc 0 (T b) := ⟨ht.1,ht.2.trans hS⟩
  refine ⟨?_,hsep hfirst hg ht' i hi⟩
  have hf := (Real.rpow_pos_of_pos (L_pos _ _) _).trans_le hfirst
  let d := fun j => width b first g j t
  let q := fun j => strip ha hu.le B (T_pos b) n x j t
  let V := fun j => Schauder.amplitude x j • Synthesis.velocity α (q j) z
  let F := fun j => 8 * H b j * globalBound b D j
  have hδ (j) (hj : j ≤ n) : 0 < d j := hg.width hf hj ht'
  have hcost (j) (hj' : j ≤ n) (ε : ℝ) (h : F j * d j ≤ ε) :
      ‖V j‖ ≤ velocityCost α * (ε - d j) := by
    have hrate : |Schauder.amplitude x j| * (d j)^(-α) ≤ 4 * H b j := by
      rw [he j hj']
      exact amplitude_rate (zero_lt_one.trans ha) hu.le hf hg hj' ht'
    exact young_step ha hu (hδ _ hj') (one_le_H _ _) (one_le_globalBound hD _ _) hrate h
      (strip_regular ha hu.le B (T_pos b) n x _ ht')
      (strip_value ha hu.le B (T_pos b) n x _ ht')
      (derivative_of_jets (hδ _ hj') (Real.rpow_nonneg (Q_pos _ _).le _) (hj t ht j hj')) z
  have hstep (j) (hj : j < n) : ‖V (j+1)‖ ≤ velocityCost α * (d j - d (j+1)) :=
    hcost _ hj _ (hw hfirst hg ht' j hj)
  have htail := telescope (show i+1 ≤ n from hi) hstep
  have hp := velocityCost_pos ha
  have hhead := hcost (i+1) hi (F (i+1) * d (i+1)) le_rfl
  rw [total ha hu.le B (T_pos b) n x ht']
  refine (PV.Convolution.radius_le_twice _).trans ?_
  let Y := fun j => ∑ k ∈ Finset.range (j+1), V k
  have hsub : Y n - Y i = (Y n - Y (i+1)) + V (i+1) := by
    rw [show Y (i+1) = Y i + V (i+1) from Finset.sum_range_succ V (i+1)]
    abel
  change 2 * ‖Y n - Y i‖ ≤ _
  rw [hsub]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add htail hhead))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk (i+1)) (hδ _ hi).le)
  change 2 * (velocityCost α * (d (i+1) - d n) +
      velocityCost α * (F (i+1)*d (i+1)-d (i+1))) ≤
    d (i+1) * (2 * velocityCost α * F (i+1))
  linarith only [mul_pos hp (hδ n le_rfl)]

theorem younger_velocity (ha : 1 < α) (hu : α ≤ 2) {W : ℕ → Schauder.Window}
    (B : ℝ) (x : TrialUpdate.Trials W α b first c C) (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    Synthesis.velocity α (TrialYoung.younger ha hu B n x i t) =
      Clock.physicalVelocity ha hu B (datum n x) t - speed ha hu B (T_pos b) n x i t := by
  rw [total ha hu B (T_pos b) n x ht,
    show speed ha hu B (T_pos b) n x n t = _ from TrialYoung.speed_sum ha hu B n x ⟨t,ht⟩ n,
    show speed ha hu B (T_pos b) n x i t = _ from TrialYoung.speed_sum ha hu B n x ⟨t,ht⟩ i,
    TrialYoung.younger_eq_sum ha hu B n x t i,GlobalEnergy.velocity_sum hu
      (fun k _ => TrialYoung.layer_regular ha hu B n x ⟨t,ht⟩ (i+k+1))]
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  conv_rhs => rw [show n+1 = (i+1)+(n-i) by omega,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show i+k+1 = i+1+k by omega]

end GsqgSingular.Causal.Observed
