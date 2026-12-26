/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialDomain

@[expose] public section

/-!
# Younger profiles on the full trial space

Their total amplitude is small in the coordinates of the present
strip, including on trajectories for which the auxiliary clock is active.
The estimate is uniform in the last index of the trial.
-/

noncomputable section
open Set Real Filter
open scoped Topology
namespace GsqgSingular.TrialYoung
open SmoothStability FiniteHistory LayerScale Scales
open TrialUpdate (Trials)

variable {α b first c C B : ℝ} {n i : ℕ} {W : ℕ → Schauder.Window}

def tail (n i : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n-i), a (i+k+1)

theorem decompose (hi : i ≤ n) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n+1), a k =
      (∑ k ∈ Finset.range (i+1), a k) + tail n i a := by
  have h : n+1 = (i+1)+(n-i) := by omega
  conv_lhs => rw [h,Finset.sum_range_add]
  unfold tail
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  omega

def mass (n i : ℕ) (z : Trials W α b first c C) : ℝ :=
  tail n i (Schauder.amplitude z)

theorem mass_le (n i : ℕ) (z : Trials W α b first c C) :
    mass n i z ≤ ∑ k ∈ Finset.range (n-i), exp (-(α*c/2)*L b (i+k)) :=
  by
    unfold mass tail
    apply Finset.sum_le_sum
    exact fun k _ => (z.2 (i+k+1)).property.2


theorem mass_nonneg (hf : 0 < first) (n i : ℕ) (z : Trials W α b first c C) :
    0 ≤ mass n i z :=
  by
    unfold mass tail
    apply Finset.sum_nonneg
    exact fun k _ => (lower_pos hf).le.trans (z.2 (i+k+1)).property.1

/-- It suffices for the first amplitude to have any fixed polynomial lower bound. -/
theorem uniform_mass {d : ℝ} (hα : 0 < α) (hc : 0 < c) (hd : d < α*c/2)
    (C P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ (first : ℝ), L b 0 ^ (-P) ≤ first ^ α →
      ∀ (W : ℕ → Schauder.Window) (z : Trials W α b first c C) (n i : ℕ),
        mass n i z ≤ 2 * exp (-(α*c/2)*L b i) ∧
        mass n i z ≤ exp (-d*L b i) * Schauder.amplitude z i := by
  have hp : 0 < α*c/2 := by positivity
  filter_upwards [amplitude_uniform hp,relative_amplitude hp hd (2*α*C),
    uniform_log_cost (p := 1) (q := 0) (by norm_num) (by norm_num)
      (sub_pos.mpr hd) (log 2) P 0 0] with b he hr hk
  intro first hf W z n i
  have ht := (mass_le n i z).trans (he i _)
  refine ⟨ht,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (z.2 i).property.1 (exp_pos _).le)
  cases i with
  | zero =>
    refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hf (exp_pos _).le))
    have hh := hk 0
    simp only [zero_mul, add_zero, Real.rpow_one] at hh
    rw [← log_le_log_iff (mul_pos (by norm_num) (exp_pos _))
      (mul_pos (exp_pos _) (Real.rpow_pos_of_pos (L_pos _ _) _)), log_mul (by norm_num) (exp_pos _).ne',
      log_mul (exp_pos _).ne' (Real.rpow_pos_of_pos (L_pos _ _) _).ne', log_exp, log_exp,
      log_rpow (L_pos _ _)]
    linarith only [hh]

  | succ i =>
    apply (mass_le n (i+1) z).trans
    rw [lower, neg_mul (2*α*C) (L b i), exp_neg (2*α*C*L b i), ← div_eq_mul_inv]
    exact (le_div_iff₀' (exp_pos _)).mpr (hr i _)

theorem first_amplitude {lo : ℝ} (ha : 0 < α) (hu : α < 2) (hl : 0 < lo) :
    ∀ᶠ b : ℝ in atTop, ∀ f : ℝ, lo ≤ f →
      L b 0 ^ (-(α * FirstScale.countExponent α + 1)) ≤
        (f / (FirstScale.waveCount α (L b 0) : ℝ)) ^ α := by
  have h : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using tendsto_exp_atTop
  filter_upwards [h.eventually_ge_atTop 2,
    h.eventually_ge_atTop (lo^α)⁻¹] with b hb hh
  intro f hf
  apply le_trans _ (FirstScale.first_amplitude_lower ha hu hb hl hf)
  have hL := L_pos b 0
  rw [Real.rpow_neg hL.le, Real.rpow_add hL, Real.rpow_one, mul_inv,
    div_eq_mul_inv, mul_comm (_⁻¹ : ℝ) (L b 0)⁻¹]
  exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hl _) hh)
    (inv_nonneg.mpr (Real.rpow_pos_of_pos hL _).le)


theorem moving_width (hα : 0 < α) (hb : 0 < b) (hC : 1 ≤ C)
    (i : ℕ) {g : ℝ} (hpos : 0 < g) (hg : g ≤ 2 * exp (C * L b i)) :
    (w b i / g) ^ (-α) ≤ exp (3*α*C*L b i) := by
  have hl := L_pos b i
  have ht := (one_lt_L hb i).le
  have hy := ht.trans (le_mul_of_one_le_left hl.le hC)
  have he : L b i ^ (9/10:ℝ) ≤ C * L b i :=
    (Real.rpow_le_self_of_one_le ht (by norm_num)).trans
      (le_mul_of_one_le_left hl.le hC)
  have hw := div_pos (w_pos b i) hpos
  have hlog := log_le_log hpos hg
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hlog
  rw [← log_le_log_iff (Real.rpow_pos_of_pos hw _) (exp_pos _), log_rpow hw,
      log_div (w_pos _ _).ne' hpos.ne', log_w,log_exp]
  have htwo : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs : L b i ^ (9/10:ℝ) + log g ≤ 3*C*L b i := by linarith
  linarith only [mul_le_mul_of_nonneg_left hs hα.le]

theorem relative_width (hα : 0 < α) (hc : 0 < c) (hC : 1 ≤ C) {d : ℝ} (hd : d < α*c/2) :
    ∀ᶠ b : ℝ in atTop, ∀ (first : ℝ) (W : ℕ → Schauder.Window)
      (z : Trials W α b first c C) (n i : ℕ) (g : ℝ),
      0 < g → g ≤ 2 * exp (C * L b i) →
      (w b i / g) ^ (-α) * mass n (i+1) z ≤ exp (-d*L b (i+1)) := by
  filter_upwards [eventually_gt_atTop 0,
    relative_amplitude (by positivity) hd (3*α*C)] with b hb he
  intro first W z n i g hpos hg
  apply le_trans _ (he i (Finset.range (n-(i+1))))
  exact (mul_le_mul_of_nonneg_left (mass_le n (i+1) z)
    (Real.rpow_pos_of_pos (div_pos (w_pos _ _) hpos) (-α)).le).trans
    (mul_le_mul_of_nonneg_right (moving_width hα hb hC i hpos hg)
      (Finset.sum_nonneg (fun _ _ => (exp_pos _).le)))


variable (hα : 1 < α) (hu : α ≤ 2)

def younger (B : ℝ) (n : ℕ) (z : Trials W α b first c C) (i : ℕ) : Path :=
  fun t x => tail n i (fun j => Schauder.amplitude z j * strip hα hu B (T_pos b) n z j t x)

theorem strip_range (B : ℝ) (n : ℕ) (z : Trials W α b first c C) (i : ℕ)
    (t : Icc 0 (T b)) (x : Point) :
    strip hα hu B (T_pos b) n z i t x ∈ Icc (0:ℝ) 1 := by
  rw [show strip hα hu B (T_pos b) n z i t = _ from
    Clock.clockPassive_pullback hα hu B (T_pos b) (datum n z) (Schauder.profile z i) t]
  exact (z.1 i).property.1 _

theorem strip_even (B : ℝ) (n : ℕ) (z : Trials W α b first c C) (i : ℕ)
    (t : Icc 0 (T b)) (x : Point) :
    strip hα hu B (T_pos b) n z i t (-x) = strip hα hu B (T_pos b) n z i t x := by
  rw [show strip hα hu B (T_pos b) n z i t = _ from
    Clock.clockPassive_pullback hα hu B (T_pos b) (datum n z) (Schauder.profile z i) t,
    Function.comp_apply,Clock.clockFlow_odd hα hu B (T_pos b) (datum_even n z)]
  exact (z.1 i).property.2.1 _


theorem younger_range (hf : 0 < first) (B : ℝ) (n : ℕ) (z : Trials W α b first c C)
    (i : ℕ) (t : Icc 0 (T b)) (x : Point) :
    younger hα hu B n z i t x ∈ Icc 0 (mass n i z) := by
  have ha : ∀ j, 0 ≤ Schauder.amplitude z j :=
    fun j => (lower_pos hf).le.trans (z.2 j).property.1
  unfold younger mass tail
  constructor
  · apply Finset.sum_nonneg
    exact fun k _ => mul_nonneg (ha (i+k+1)) (strip_range hα hu B n z (i+k+1) t x).1
  · apply Finset.sum_le_sum
    exact fun k _ => mul_le_of_le_one_right (ha (i+k+1)) (strip_range hα hu B n z (i+k+1) t x).2

theorem younger_even (B : ℝ) (n : ℕ) (z : Trials W α b first c C)
    (i : ℕ) (t : Icc 0 (T b)) (x : Point) :
    younger hα hu B n z i t (-x) = younger hα hu B n z i t x :=
  by
    unfold younger tail
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (Schauder.amplitude z (i+k+1) * ·) (strip_even hα hu B n z (i+k+1) t x)

theorem field_evaluation : Continuous (fun w : Smooth × Point => w.1.val w.2) := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  have hp := add_pos one_pos Wiener.embedding_pos
  have h := half_pos hε
  filter_upwards [Metric.continuousAt_iff'.mp
    (((continuous_observe 4).comp continuous_fst).continuousAt (x := p))
    (ε/2/(1+Wiener.embedding)) (div_pos h hp),
    Metric.continuousAt_iff'.mp ((p.1.regular.1.continuous.comp continuous_snd).continuousAt
      (x := p)) (ε/2) h] with q hg hy
  exact (dist_triangle _ (p.1.val q.2) _).trans_lt
    ((add_lt_add ((pointwise_dist p.1 q.1 q.2).trans_lt ((lt_div_iff₀' hp).mp hg)) hy).trans_eq
      (add_halves _))


theorem younger_continuous {X : Type*} [TopologicalSpace X] (B : ℝ) (n i : ℕ)
    {z : X → Trials W α b first c C} {t : X → Icc 0 (T b)} {x : X → Point}
    (hz : Continuous z) (ht : Continuous t) (hx : Continuous x) :
    Continuous fun v => younger hα hu B n (z v) i (t v) (x v) := by
  unfold younger tail
  apply continuous_finsetSum
  intro k _
  have hs := ((history (W := W) (lo := lower α b first C) (hi := upper α b first c)
    hα hu B (T_pos b) n (i+k+1)).continuous.comp hz).eval ht
  exact ((Schauder.continuous_amplitude (i+k+1)).comp hz).mul
    (field_evaluation.comp (hs.prodMk hx))

end GsqgSingular.TrialYoung
