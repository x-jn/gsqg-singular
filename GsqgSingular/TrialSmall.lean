/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialSource
@[expose] public section

/-!
# Quantitative and uniform inputs for the chosen strips

These are the young data in (H4) and the first-strip theorem of the paper.
The two powers in the bound are fixed before b, n, the clock and the trial.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace GsqgSingular.TrialYoung
open SmoothStability FiniteHistory LayerScale Scales FrameChain
open TrialUpdate (Trials packetRate packetRate_bounds)

variable {α b first c C γ τ : ℝ} {W : ℕ → Schauder.Window}

theorem g_bound {p : Stage b} {i : ℕ}
    (hb : 8 ≤ log (L b 0)) (ha : p.admissible c C τ i) (t : Icc 0 (T b)) :
    p.F.g t ≤ 2 * exp (C * L b i) := by
  have hm : LaterStretch.Member c C τ (L b i) (H b i)
      (Ladder.p (L b 0) i) p.F p.ref := ha
  have hg := p.F.positive (T b) (right_mem_Icc.mpr (T_pos b).le)
  exact (hm.ratio t (T b) t.property.1 t.property.2 le_rfl).trans
    ((mul_le_mul_of_nonneg_right (Ladder.p_bound hb (L_pos b 0) i) hg.le).trans
      (mul_le_mul_of_nonneg_left hm.grow.2 (by norm_num)))

theorem radius_cost (hb : 8 ≤ log (L b 0)) (i : ℕ) :
    4 * Q b i * radius b i ≤ Q b i ^ 2 := by
  rw [log_L, pow_zero, one_mul] at hb
  have hb' : 0 < b := by linarith
  have hi : 4 ≤ L b i := by
    have h₁ := Real.add_one_le_exp b
    exact le_trans (by rw [L_zero]; linarith : 4 ≤ L b 0) ((L_strictMono hb').monotone
      (Nat.zero_le _))
  have h₂ : 4 * radius b i ≤ 1 := by
    rw [radius, ← div_eq_mul_inv, div_le_one (pow_pos (L_pos b i) _)]
    exact hi.trans (le_self_pow₀ (one_lt_L hb' _).le (by decide))
  rw [mul_right_comm]
  exact (mul_le_of_le_one_left (Q_pos _ _).le h₂).trans
    (le_self_pow₀ (one_le_Q b i) (by decide))

theorem exterior_box (hb : 0 < b) (i : ℕ) {x : Point}
    {f : Field} (h : restrict (Q b (i+1)) (radius b (i+1)) f x ≠ 0) :
    |x.1| ≤ Q b (i+1) ^ 2 ∧ |x.2| ≤ radius b i := by
  obtain ⟨h₁,h₂⟩ := restrict_support h
  refine ⟨h₁.trans (le_self_pow₀ (one_le_Q b _) (by decide)),h₂.trans ?_⟩
  exact (inv_le_inv₀ (pow_pos (L_pos b (i+1)) 30) (pow_pos (L_pos b i) 30)).mpr
    (pow_le_pow_left₀ (L_pos _ _).le ((L_strictMono hb).monotone (Nat.le_succ i)) _)

variable (hα : 1 < α) (hu : α ≤ 2)

theorem moving_source (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, ∀ (first : ℝ), 0 < first →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c C → Stage b), Family y →
      ∀ τ : ℝ, (∀ z, (y z).admissible c C τ i) →
      let a : Trials W α b first c C → Path := fun z => movingData hα hu B n i z (y z)
      UniformL1 (T b) a ∧
      ∀ (z : Trials W α b first c C) (t : Icc 0 (T b)),
      (∀ x : Point, a z t (-x) = a z t x) ∧
      (∀ x : Point, a z t x ≠ 0 → |x.1| ≤ Q b (i+1) ^ 2 ∧ |x.2| ≤ radius b i) ∧
      (∫ x, |a z t x|) ≤ Q b (i+1) ^ 2 * exp (-(16*packetRate α c)*L b (i+1)) := by
  have h := zero_lt_one.trans hα
  obtain ⟨h₀,_,hle⟩ := packetRate_bounds h hc
  have hd : 16 * packetRate α c < α*c/2 := by linarith
  filter_upwards [eventually_ge_atTop 8,relative_width h hc hC hd] with b hb hw
  have hl : 8 ≤ log (L b 0) := by rwa [L_zero,log_exp]
  intro first hf W B n i y hy τ ha
  exact ⟨moving_continuous hα hu B n i hy, fun z t =>
    ⟨moving_even hα hu B n i z (y z) t,
     fun _ h => exterior_box (by linarith : 0 < b) i h,
     (moving_mass hα hu B n hf i z (y z) t).trans
       (mul_le_mul (radius_cost hl _) (hw first W z n i _ ((y z).F.positive _ t.property)
         (g_bound hl (ha z) t)) (mul_nonneg
           (Real.rpow_pos_of_pos ((y z).F.δ_pos (w_pos b i) t.property) (-α)).le
           (mass_nonneg hf _ _ _)) (sq_nonneg _))⟩⟩

theorem first_source (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ first γ : ℝ, 0 < first → 0 < γ →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n : ℕ),
      let a : Trials W α b first c C → Path := initialData hα hu B n γ
      UniformL1 (T b) a ∧
      ∀ (z : Trials W α b first c C) (t : Icc 0 (T b)) (x : Point),
      a z t (-x) = a z t x ∧
      (a z t x ≠ 0 → |x.1| ≤ π ∧ |x.2| ≤ 2 * γ * first) ∧
      |a z t x| ≤ exp (-(16*packetRate α c)*L b 0) := by
  have ha := zero_lt_one.trans hα
  obtain ⟨h₀,_,hle⟩ := packetRate_bounds ha hc
  have hd : 16 * packetRate α c < α*c/2 := by linarith
  filter_upwards [amplitude_uniform (show 0 < α*c/2 by positivity),
    uniform_log_cost (p := 1) (q := 0) (by norm_num) (by norm_num) (sub_pos.mpr hd)
      (log 2) 0 0 0] with b hsum he
  intro first γ hf hg W B n
  refine ⟨initial_continuous hα hu B n hf hg, fun z t x =>
    ⟨initial_even hα hu B n γ z t x, fun h => restrict_support h, ?_⟩⟩
  apply (initial_bound hα hu B n hf γ z t x).trans
  apply ((mass_le n 0 z).trans (hsum 0 _)).trans
  have hh := he 0
  simp only [zero_mul, add_zero, Real.rpow_one] at hh
  rw [← Real.log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) (exp_pos _),
    log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp]
  linarith only [hh]

end GsqgSingular.TrialYoung
