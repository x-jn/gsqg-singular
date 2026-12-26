/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedTurnChain
public import GsqgSingular.StripLimitZWindow

@[expose] public section

/-!
# Windows for the logarithm of the horizontal stretch

Unlike a constant-factor comparison, the small early logarithmic errors
can be summed through arbitrarily many generations.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame Scales FrameChain

variable {α b c C τ t s K κ c₀ : ℝ} {n i j : ℕ}
  {y : ℕ → Stage b} {d : WaveBounds}

theorem Steps.log_tail (h : Steps b K κ n y) (hb : 42 ≤ b)
    (ht : t ∈ Icc 0 (T b)) (hi : i ≤ j) (hj : j ≤ n)
    (hwin : window b 42 (i+1) ≤ T b-t) :
    |Real.log ((y j).F.g t) - Real.log ((y i).F.g t)| ≤ 2*size b (i+1) := by
  suffices h₁ : |Real.log ((y j).F.g t) - Real.log ((y i).F.g t)| + 2 * size b (j+1) ≤
      2*size b (i+1) from (le_add_of_nonneg_right (mul_nonneg two_pos.le (size_pos _ _).le)).trans h₁
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hw := (window_antitone (max_le (by linarith : 1 ≤ b) hb)
      (Nat.succ_le_succ hij)).trans hwin
    rw [window,show L b (j+1)^(42:ℝ) = L b (j+1)^(42:ℕ) by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast (L b (j+1)) 42] at hw
    have h₂ : |Real.log ((y (j+1)).F.g t)-Real.log ((y j).F.g t)| ≤ size b (j+1) :=
      ((h.2 j hj).2 _ ht hw).2
    have hd := dist_triangle (Real.log ((y (j+1)).F.g t)) (Real.log ((y j).F.g t))
      (Real.log ((y i).F.g t))
    simp only [Real.dist_eq] at hd
    linarith only [hd,h₂,ih (Nat.le_of_succ_le hj),size_half (by linarith : 8 ≤ b) (j+1)]

theorem Steps.log_close (h : Steps b K κ n y) (hb : 42 ≤ b)
    (ht : t ∈ Icc 0 (T b)) (hi : i ≤ n)
    (hwin : window b 42 (i+1) ≤ T b-t) :
    |Real.log ((y n).F.g t) - Real.log ((y i).F.g t)| ≤ 2 := by
  have h₁ : size b (i+1) ≤ 1 := pow_le_one₀ (inv_pos.mpr (L_pos _ _)).le
    (inv_le_one_of_one_le₀ (one_lt_L (by linarith : 0 < b) _).le)
  exact (h.log_tail hb ht hi le_rfl hwin).trans (by linarith)

def HalfSteps (b : ℝ) (n : ℕ) (y : ℕ → Stage b) : Prop :=
  ∀ i < n, ∀ t ∈ Icc 0 (T b), (y i).F.g t/2 ≤ (y (i+1)).F.g t

theorem half_steps (hd : d.good) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀)
    (hl : laws d α b c C τ c₀) {X : Type} [TopologicalSpace X] {E : Type}
    {init : (X → Wave) → E → Prop} {step : ℕ → (X → Stage b) → (X → Wave) → E → Prop}
    {o : ℕ → Output X E b} (ho : chain init step d α c C τ c₀ n o) (x : X) :
    HalfSteps b n (fun i => (o i).y x) := by
  intro i hi t ht₀
  obtain ⟨_,_,hw,F,hF⟩ := ho.2.2.1 i hi
  have h := (FrameChain.advance hd ht ht' h₀ hl ((ho.2.1 i hi.le).2 x)
    (hw x)).2 (F x)
  dsimp only
  rw [hF]
  exact h.2.1 _ ht₀

theorem interlace (hb : 42 ≤ b) (i : ℕ) : window b 42 (i+1) ≤ window b 39 i := by
  have hb₀ : 0 < b := by linarith
  have hL := log_L_pos hb₀ i
  have hL' := hb.trans (log_L_ge_base hb₀ (i+1))
  rw [← Real.log_le_log_iff (window_pos _ _ _) (window_pos _ _ _),
    log_window,log_window,H_succ,Real.log_mul (Q_pos _ _).ne' (H_pos _ _).ne',log_Q]
  nlinarith

theorem Steps.stretch_lower (h : Steps b K κ n y) (hb : 42 ≤ b)
    (hm : ∀ j ≤ n, (y j).admissible c C τ j) (hC : 0 < C)
    (hh : HalfSteps b n y) (hi : i < n) (ht : s ∈ Icc 0 (T b))
    (hwin : window b 39 i ≤ τ*window b 40 i)
    (hs : window b 39 (i+1) ≤ s) (hs' : s ≤ window b 39 i) :
    c*L b i - C - Real.log 2 - 2 ≤ Real.log ((y n).F.g (T b-s)) := by
  have ht' : T b-s ∈ Icc 0 (T b) := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have h₁ := (StripLimit.endStretch_of_stages hm i hi.le s ht (hs'.trans hwin)).2
  have h₂ := (h₁.trans (mul_le_of_le_one_right hC.le ((div_le_one (window_pos _ _ _)).mpr hs')))
  have h₃ := Real.log_le_log (Real.exp_pos _) (hm _ hi.le).grow.1
  rw [Real.log_exp] at h₃
  have hg := (y i).F.positive _ ht'
  have h₄ := Real.log_le_log (half_pos hg) (hh i hi _ ht')
  rw [Real.log_div hg.ne' two_ne_zero] at h₄
  have h₅ := h.log_close hb ht' hi (by rw [sub_sub_cancel]; exact (interlace hb (i+1)).trans hs)
  change Real.log ((y i).F.g (T b)) - Real.log ((y i).F.g (T b - s)) ≤ C at h₂
  linarith only [h₂,h₃,h₄,(abs_le.mp h₅).1]

theorem Steps.stretch_upper (h : Steps b K κ n y) (hb : 42 ≤ b)
    (hm : (y i).admissible c C τ i) (hi : i ≤ n) (ht : s ∈ Icc 0 (T b))
    (hs : window b 42 (i+1) ≤ s) :
    Real.log ((y n).F.g (T b-s)) ≤ C*L b i + Real.log 2 + 2 := by
  have ht' : T b-s ∈ Icc 0 (T b) := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hp : Ladder.p (L b 0) i ≤ 2 := Ladder.p_bound
    (by rw [L_zero,Real.log_exp]; linarith) (L_pos _ _) _
  have h₁ := (hm.ratio _ _ ht'.1 ht'.2 le_rfl).trans
    (mul_le_mul hp hm.grow.2 ((y i).F.positive _ (right_mem_Icc.mpr (T_pos b).le)).le two_pos.le)
  have h₂ := Real.log_le_log ((y i).F.positive _ ht') h₁
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne',Real.log_exp] at h₂
  have h₃ := h.log_close hb ht' hi (by rw [sub_sub_cancel]; exact hs)
  linarith only [h₂,(abs_le.mp h₃).2]

def LengthWindows (b c C : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ s ∈ Ioc 0 (T b),
    (s ≤ window b 39 i → c*L b i ≤ Real.log (g (T b-s))) ∧
    (window b 42 (i+1) ≤ s → Real.log (g (T b-s)) ≤ C*L b i)

variable {N : ℕ → ℕ} {Y : ℕ → ℕ → Stage b} {g : ℝ → ℝ}

theorem stretch_windows (hb : 42 ≤ b) (hc : 0 < c) (hC : 0 < C) (hτ : 0 < τ)
    (hN : Tendsto N atTop atTop) (h : ∀ n, Steps b K κ (N n) (Y n))
    (hm : ∀ n, ∀ i ≤ N n, (Y n i).admissible c C τ i)
    (hh : ∀ n, HalfSteps b (N n) (Y n))
    (hg : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => (Y n (N n)).F.g t) atTop (𝓝 (g t)))
    (hp : ∀ t ∈ Ico 0 (T b), 0 < g t) :
    LengthWindows b (c/2) (2*C) g := by
  have hb₀ : 0 < b := by linarith
  obtain ⟨m,hwin⟩ := StripLimit.large_enough hb₀ hτ
  filter_upwards [eventually_ge_atTop m,
    ((tendsto_L hb₀).const_mul_atTop (half_pos hc)).eventually_ge_atTop (C+Real.log 2+2),
    ((tendsto_L hb₀).const_mul_atTop hC).eventually_ge_atTop (Real.log 2+2)]
    with i hi hl hu s hs
  have ht : T b-s ∈ Ico 0 (T b) := ⟨sub_nonneg.mpr hs.2,sub_lt_self _ hs.1⟩
  have hlog := (hg _ ht).log (hp _ ht).ne'
  have hs' : s ∈ Icc 0 (T b) := ⟨hs.1.le,hs.2⟩
  constructor
  · intro hs₁
    obtain ⟨j,hj,h₁,h₂⟩ : ∃ j, i ≤ j ∧ window b 39 (j+1) ≤ s ∧ s ≤ window b 39 j := by
      rcases hs₁.eq_or_lt with h₁|h₁
      · exact ⟨i,le_rfl,(window_antitone (by norm_num; linarith : max 1 (39:ℝ) ≤ b)
          (Nat.le_succ i)).trans_eq h₁.symm,hs₁⟩
      exact window_crossing (tendsto_window hb₀ 39) hs.1 h₁
    refine ge_of_tendsto hlog ?_
    filter_upwards [hN.eventually_ge_atTop (j+1)] with n hn
    apply le_trans _ ((h n).stretch_lower hb (hm n) hC (hh n) hn hs'
      (hwin _ (hi.trans hj)) h₁ h₂)
    linarith only [hl,mul_le_mul_of_nonneg_left ((L_strictMono hb₀).monotone hj) hc.le]
  intro hs₁
  refine le_of_tendsto hlog ?_
  filter_upwards [hN.eventually_ge_atTop i] with n hn
  exact ((h n).stretch_upper hb (hm n i hn) hn hs' hs₁).trans (by linarith only [hu])

end GsqgSingular.Causal.Observed.Turn
