/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedShear
public import GsqgSingular.CausalObservedTurnChain

@[expose] public section

/-!
# The normalized wave increment

The early and late parts obey the same estimate. The absolute projection
error and the error proportional to the current speed are kept separate.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Shear

open MovingFrame EarlyStretch FirstStretch Scales FrameChain

variable {α b c C D a τ c₀ t : ℝ} {n i : ℕ} {d : WaveBounds}
  {M : Mat} {y : Stage b} {w : Wave}

def bound (d : WaveBounds) := 2*(d.upper+2+d.shear)

theorem bound_pos (hd : d.good) : 0 < bound d := by
  have := hd.2.1
  have := hd.2.2.2.2
  unfold bound
  positivity

def tiny (b : ℝ) (i : ℕ) := ((L b i)⁻¹)^78

theorem tiny_sq (b : ℝ) (i : ℕ) : tiny b i = Turn.size b i ^2 := by
  rw [Turn.size,← pow_mul]
  rfl

theorem tiny_nonneg (b : ℝ) (i : ℕ) : 0 ≤ tiny b i := by rw [tiny_sq]; positivity

theorem tiny_le (hb : 0 < b) (i : ℕ) : tiny b i ≤ 1 :=
  pow_le_one₀ (inv_pos.mpr (L_pos _ _)).le (inv_le_one_of_one_le₀ (one_lt_L hb _).le)

theorem tiny_antitone (hb : 0 < b) : Antitone (tiny b) := by
  intro i j hij
  have h := (L_strictMono hb).monotone hij
  unfold tiny
  exact pow_le_pow_left₀ (inv_pos.mpr (L_pos _ _)).le
    (inv_anti₀ (L_pos _ _) h) _

theorem tiny_half (hb : 8 ≤ b) (i : ℕ) : 2*tiny b (i+1) ≤ tiny b i := by
  rw [tiny_sq,tiny_sq]
  have hh := pow_le_pow_left₀ (mul_nonneg two_pos.le (Turn.size_pos b (i+1)).le)
    (Turn.size_half hb i) 2
  linarith only [hh,sq_nonneg (Turn.size b (i+1))]

theorem uniform_small (ha : 0 < a) (D : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i, 8*D*tiny b i ≤ a/2 ∧ error (L b i) ≤ tiny b i := by
  have hlim : Tendsto (fun L : ℝ => 8*D*(L⁻¹)^78) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 78).const_mul (8*D)
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using Real.tendsto_exp_atTop
  filter_upwards [eventually_gt_atTop 0,hL.eventually (Ladder.all_strips
    (hlim.eventually (gt_mem_nhds (half_pos ha)))),hL.eventually (Ladder.all_strips error_small)]
    with b hb hs he i
  have h₁ : 8*D*((Ladder.L (L b 0) i)⁻¹)^78 < a/2 := hs i
  have h₂ := he i
  rw [(ladder b i).1] at h₁ h₂
  exact ⟨h₁.le,h₂.trans (pow_le_pow_of_le_one (inv_pos.mpr (L_pos _ _)).le
    (inv_le_one_of_one_le₀ (one_lt_L hb _).le) (by norm_num))⟩

theorem defect (ha : |(M (1,0)).1| ≤ D) (hc : |(M (1,0)).2| ≤ D)
    (hd : |(M (0,1)).2| ≤ D) : ‖M - base ((M (0,1)).1)‖ ≤ 2*D := by
  have hD := (abs_nonneg _).trans ha
  apply Box.opNorm
  constructor
  · change |(M (1,0)).1 - (M (0,1)).1*0| ≤ D
    simpa only [mul_zero,sub_zero] using ha
  · change |(M (0,1)).1 - (M (0,1)).1*1| ≤ D
    simpa using hD
  · change |(M (1,0)).2 - 0| ≤ D
    simpa using hc
  · change |(M (0,1)).2 - 0| ≤ D
    simpa using hd

theorem q_cost (hb : 8 ≤ b) (i : ℕ) : Q b i*((Q b i)⁻¹)^500 ≤ tiny b i := by
  have hb₀ : 0 < b := by linarith
  have hL := one_lt_L hb₀ i
  have hQ := one_lt_Q hb₀ i
  have h : L b i ≤ Q b i := by
    rw [← Real.log_le_log_iff (L_pos _ _) (Q_pos _ _),log_Q]
    have h₀ := (L_strictMono hb₀).monotone (Nat.zero_le i)
    have hi := Real.log_le_log (L_pos _ _) h₀
    rw [L_zero,Real.log_exp] at hi
    exact le_self_pow₀ (by linarith) (by norm_num)
  calc
    _ = ((Q b i)⁻¹)^499 := by
      rw [show (500:ℕ)=499+1 by norm_num,pow_succ',← mul_assoc,mul_inv_cancel₀ (Q_pos _ _).ne',one_mul]
    _ ≤ ((Q b i)⁻¹)^78 := pow_le_pow_of_le_one (inv_pos.mpr (Q_pos _ _)).le
      (inv_le_one_of_one_le₀ hQ.le) (by norm_num)
    _ ≤ _ := pow_le_pow_left₀ (inv_pos.mpr (Q_pos _ _)).le (inv_anti₀ (L_pos _ _) h) _

theorem wave_defect (hw : w.next d α τ c₀ i y) (ht : t ∈ Icc 0 (T b))
    (ha : 0 < α) (hb : 8 ≤ b) (hd : d.good) :
    ‖w.A t - base ((w.A t (0,1)).1)‖ ≤ bound d * tiny b (i+1) := by
  have h : 2*(d.upper+2)*tiny b (i+1) ≤ bound d * tiny b (i+1) :=
    mul_le_mul_of_nonneg_right (by unfold bound; linarith only [hd.2.2.2.2])
      (tiny_nonneg _ _)
  apply le_trans _ h
  rw [mul_assoc]
  rcases le_total (TimeChange.clock (T b) (y.speed α i) t)
    (-FirstScale.duration c₀ w.f (L b (i+1))) with hs|hs
  · have hp := (hw.2.start t ht hs).mono ((q_cost hb (i+1)).trans
      (le_mul_of_one_le_left (tiny_nonneg _ _) (show 1 ≤ d.upper+2 by linarith only [hd.2.1])))
    apply defect
    · have := hp.a
      change |(w.A t (1,0)).1 - d.shear*0| ≤ _ at this
      simpa only [mul_zero,sub_zero] using this
    · have := hp.c
      change |(w.A t (1,0)).2 - 0| ≤ _ at this
      simpa only [sub_zero] using this
    · have := hp.d
      change |(w.A t (0,1)).2 - 0| ≤ _ at this
      simpa only [sub_zero] using this
  · have hchange := StretchClock.global_change y.F (T_pos b).le (H_pos b (i+1)) ha
    have hu : TimeChange.clock (T b) (y.speed α i) t ≤ 0 :=
      (hchange.strict.monotoneOn ht (right_mem_Icc.mpr hchange.start) ht.2).trans_eq
        (TimeChange.clock_final _ _)
    have he := hw.2.late_entries hd.1 hd.2.1 (hd.2.2.1.trans_le hw.1.1)
      (one_lt_L (by linarith : 0 < b) _).le ht ⟨hs,hu⟩
    exact defect he.a he.c he.d

def Increments (b α a D : ℝ) (n : ℕ) (y : ℕ → Stage b) (t : ℝ) : Prop :=
  ∀ i < n, 0 ≤ (y i).speed α i t ∧
    a * (y i).speed α i t ≤ curl ((y (i+1)).M t - (y i).M t) + 2*tiny b (i+1) ∧
    ‖(y (i+1)).M t - (y i).M t‖ ≤ 4*D * (y i).speed α i t + tiny b (i+1) ∧
    ∀ f, dot f f = 1 → ‖residual f ((y (i+1)).M t - (y i).M t)‖ ≤
      5*tiny b (i+1) + (4*D*‖(y i).F.e t-f‖ + 20*D*tiny b (i+1)) * (y i).speed α i t

theorem increments (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (ha : 0 < α) (hu : α < 2) (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ {X : Type} [TopologicalSpace X] {E : Type}
      {init : (X → Wave) → E → Prop}
      {step : ℕ → (X → Stage b) → (X → Wave) → E → Prop}
      {n : ℕ} {o : ℕ → Output X E b},
      chain init step d α c C τ c₀ n o → ∀ x : X, ∀ t ∈ Icc 0 (T b),
      Increments b α (d.lower/2/2) (bound d) n (fun i => (o i).y x) t := by
  filter_upwards [eventually_ge_atTop 8,uniform_small (half_pos hd.1) (bound d),
    Axis.vertical_eventually hd hc hC ha hu hτ hτ' hc₀ hc₀' zero_lt_one]
    with b hb he haxis X inst E init step n o ho x t ht i hi
  obtain ⟨_,_,hw,F,hF⟩ := ho.2.2.1 i hi
  obtain ⟨_,hl,hm⟩ := haxis ho x (i+1) hi t ht
  have he' := ((o i).y x).F.unit t ht
  have hν : 0 < ((o i).y x).speed α i t := TimeChange.speed_pos α (H_pos _ _)
    (((o i).y x).F.positive _ (right_mem_Icc.mpr (T_pos b).le)) (((o i).y x).F.positive _ ht)
  have hU : (((o (i+1)).wave x).A t (0,1)).1 ≤ bound d := by
    exact (le_abs_self _).trans ((upper_entry_bound _).trans hm)
  have hR : ‖((o (i+1)).wave x).R t‖ ≤ tiny b (i+1) := by
    have h := ((hw x).2.perturb t ht).opNorm
    linarith only [h,(he (i+1)).2]
  have hs := triangle he' hν.le (half_pos hd.1) hl hU
    (wave_defect (hw x) ht ha hb hd) hR (he (i+1)).1
  have hstep : ((o (i+1)).y x).M t - ((o i).y x).M t =
      ((o i).y x).speed α i t • rot (((o i).y x).F.e t) (((o (i+1)).wave x).A t)
      + ((o (i+1)).wave x).R t := by
    rw [hF]
    change ((o i).y x).M t + ((o i).y x).speed α i t •
      rot (((o i).y x).F.e t) (((o (i+1)).wave x).A t)
      + ((o (i+1)).wave x).R t - ((o i).y x).M t = _
    abel
  dsimp only
  rw [hstep]
  refine ⟨hν.le,hs.1,?_,hs.2⟩
  refine (norm_add_le _ _).trans (add_le_add ?_ hR)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hν,mul_comm (4*bound d)]
  exact mul_le_mul_of_nonneg_left ((rot_norm he' _).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))) hν.le

end GsqgSingular.Causal.Observed.Shear
