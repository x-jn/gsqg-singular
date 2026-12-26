/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedTurn
public import GsqgSingular.FrameFamilies

@[expose] public section

/-!
# A uniform sharp rotation bound

The scales are independent of the terminal strip. The vertical component
bound, including its threshold, therefore holds uniformly over all trials.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open MovingFrame Scales FrameChain

variable {α b c C τ c₀ κ K : ℝ} {n i : ℕ} {d : WaveBounds}

theorem Trans.next
    (h : Trans α τ c₀ d.shear d.lower d.upper d.lo d.hi c C K κ (Ladder.L (L b 0) i))
    (h₁ : 1 ≤ L b 0) (h₈ : 8 ≤ Real.log (L b 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    {y : Stage b} (hy : y.admissible c C τ i)
    {w : Wave} (hw : w.next d α τ c₀ i y) (G : Frame (T b) (w.coeff α i y))
    : Bounds K κ (T b) (L b (i+1)) y.F.e G.e ∧
      ∀ t ∈ Icc 0 (T b), 2 * FirstScale.duration c₀ w.f (L b (i+1)) / H b (i+1) ≤ T b-t →
        ‖G.e t-y.F.e t‖ ≤ 8*((Q b (i+1))⁻¹)^480 ∧
        |Real.log (G.g t)-Real.log (y.F.g t)| ≤ ((L b (i+1))⁻¹)^39 := by
  obtain ⟨hP,_,hq,hT⟩ := Ladder.interface_bounds h₁ i
  obtain ⟨hw₁,ht₁⟩ := Ladder.window_le_final h₈ (L_pos b 0) hτ hτ' i
  have ho : LaterStretch.Member c C τ (Ladder.L (L b 0) i) (Ladder.H (L b 0) i)
      (Ladder.p (L b 0) i) y.F y.ref := by
    rw [(ladder b i).1,(ladder b i).2.2]
    exact hy
  have hstep := h w.f hw.1 (T b) _ _ hP hq hT (hw₁.trans ht₁)
    (Ladder.p_bound h₈ (L_pos b 0) i) y.F y.ref ho w.A w.R
  change let L := Ladder.L (Scales.L b 0) (i+1)
         let H := Ladder.H (Scales.L b 0) (i+1)
         let ν := TimeChange.speed α H (T b) y.F.g
         LaterStretch.Input (T b) (Ladder.Q (Scales.L b 0) (i+1)) L
           (FirstScale.duration c₀ w.f L) d.shear d.lower d.upper w.f τ H ν w.A w.R →
         ∀ G' : Frame (T b) (EarlyStretch.update y.F ν w.A w.R),
          Bounds K κ (T b) L y.F.e G'.e ∧
          ∀ t ∈ Icc 0 (T b), 2 * FirstScale.duration c₀ w.f L / H ≤ T b-t →
            ‖G'.e t-y.F.e t‖ ≤ 8*((Ladder.Q (Scales.L b 0) (i+1))⁻¹)^480 ∧
            |Real.log (G'.g t)-Real.log (y.F.g t)| ≤ (L⁻¹)^39 at hstep
  dsimp only at hstep
  rw [(ladder b (i+1)).1,(ladder b (i+1)).2.1,(ladder b (i+1)).2.2] at hstep
  exact hstep hw.2 G

theorem Bounds.mono {K' κ' T L : ℝ} {x y : ℝ → Point} (h : Bounds K κ T L x y)
    (h₁ : K ≤ K') (h₂ : κ' ≤ κ) (hL : 0 < L) : Bounds K' κ' T L x y :=
  ⟨fun t ht => (h.1 t ht).trans (mul_le_mul_of_nonneg_right h₁ (by positivity)),
    (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans h.2⟩

def Steps (b K κ : ℝ) (n : ℕ) (y : ℕ → Stage b) : Prop :=
  Bounds K κ (T b) (L b 0) (fun _ => (1,0)) (y 0).F.e ∧
  ∀ i < n, Bounds K κ (T b) (L b (i+1)) (y i).F.e (y (i+1)).F.e ∧
    ∀ t ∈ Icc 0 (T b), L b (i+1)^42 / H b (i+1) ≤ T b-t →
      ‖(y (i+1)).F.e t - (y i).F.e t‖ ≤ 8*((Q b (i+1))⁻¹)^480 ∧
      |Real.log ((y (i+1)).F.g t)-Real.log ((y i).F.g t)| ≤ ((L b (i+1))⁻¹)^39

theorem steps (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (ha : 0 < α) (hu : α < 2) (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧
      ∀ᶠ b : ℝ in atTop, ∀ {X : Type} [TopologicalSpace X] {E : Type}
      {init : (X → Wave) → E → Prop}
      {step : ℕ → (X → Stage b) → (X → Wave) → E → Prop}
      {n : ℕ} {o : ℕ → Output X E b},
      chain init step d α c C τ c₀ n o → ∀ x : X, Steps b K κ n (fun i => (o i).y x) := by
  have hd' := hd
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hd
  obtain ⟨K₀,k₀,hK₀,hk₀,hs⟩ := seed h₁ h₂ h₃ h₄
  obtain ⟨K₁,k₁,_,hk₁,ht⟩ := later h₁ h₂ h₃ h₄ h₅ hc hC ha hu hτ hτ' hc₀ hc₀'
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using Real.tendsto_exp_atTop
  refine ⟨max K₀ K₁,min k₀ k₁,hK₀.trans_le (le_max_left _ _),lt_min hk₀ hk₁,?_⟩
  have hτ₁ : τ ≤ 1 := hτ'.trans ((min_le_left _ _).trans (by norm_num))
  filter_upwards [hL.eventually hs,hL.eventually (Ladder.all_strips ht),hL.eventually_ge_atTop 1,
    eventually_ge_atTop 8,hL.eventually_ge_atTop (budget d c₀ C)]
    with b hs ht hb h₈ hcost X inst E init step n o ho x
  have h₈' : 8 ≤ Real.log (L b 0) := by rw [L_zero,Real.log_exp]; exact h₈
  constructor
  · obtain ⟨F,hF⟩ := ho.1.2.2.2
    have hw := ho.1.2.2.1 x
    have hh := hs _ _ hw.1 _ _ hw.2 (F x)
    dsimp only
    rw [hF]
    exact hh.mono (le_max_left _ _) (min_le_left _ _) (L_pos _ _)
  intro i hi
  obtain ⟨_,_,hw,F,hF⟩ := ho.2.2.1 i hi
  have he := (ht i).next hb h₈' hτ.le hτ₁ ((ho.2.1 i hi.le).2 x) (hw x) (F x)
  dsimp only
  rw [hF]
  refine ⟨he.1.mono (le_max_right _ _) (min_le_right _ _) (L_pos _ _),?_⟩
  intro t htime hearly
  apply he.2 t htime
  have hcost' := hcost.trans (Ladder.initial_le_L hb (i+1))
  rw [(ladder b (i+1)).1] at hcost'
  have hL' := L_pos b (i+1)
  have hH := H_pos b (i+1)
  exact (Wave.elapsed (b := b) (i := i+1) (C := C) hd' hc₀ (hw x).1).trans
    ((mul_le_mul_of_nonneg_right hcost' (show 0 ≤ L b (i+1)^41/H b (i+1) by positivity)).trans
      (le_trans (by rw [← mul_div_assoc,← pow_succ'] : L b (i+1)*(L b (i+1)^41/H b (i+1)) ≤
        L b (i+1)^42 / H b (i+1)) hearly))

/-- The angular scale. -/
def size (b : ℝ) (i : ℕ) := ((L b i)⁻¹)^39

theorem size_pos (b : ℝ) (i : ℕ) : 0 < size b i :=
  pow_pos (inv_pos.mpr (L_pos _ _)) _

theorem size_half (hb : 8 ≤ b) (i : ℕ) : 2*size b (i+1) ≤ size b i := by
  have h₈ : 8 ≤ Real.log (L b 0) := by rw [L_zero,Real.log_exp]; exact hb
  have hd := Ladder.L_double h₈ (L_pos b 0) i
  rw [(ladder b i).1,(ladder b (i+1)).1] at hd
  have h₁ := L_pos b i
  have h₂ := L_pos b (i+1)
  unfold size
  rw [inv_pow,inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hd 39)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

variable {y : ℕ → Stage b} {t s : ℝ} {j : ℕ}

theorem Steps.tail (h : Steps b K κ n y) (hK : 0 < K) (hb : 8 ≤ b)
    (hi : i ≤ j) (hj : j ≤ n) (ht : t ∈ Icc 0 (T b)) :
    ‖(y j).F.e t - (y i).F.e t‖ ≤ 2*K*size b (i+1) := by
  suffices hs : ‖(y j).F.e t - (y i).F.e t‖ + 2*K*size b (j+1) ≤ 2*K*size b (i+1) from
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (size_pos _ _).le)).trans hs
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hh : ‖(y (j+1)).F.e t - (y j).F.e t‖ ≤ K*size b (j+1) := (h.2 _ hj).1.1 t ht
    have hdist := dist_triangle ((y (j+1)).F.e t)
      ((y j).F.e t) ((y i).F.e t)
    simp only [dist_eq_norm] at hdist
    linarith only [hdist,hh,ih (Nat.le_of_succ_le hj),
      mul_le_mul_of_nonneg_left (size_half hb (j+1)) hK.le]

theorem speed (h : (y i).admissible c C τ i)
    (ht : t ∈ Icc 0 (T b)) (hs : s ∈ Icc 0 (T b)) :
    ‖(y i).F.e t - (y i).F.e s‖ ≤ 2*(C*H b i)*|t-s| := by
  rw [← Real.norm_eq_abs]
  apply (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (y i).F.de u hu) _ hs ht
  intro u hu
  rw [norm_smul,Real.norm_eq_abs,FirstStretch.J_norm]
  have h₁ := FirstStretch.unit_norm ((y i).F.unit _ hu)
  have h₂ := h.size u hu
  refine (mul_le_of_le_one_right (abs_nonneg _) h₁).trans ?_
  refine (FirstStretch.dot_matrix _ _ _).trans ?_
  rw [FirstStretch.J_norm]
  exact (mul_le_of_le_one_right (by positivity) h₁).trans
    ((mul_le_of_le_one_right (by positivity) h₁).trans
      (mul_le_mul_of_nonneg_left h₂ (by norm_num)))

theorem Steps.drift (h : Steps b K κ n y) (hK : 0 < K) (hb : 8 ≤ b)
    (hi : i ≤ n) (hm : (y i).admissible c C τ i)
    (ht : t ∈ Icc 0 (T b)) (hs : s ∈ Icc 0 (T b)) :
    ‖(y n).F.e t - (y n).F.e s‖ ≤ 4*K*size b (i+1) + 2*(C*H b i)*|t-s| := by
  have h₁ := dist_triangle ((y n).F.e t) ((y i).F.e t) ((y n).F.e s)
  have h₂ := dist_triangle ((y i).F.e t) ((y i).F.e s) ((y n).F.e s)
  rw [dist_comm ((y i).F.e s) ((y n).F.e s)] at h₂
  simp only [dist_eq_norm] at h₁ h₂
  linarith only [h₁,h₂,h.tail hK hb hi le_rfl ht,h.tail hK hb hi le_rfl hs,speed hm ht hs]

theorem small_ratio (K : ℝ) (hk : 0 < κ) :
    ∀ᶠ b : ℝ in atTop, ∀ i, 2*K*size b (i+1) ≤ κ/2*size b i := by
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using Real.tendsto_exp_atTop
  have hr : Tendsto (fun x : ℝ => x^(1/4:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [hL.eventually (Ladder.all_strips
    (hr.eventually_ge_atTop (max 1 (4*K/κ))))] with b hb i
  have hh := hb i
  rw [(ladder b i).1] at hh
  have h₁ := (le_max_left _ _).trans hh
  have h₂ := (le_max_right _ _).trans hh
  have hL := L_pos b i
  have h₃ := h₂.trans (le_self_pow₀ h₁ (show (39:ℕ) ≠ 0 by norm_num))
  have h₄ : 2*K ≤ κ/2 * (L b i ^ (1/4:ℝ))^39 := by
    linarith only [(div_le_iff₀ hk).mp h₃]
  unfold size
  rw [L_succ,show (5/4:ℝ) = 1/4+1 by norm_num, Real.rpow_add_one hL.ne',
    inv_pow,inv_pow,mul_pow,← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc (κ/2)]
  exact mul_le_mul_of_nonneg_right h₄ (by positivity)

theorem Steps.terminal_turn (h : Steps b K κ n y) (hK : 0 < K) (hb : 8 ≤ b)
    (hs : ∀ i, 2*K*size b (i+1) ≤ κ/2*size b i) (hi : i < n) :
    κ/2 * size b (i+1) ≤ ‖(y n).F.e (T b) - (y i).F.e (T b)‖ := by
  have hturn : κ * size b (i+1) ≤ ‖(y (i+1)).F.e (T b) - (y i).F.e (T b)‖ :=
    (h.2 i hi).1.2
  have h₁ := dist_triangle ((y (i+1)).F.e (T b)) ((y n).F.e (T b)) ((y i).F.e (T b))
  rw [dist_comm ((y (i+1)).F.e (T b)) ((y n).F.e (T b))] at h₁
  simp only [dist_eq_norm] at h₁
  linarith only [hturn,h₁,h.tail hK hb hi le_rfl (right_mem_Icc.mpr (T_pos b).le),hs (i+1)]

end GsqgSingular.Causal.Observed.Turn
