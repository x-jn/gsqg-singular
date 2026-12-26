/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedAxis
public import GsqgSingular.FrameFamilies

@[expose] public section

/-!
# Summing all rotations

The scales are independent of the terminal strip. The vertical component
bound, including its threshold, therefore holds uniformly over all trials.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Axis

open MovingFrame Scales FrameChain

variable {α b c C τ c₀ ε K : ℝ} {n i : ℕ} {d : WaveBounds}

theorem Trans.next
    (h : Trans α τ c₀ d.shear d.lower d.upper d.lo d.hi c C K (Ladder.L (L b 0) i))
    (h₁ : 1 ≤ L b 0) (h₈ : 8 ≤ Real.log (L b 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    {y : Stage b} (hy : y.admissible c C τ i)
    {w : Wave} (hw : w.next d α τ c₀ i y) (G : Frame (T b) (w.coeff α i y))
    {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    Control d.lower d.upper d.shear K (L b (i+1)) w.A y.F.e G.e t := by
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
         ∀ G' : Frame (T b) (EarlyStretch.update y.F ν w.A w.R), ∀ s ∈ Icc 0 (T b),
          Control d.lower d.upper d.shear K L w.A y.F.e G'.e s at hstep
  dsimp only at hstep
  rw [(ladder b (i+1)).1,(ladder b (i+1)).2.1,(ladder b (i+1)).2.2] at hstep
  exact hstep hw.2 G _ ht

theorem Control.mono {l u β L t : ℝ} {A : ℝ → Mat} {x y : ℝ → Point} {K' : ℝ}
    (h : Control l u β K L A x y t) (hk : K ≤ K') : Control l u β K' L A x y t :=
  ⟨h.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (by norm_num)) (by positivity))),h.2⟩

def Laws (α b c C τ c₀ K : ℝ) (d : WaveBounds) : Prop :=
  (∀ (w : Wave), w.first d b τ → ∀ G : Frame (T b) (w.A + w.R), ∀ t ∈ Icc 0 (T b),
      Control d.lower d.upper d.shear K (L b 0) w.A (fun _ => (1,0)) G.e t) ∧
  (∀ i, Trans α τ c₀ d.shear d.lower d.upper d.lo d.hi c C K (Ladder.L (L b 0) i))

theorem laws_eventually (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (ha : 0 < α) (hu : α < 2) (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℝ in atTop, Laws α b c C τ c₀ K d := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hd
  obtain ⟨K₀,hK₀,hs⟩ := seed h₁ h₂ h₃ h₄ h₅
  obtain ⟨K₁,_,ht⟩ := later h₁ h₂ h₃ h₄ h₅ hc hC ha hu hτ hτ' hc₀ hc₀'
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using Real.tendsto_exp_atTop
  refine ⟨max K₀ K₁,hK₀.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hL.eventually hs,hL.eventually (Ladder.all_strips ht)] with b hs ht
  constructor
  · exact fun w hw G t h => (hs w.f τ hw.1 w.A w.R hw.2 G t h).mono (le_max_left _ _)
  intro i f hf T P p hP hq hT hτ hp M F b' old A R ν d' G t he
  exact (ht i f hf T P p hP hq hT hτ hp F b' old A R d' G t he).mono (le_max_right _ _)

theorem loss_step (h₈ : 8 ≤ Real.log (L b 0)) (i : ℕ) :
    2*((L b (i+1))⁻¹)^10 ≤ ((L b i)⁻¹)^10 := by
  have hh := Ladder.loss_step h₈ (L_pos b 0) i
  simpa only [Ladder.loss,one_div,inv_pow,(ladder b i).1,(ladder b (i+1)).1] using hh

variable {X : Type*} [TopologicalSpace X] {E : Type*}
  {init : (X → Wave) → E → Prop}
  {step : ℕ → (X → Stage b) → (X → Wave) → E → Prop}
  {o : ℕ → Output X E b}

theorem uniform (hk : 0 < K) (h₁ : 1 ≤ L b 0) (h₈ : 8 ≤ Real.log (L b 0))
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hl : Laws α b c C τ c₀ K d) (h : chain init step d α c C τ c₀ n o)
    (x : X) (hi : i ≤ n) {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    |(((o i).y x).F.e t).2| + 2*K*((L b i)⁻¹)^10 ≤ 4*K*((L b 0)⁻¹)^10 ∧
    d.lower/2 ≤ (((o i).wave x).A t (0,1)).1 ∧ ‖((o i).wave x).A t‖ ≤
      2*(d.upper+2+d.shear) := by
  induction i with
  | zero =>
    obtain ⟨F,hF⟩ := h.1.2.2.2
    have he := hl.1 _ (h.1.2.2.1 x) (F x) t ht
    rw [hF]
    refine ⟨?_,he.2⟩
    have h₀ := he.1
    simp only [abs_zero,zero_add] at h₀
    change |((F x).e t).2| + _ ≤ _
    linarith only [h₀]
  | succ i ih =>
    obtain ⟨_,_,hw,F,hF⟩ := h.2.2.1 i hi
    have he := (hl.2 i).next h₁ h₈ hτ hτ' ((h.2.1 i (Nat.le_of_succ_le hi)).2 x)
      (hw x) (F x) ht
    rw [hF]
    refine ⟨?_,he.2⟩
    change |((F x).e t).2| + _ ≤ _
    linarith only [he.1,(ih (Nat.le_of_succ_le hi)).1,
      mul_le_mul_of_nonneg_left (loss_step h₈ i) hk.le]

theorem vertical_eventually (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (ha : 0 < α) (hu : α < 2) (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) (he : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ {X : Type} [TopologicalSpace X] {E : Type}
      {init : (X → Wave) → E → Prop}
      {step : ℕ → (X → Stage b) → (X → Wave) → E → Prop}
      {n : ℕ} {o : ℕ → Output X E b},
      chain init step d α c C τ c₀ n o → ∀ x : X, ∀ i ≤ n, ∀ t ∈ Icc 0 (T b),
      |(((o i).y x).F.e t).2| ≤ ε ∧
      d.lower/2 ≤ (((o i).wave x).A t (0,1)).1 ∧ ‖((o i).wave x).A t‖ ≤
        2*(d.upper+2+d.shear) := by
  obtain ⟨K,hK,hl⟩ := laws_eventually hd hc hC ha hu hτ hτ' hc₀ hc₀'
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using Real.tendsto_exp_atTop
  have hlim : Tendsto (fun b => 4*K*((L b 0)⁻¹)^10) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 4*K)).mul
      ((tendsto_inv_atTop_zero.comp hL).pow 10)
  have hτ₁ : τ ≤ 1 := hτ'.trans ((min_le_left _ _).trans (by norm_num))
  filter_upwards [hl, hlim.eventually (gt_mem_nhds he),hL.eventually_ge_atTop 1,
    eventually_ge_atTop 8] with b hl hb h₁ h₈ X inst E init step n o h x i hi t ht
  have h₈' : 8 ≤ Real.log (L b 0) := by rw [L_zero,Real.log_exp]; exact h₈
  obtain ⟨hs,hw⟩ := uniform hK h₁ h₈' hτ.le hτ₁ hl h x hi ht
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans (hs.trans hb.le),hw⟩

end GsqgSingular.Causal.Observed.Axis
