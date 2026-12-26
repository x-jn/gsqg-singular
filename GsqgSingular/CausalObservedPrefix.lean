/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedRecovery
public import GsqgSingular.CausalObservedBudget
public import GsqgSingular.CausalObservedSquare
public import GsqgSingular.CausalObservedRates
public import GsqgSingular.CausalObservedJets

@[expose] public section

/-!
# Physical bootstrap hypotheses imply recovery of the measured matrices

The comparison is made on the lift at the physical width. The
normalization of its L² integral includes the area factor. The only
profile used in the localized prediction is the model field.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.Causal.Observed
open FiniteHistory PV PV.Convolution MovingFrame Scales FrameChain Schauder
open LayerScale (width Lengths Growth)

variable {α b c C τ c₀ A m β S first : ℝ} {i n : ℕ} {d : WaveBounds}

/-- The comparison requirements for one later strip at a single time.
The final identity concerns only the supplied model matrix and field. -/
def Compares (α b m A δ : ℝ) (i : ℕ) (q : Field) (a : ℝ) (G : MovingFrame.Mat) : Prop :=
  ∃ (f : Field) (O : Point →L[ℝ] Point),
    (∀ y, radius (O y) = radius y) ∧ Differentiable ℝ f ∧
    (∀ y, f y ∈ Icc 0 1) ∧ (∀ y, radius y ≤ δ/2 → f y = 1) ∧
    (∀ y, δ * ‖fderiv ℝ f y‖ ≤ A) ∧
    (∫ y in core (comparison α b i * δ), (q y - f y)^2) ≤ (δ * accuracy m b i)^2 ∧
    G = a • fderiv ℝ (squareVelocity α (δ * cutoff α b i) O f) 0

theorem increment_size (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) :
    ∀ᶠ b : ℝ in atTop, ∀ {δ a A : ℝ} {q : Field} {G : MovingFrame.Mat} {i : ℕ},
      0 < δ → |a| * δ^(-α) ≤ 4 * H b (i+1) →
      SmoothPeriodic q → (∀ y, q y ∈ Icc 0 1) → (∀ y, radius y ≤ δ/2 → q y = 1) →
      Compares α b m A δ i q a G →
      ‖a • fderiv ℝ (Synthesis.velocity α q) 0 - G‖ ≤ tolerance b (i+1) := by
  obtain ⟨K,hK,hg⟩ := profile_gain ha hu
  filter_upwards [projection_budget ha hu hm hK] with b hb
  intro δ a A q G i hδ hrate hq hqb hqz he
  obtain ⟨f,O,hO,hf,hfb,hfz,_,he,rfl⟩ := he
  have hU := comparison_pos α b i
  have hε := accuracy_pos m b i
  have h := hg hδ hU (comparison_le ha hu b i) hε.le hO hq hf.continuous hqb hfb hqz hfz he
  have hs (V W : MovingFrame.Mat) : a • V - a • W = a • (V-W) := (_root_.smul_sub a V W).symm
  rw [hs,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (le_trans ?_ (hb i))
  rw [mul_left_comm, mul_comm (4 * H b (i+1))]
  exact mul_le_mul_of_nonneg_left hrate (by positivity)

theorem graded_comparison (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m)
    (hβ : 0 ≤ β) (hA : 1 ≤ A) :
    ∀ᶠ b : ℝ in atTop, ∀ {δ a : ℝ} {q : Field} {G : MovingFrame.Mat} {i : ℕ},
      0 < δ → ContDiff ℝ ∞ q → GlobalEnergy.SupBound δ 4 q (Q b (i+1) ^ β) →
      Compares α b m A δ i q a G →
      ∀ y, δ * ‖fderiv ℝ q y‖ ≤ (3*A+5)*(1 + radius y / δ) := by
  filter_upwards [interpolation_budget ha hu hm β] with b hb
  intro δ a q G i hδ hq hj he
  obtain ⟨f,_,_,hf,_,_,hgrad,he,_⟩ := he
  exact graded_of_local_l2 hδ hA hβ (hb i).1 (accuracy_pos m b i).le (hb i).2
    hq hf hj hgrad he

/-- The conclusion is simultaneous at every level. There is no condition
on the observation, the error, or even the transport speed after S. -/
theorem recover_prefix (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) (hβ : 0 ≤ β) (hA : 1 ≤ A)
    (d : WaveBounds) (C P c₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℝ in atTop,
      ∀ {W : ℕ → Window} {lo hi : ℕ → ℝ} {E : Type*}
        {init : (Trials W lo hi → Wave) → E → Prop}
        {step : ℕ → (Trials W lo hi → Stage b) → (Trials W lo hi → Wave) → E → Prop}
        {c first τ S : ℝ} {n : ℕ} (B : ℝ) (x : Trials W lo hi)
        (o : ℕ → Output (Trials W lo hi) E b),
      d.good → 0 ≤ τ → τ ≤ 1 → 0 < c₀ → laws d α b c C τ c₀ →
      L b 0 ^ (-P) ≤ first → S ∈ Icc 0 (T b) → chain init step d α c C τ c₀ n o →
      let g := lengths fun i => (o i).y x
      let q := strip ha hu.le B (T_pos b) n x
      let M := matrix ha hu.le B (T_pos b) n x
      let δ := width b first g
      (∀ i ≤ n, amplitude x i = LayerScale.amplitude α b first g i) →
      Recovers (T b) (firstStart b τ) (tolerance b 0) (L b 0)
        (M 0) ((o 0).wave x).A ((o 0).wave x).R →
      (∀ i < n, Recovers (T b) (startTime b τ (i+1)) (tolerance b (i+1)) (rate b (i+1))
        (M (i+1)) (PredictionRate.predicted ((o i).y x).F
          (((o i).y x).speed α i) ((o (i+1)).wave x).A) ((o (i+1)).wave x).R) →
      EqOn ((o 0).wave x).A (M 0) (Icc 0 S) →
      (∀ t ∈ Icc 0 S, ∀ y, first * ‖fderiv ℝ (q 0 t) y‖ ≤ A) →
      (∀ i ≤ n, ∀ t ∈ Icc 0 S, ∀ y, radius y ≤ δ i t / 2 → q i t y = 1) →
      (∀ i < n, ∀ t ∈ Icc 0 S, GlobalEnergy.SupBound (δ (i+1) t) 4
        (q (i+1) t) (Q b (i+1)^β)) →
      (∀ i < n, ∀ t ∈ Icc 0 S, Compares α b m A (δ (i+1) t) i (q (i+1) t)
        (amplitude x (i+1)) (increment α i ((o i).y x) ((o (i+1)).wave x) t)) →
      ∀ i ≤ n, EqOn ((o i).y x).M (M i) (Icc 0 S) ∧
        FirstStretch.Regular (M i) (Icc 0 S) (K * H b i ^ 2) := by
  have hA' : 1 ≤ 3*A+5 := by linarith only [hA]
  obtain ⟨K,hK,htime⟩ := observed_time ha hu hA'
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop 40, Real.tendsto_exp_atTop.eventually_ge_atTop
    (K + PredictionRate.bound d.upper), htime (budget d c₀ C) P β hβ,
    increment_size ha hu hm, graded_comparison ha hu hm hβ hA] with b hb hL ht hsize hgrad
  intro W lo hi E init step c first τ S n B x o hd hτ hτ' h₀ hl hfirst hS ho
    g q M δ he hr₀ hr hseed hf hp hj hc
  have hpos := (Real.rpow_pos_of_pos (L_pos _ _) _).trans_le hfirst
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hS.2
  have hg : Growth b c (budget d c₀ C) n g := ho.growth_at hl x
  have hδ (i) (hi : i ≤ n) (t) (ht : t ∈ Icc 0 S) : 0 < δ i t := hg.width hpos hi (hsub ht)
  have hreg (i) (t) (ht : t ∈ Icc 0 S) : SmoothPeriodic (q i t) :=
    strip_regular ha hu.le B (T_pos b) n x i (hsub ht)
  have hlocal (i) (hi : i ≤ n) (t) (ht : t ∈ Icc 0 S) (z : Point) :
      δ i t * ‖fderiv ℝ (q i t) z‖ ≤ (3*A+5) * (1 + radius z / δ i t) := by
    cases i with
    | zero =>
      have hh := div_nonneg (radius_nonneg z) (hδ 0 hi t ht).le
      exact (hf t ht z).trans ((by linarith only [hA] : A ≤ 3*A+5).trans
        (le_mul_of_one_le_right (zero_le_one.trans hA') (by linarith only [hh])))
    | succ i =>
      exact hgrad (hδ _ hi t ht) (hreg _ t ht).1 (hj i hi t ht) (hc i hi t ht) z
  have hglobal (i) (hi : i < n) (t) (ht : t ∈ Icc 0 S) (z : Point) :
      δ (i+1) t * ‖fderiv ℝ (q (i+1) t) z‖ ≤ globalBound b β (i+1) :=
    derivative_of_jets (hδ _ hi t ht) (Real.rpow_nonneg (Q_pos _ _).le _) (hj i hi t ht) z
  have htime' (i) (hi : i ≤ n) : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ‖M i t - M i s‖ ≤ K * H b i ^ 2 * |t-s| :=
    ht B x hfirst hg hi hS.2 he (fun j hj => hp j (hj.trans hi))
      (fun j hj => hlocal j (hj.trans hi)) hglobal
  have hsize' (i) (hi : i < n) (t) (ht : t ∈ Icc 0 S) :
      ‖amplitude x (i+1) • fderiv ℝ (Synthesis.velocity α (q (i+1) t)) 0 -
        increment α i ((o i).y x) ((o (i+1)).wave x) t‖ ≤ tolerance b (i+1) := by
    have hrate : |amplitude x (i+1)| * δ (i+1) t ^ (-α) ≤ 4 * H b (i+1) := by
      rw [he _ hi]
      exact amplitude_rate (zero_lt_one.trans ha) hu.le hpos hg hi (hsub ht)
    exact hsize (hδ _ hi t ht) hrate (hreg _ t ht)
      (strip_value ha hu.le B (T_pos b) n x _ (hsub ht)) (hp _ hi t ht) (hc i hi t ht)
  rw [← L_zero b] at hL
  have hrecover := recover_chain ha hu.le B x x hb hd hτ hτ' h₀ hl hS hL ho
    hr₀ hr hseed hsize' (fun i hi => htime' _ hi)
  intro i hi
  exact ⟨hrecover i hi, FirstStretch.Regular.of_bound
    (mul_nonneg hK.le (sq_nonneg _)) (fun t ht s hs => htime' i hi s hs t ht)⟩

end GsqgSingular.Causal.Observed
