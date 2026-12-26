/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedWave
public import GsqgSingular.FrameFamilies

@[expose] public section

/-!
# Prefix recovery for a finite chain

The size test is entirely local to the child. The old matrix drops out
only after the preceding application of causality. The time test uses the
actual derivative bound on the prediction from the stretch transition.
-/

noncomputable section
open Set
namespace GsqgSingular.Causal.Observed
open FiniteHistory Schauder MovingFrame Scales FrameChain

variable {α b c C τ c₀ K S : ℝ} {i n : ℕ} {d : WaveBounds}
  {W : ℕ → Window} {lo hi : ℕ → ℝ}

def increment (α : ℝ) (i : ℕ) (y : Stage b) (w : Wave) (t : ℝ) : MovingFrame.Mat :=
  y.speed α i t • (rotation (y.F.e t)).comp ((w.A t).comp (transpose (y.F.e t)))

theorem recover_step (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (x : Trials W lo hi)
    (hb : 40 ≤ b) (hd : d.good) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀)
    (hl : laws d α b c C τ c₀) (hS : S ∈ Icc 0 (T b))
    (hK : K + PredictionRate.bound d.upper ≤ L b (i+1))
    {y : Stage b} (hy : y.admissible c C τ i) {w : Wave} (hw : w.next d α τ c₀ i y)
    (hr : Recovers (T b) (startTime b τ (i+1)) (tolerance b (i+1)) (rate b (i+1))
      (matrix ha hu B (T_pos b) n x (i+1))
      (PredictionRate.predicted y.F (y.speed α i) w.A) w.R)
    (hold : EqOn y.M (matrix ha hu B (T_pos b) n x i) (Icc 0 S))
    (hsize : ∀ t ∈ Icc 0 S, ‖amplitude x (i+1) •
      fderiv ℝ (Synthesis.velocity α (strip ha hu B (T_pos b) n x (i+1) t)) 0 -
        increment α i y w t‖ ≤ tolerance b (i+1))
    (htime : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ‖matrix ha hu B (T_pos b) n x (i+1) t - matrix ha hu B (T_pos b) n x (i+1) s‖ ≤
        K * H b (i+1)^2 * |t-s|) :
    EqOn (w.coeff α i y) (matrix ha hu B (T_pos b) n x (i+1)) (Icc 0 S) := by
  have ha' := (startTime_mem hb ht ht' (i+1)).1
  have hs : Icc (startTime b τ (i+1)) S ⊆ Icc 0 S := Icc_subset_Icc_left ha'
  have hs' : Icc (startTime b τ (i+1)) S ⊆ LaterStretch.interval (T b) τ
      (L b (i+1)) (H b (i+1)) := Icc_subset_Icc_right hS.2
  have hh := advance hd ht ht' h₀ hl hy hw
  obtain ⟨F⟩ := hh.1
  have hpred := (hh.2 F).2.2.2
  refine hr.of_lipschitz (L₁ := K*H b (i+1)^2)
    (L₂ := PredictionRate.bound d.upper * H b (i+1)^2) hS ?_
    (fun t ht u hu => htime u (hs hu) t (hs ht)) ?_ ?_
  · intro t h
    apply EarlyStretch.box_of_norm
    rw [matrix_succ ha hu B (T_pos b) n x i (show t ∈ Icc 0 (T b) from ⟨h.1,h.2.trans hS.2⟩),
      PredictionRate.predicted,hold h,add_sub_add_left_eq_sub]
    exact hsize t h
  · intro t ht u hu
    have hL := (one_lt_L (show 0 < b by linarith only [hb]) (i+1)).le
    have hbound := PredictionRate.bound_nonneg hd.2.1.le
    refine (hpred t (hs' ht) u (hs' hu)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hL)) (inv_le_one_of_one_le₀ hL))) (abs_nonneg _)
  · rw [← add_mul,rate,mul_comm (H b (i+1)^2)]
    exact mul_le_mul_of_nonneg_right hK (sq_nonneg _)

variable {X : Type*} [TopologicalSpace X] {E : Type*}
  {init : (X → Wave) → E → Prop}
  {step : ℕ → (X → Stage b) → (X → Wave) → E → Prop}
  {o : ℕ → Output X E b}

theorem recover_chain (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (x : Trials W lo hi) (u : X)
    (hb : 40 ≤ b) (hd : d.good) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀)
    (hl : laws d α b c C τ c₀) (hS : S ∈ Icc 0 (T b))
    (hK : K + PredictionRate.bound d.upper ≤ L b 0)
    (h : chain init step d α c C τ c₀ n o)
    (hr₀ : Recovers (T b) (firstStart b τ) (tolerance b 0) (L b 0)
      (matrix ha hu B (T_pos b) n x 0) ((o 0).wave u).A ((o 0).wave u).R)
    (hr : ∀ i < n, Recovers (T b) (startTime b τ (i+1)) (tolerance b (i+1)) (rate b (i+1))
      (matrix ha hu B (T_pos b) n x (i+1))
      (PredictionRate.predicted ((o i).y u).F (((o i).y u).speed α i) ((o (i+1)).wave u).A)
        ((o (i+1)).wave u).R)
    (hfirst : EqOn ((o 0).wave u).A (matrix ha hu B (T_pos b) n x 0) (Icc 0 S))
    (hsize : ∀ i < n, ∀ t ∈ Icc 0 S, ‖amplitude x (i+1) •
      fderiv ℝ (Synthesis.velocity α (strip ha hu B (T_pos b) n x (i+1) t)) 0 -
        increment α i ((o i).y u) ((o (i+1)).wave u) t‖ ≤ tolerance b (i+1))
    (htime : ∀ i < n, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ‖matrix ha hu B (T_pos b) n x (i+1) t - matrix ha hu B (T_pos b) n x (i+1) s‖ ≤
        K * H b (i+1)^2 * |t-s|) :
    ∀ i ≤ n, EqOn ((o i).y u).M (matrix ha hu B (T_pos b) n x i) (Icc 0 S) := by
  intro i hi
  induction i with
  | zero =>
    obtain ⟨F,hF⟩ := h.1.2.2.2
    rw [hF]
    exact hr₀.of_equal hS (firstStart_mem b ht ht').1 (tolerance_pos _ _).le (L_pos _ _).le hfirst
  | succ i ih =>
    obtain ⟨_,_,hw,F,hF⟩ := h.2.2.1 i hi
    rw [hF]
    have hi' := Nat.le_of_succ_le hi
    have hL := (L_strictMono (show 0 < b by linarith only [hb])).monotone (Nat.zero_le (i+1))
    exact recover_step ha hu B x hb hd ht ht' h₀ hl hS (hK.trans hL)
      ((h.2.1 i hi').2 u) (hw u) (hr i hi) (ih hi') (hsize i hi) (htime i hi)

end GsqgSingular.Causal.Observed
