/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObserved
public import GsqgSingular.FrameGrowth
public import GsqgSingular.ScalesWindow

@[expose] public section

/-!
# Retraction of measured strip gradients into moving frames

The first frequency is a real number for each parameter. It is never
differentiated in time. For all subsequent strips the prediction already
includes the parent matrix, rotation and speed. Retraction in both cases
acts on the difference in physical coordinates.
-/

noncomputable section
open Set
namespace GsqgSingular.Causal.Observed
open MovingFrame FrameChain Scales Schauder

variable {X : Type*} [TopologicalSpace X] {S a ρ Λ s L₁ L₂ : ℝ}
  {P M R : ℝ → MovingFrame.Mat}

/-- On any prefix satisfying the actual residual bounds the corrected
matrix equals the observed one up to the last point of the prefix. -/
def Recovers (S a ρ Λ : ℝ) (M P R : ℝ → MovingFrame.Mat) : Prop :=
  ∀ s ∈ Icc 0 S, (∀ t ∈ Icc 0 s, FirstStretch.Box (M t - P t) ρ) →
    (∀ t ∈ Icc a s, ∀ u ∈ Icc a s,
      FirstStretch.Box ((M t - P t) - (M u - P u)) (Λ * |t-u|)) →
    EqOn (P + R) M (Icc 0 s)

theorem Recovers.of_equal (h : Recovers S a ρ Λ M P R) (hs : s ∈ Icc 0 S)
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (he : EqOn P M (Icc 0 s)) :
    EqOn (P + R) M (Icc 0 s) := by
  refine h s hs (fun t ht => EarlyStretch.box_of_norm ?_) ?_
  · rw [he ht, sub_self, norm_zero]
    exact hρ
  · intro t ht u hu
    apply EarlyStretch.box_of_norm
    rw [he (show t ∈ Icc 0 s from ⟨ha.trans ht.1, ht.2⟩),
      he (show u ∈ Icc 0 s from ⟨ha.trans hu.1, hu.2⟩),
      sub_self, sub_self, sub_self, norm_zero]
    exact mul_nonneg hΛ (abs_nonneg _)

theorem Recovers.of_lipschitz (h : Recovers S a ρ Λ M P R) (hs : s ∈ Icc 0 S)
    (hsize : ∀ t ∈ Icc 0 s, FirstStretch.Box (M t - P t) ρ)
    (hM : ∀ t ∈ Icc a s, ∀ u ∈ Icc a s, ‖M t - M u‖ ≤ L₁ * |t-u|)
    (hP : ∀ t ∈ Icc a s, ∀ u ∈ Icc a s, ‖P t - P u‖ ≤ L₂ * |t-u|)
    (hΛ : L₁ + L₂ ≤ Λ) : EqOn (P + R) M (Icc 0 s) := by
  refine h s hs hsize fun t ht u hu => EarlyStretch.box_of_norm ?_
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (hM t ht u hu) (hP t ht u hu)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hΛ (abs_nonneg _)

private theorem sub_trace {U V : MovingFrame.Mat} (hU : traceless U) (hV : traceless V) :
    traceless (U - V) := by
  change (U (1,0)).1 - (V (1,0)).1 + ((U (0,1)).2 - (V (0,1)).2) = 0
  unfold traceless at hU hV
  linarith only [hU, hV]

theorem projection (ha : a ∈ Icc 0 S) (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ)
    (M P : X → ℝ → MovingFrame.Mat)
    (hm : Continuous fun z : X × Time S => M z.1 z.2)
    (hp : Continuous fun z : X × Time S => P z.1 z.2)
    (tm : ∀ x t, t ∈ Icc 0 S → traceless (M x t))
    (tp : ∀ x t, t ∈ Icc 0 S → traceless (P x t)) :
    ∃ R : X → ℝ → MovingFrame.Mat, Continuous (fun z : X × Time S => R z.1 z.2) ∧
      ∀ x, ContinuousOn (R x) (Icc 0 S) ∧ (∀ t ∈ Icc 0 S, traceless (R x t)) ∧
        (∀ t ∈ Icc 0 S, FirstStretch.Box (R x t) ρ) ∧
        (∀ t ∈ Icc a S, ∀ u ∈ Icc a S, FirstStretch.Box (R x t - R x u) (Λ*|t-u|)) ∧
        Recovers S a ρ Λ (M x) (P x) (R x) := by
  obtain ⟨R, hc, hr⟩ := matrix_projection ha hρ hΛ (fun x t => M x t - P x t) (hm.sub hp)
  refine ⟨R, hc, fun x => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hr x
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  intro s hs hb hl t ht
  have he := h₅ s hs (fun u hu =>
    sub_trace (tm x u ⟨hu.1,hu.2.trans hs.2⟩) (tp x u ⟨hu.1,hu.2.trans hs.2⟩)) hb hl ht
  rw [Pi.add_apply, he]
  change P x t + (M x t - P x t) = M x t
  rw [add_comm, sub_add_cancel]

variable {b τ α c₀ : ℝ} {d : WaveBounds} {W : ℕ → Window} {lo hi : ℕ → ℝ}
  (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)

def firstStart (b τ : ℝ) : ℝ := (1-τ) * T b

def startTime (b τ : ℝ) (i : ℕ) : ℝ := T b - τ * L b i ^ 40 / H b i

def tolerance (b : ℝ) (i : ℕ) : ℝ := FirstStretch.error (L b i) / 2

def rate (b : ℝ) (i : ℕ) : ℝ := H b i ^ 2 * L b i

theorem tolerance_pos (b : ℝ) (i : ℕ) : 0 < tolerance b i := by
  unfold tolerance FirstStretch.error
  positivity

theorem rate_pos (b : ℝ) (i : ℕ) : 0 < rate b i := mul_pos (sq_pos_of_pos (H_pos b i)) (L_pos b i)

theorem firstStart_mem (b : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1) : firstStart b τ ∈ Icc 0 (T b) := by
  exact ⟨mul_nonneg (sub_nonneg.mpr ht') (T_pos b).le,
    mul_le_of_le_one_left (T_pos b).le (sub_le_self _ ht)⟩

theorem startTime_mem (hb : 40 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (i : ℕ) :
    startTime b τ i ∈ Icc 0 (T b) := by
  have hm := window_antitone (m := 40) (max_le (by linarith) hb) (Nat.zero_le i)
  have hw : ∀ j : ℕ, window b 40 j = L b j ^ 40 / H b j := by
    intro j
    rw [window, show (40 : ℝ) = ↑(40 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hw i, hw 0, H_zero, div_one] at hm
  have hh := H_pos b i
  unfold startTime
  rw [mul_div_assoc]
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (by positivity) ht').trans hm),
    sub_le_self _ (by positivity)⟩

/-- First strip. The uncorrected strip supplies its own scalar frequency
and physical matrix. The conclusion gives a full WaveFamily and the
criterion to recover the true measured matrix. -/
theorem first_wave (ht : 0 ≤ τ) (ht' : τ ≤ 1) (f : Trials W lo hi → ℝ)
    (A : Trials W lo hi → ℝ → MovingFrame.Mat)
    (hc : Continuous fun z : Trials W lo hi × Time (T b) => A z.1 z.2)
    (hA : ∀ x, (⟨f x, A x, 0⟩ : Wave).first d b τ) :
    ∃ U : Trials W lo hi → Wave, WaveFamily b U ∧ ∀ x, (U x).f = f x ∧ (U x).A = A x ∧
      (U x).first d b τ ∧ Recovers (T b) (firstStart b τ) (tolerance b 0) (L b 0)
        (matrix hα hu B (T_pos b) n x 0) (U x).A (U x).R := by
  obtain ⟨R, hR, hr⟩ := projection (firstStart_mem b ht ht') (tolerance_pos b 0).le
    (L_pos b 0).le (fun x => matrix hα hu B (T_pos b) n x 0) A
    (matrix_continuous hα hu B (T_pos b) n 0) hc
    (fun x _ h => trace hα hu B (T_pos b) n x 0 h) (fun x => (hA x).2.Btrace)
  refine ⟨fun x => ⟨f x, A x, R x⟩, ⟨hc, hR⟩, fun x => ⟨rfl, rfl, ?_, (hr x).2.2.2.2⟩⟩
  obtain ⟨hf, q⟩ := hA x
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hr x
  exact ⟨hf, q.Bcont, h₁, q.Btrace, h₂, q.B12, q.B11, q.B21, h₃, q.Breg11, q.Breg12,
    q.Breg21, q.Breg22, h₄⟩

/-- Later strips. The input profile is in moving coordinates. Both the
observation and the returned correction are in fixed coordinates. -/
theorem next_wave (hb : 40 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (i : ℕ)
    (y : Trials W lo hi → Stage b) (hy : Family y)
    (f : Trials W lo hi → ℝ) (A : Trials W lo hi → ℝ → MovingFrame.Mat)
    (hc : Continuous fun z : Trials W lo hi × Time (T b) => A z.1 z.2)
    (hA : ∀ x, (⟨f x, A x, 0⟩ : Wave).next d α τ c₀ i (y x)) :
    ∃ U : Trials W lo hi → Wave, WaveFamily b U ∧ ∀ x, (U x).f = f x ∧ (U x).A = A x ∧
      (U x).next d α τ c₀ i (y x) ∧
      Recovers (T b) (startTime b τ (i+1)) (tolerance b (i+1)) (rate b (i+1))
        (matrix hα hu B (T_pos b) n x (i+1))
        (PredictionRate.predicted (y x).F ((y x).speed α i) (U x).A) (U x).R := by
  let P := fun x => PredictionRate.predicted (y x).F ((y x).speed α i) (A x)
  have hp : Continuous fun z : Trials W lo hi × Time (T b) => P z.1 z.2 :=
    hy.predicted (zero_lt_one.trans hα) i
      (U := fun x => (⟨f x, A x, 0⟩ : Wave)) ⟨hc, continuous_const⟩
  obtain ⟨R, hR, hr⟩ := projection (startTime_mem hb ht ht' (i+1)) (tolerance_pos b (i+1)).le
    (rate_pos b (i+1)).le (fun x => matrix hα hu B (T_pos b) n x (i+1)) P
    (matrix_continuous hα hu B (T_pos b) n (i+1)) hp
    (fun x _ h => trace hα hu B (T_pos b) n x (i+1) h)
    (fun x t h => LaterStretch.input_trace (y x).F ((y x).speed α i) h ((hA x).2.trace t h))
  refine ⟨fun x => ⟨f x, A x, R x⟩, ⟨hc, hR⟩, fun x => ⟨rfl, rfl, ?_, (hr x).2.2.2.2⟩⟩
  obtain ⟨hf, q⟩ := hA x
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hr x
  exact ⟨hf, ⟨⟨q.trace, h₃, q.start, q.upper, q.diag, q.lower⟩, q.Acont, h₁, h₂, h₄,
    q.reg11, q.reg12, q.reg21, q.reg22⟩⟩

end GsqgSingular.Causal.Observed
