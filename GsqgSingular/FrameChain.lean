/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LayerGrowth
public import GsqgSingular.LaterStretch

@[expose] public section

/-!
# Iterating one measured stretch transition

Here b is the logarithm of the first scale. Thresholds for all
subsequent steps come from one eventual statement in b.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.FrameChain
open MovingFrame Scales LayerScale

/-- Uniform constants of the wave estimates, with the allowed strip
frequency interval. -/
structure WaveBounds where
  lower : ℝ
  upper : ℝ
  lo : ℝ
  hi : ℝ
  shear : ℝ

def WaveBounds.good (d : WaveBounds) : Prop :=
  0 < d.lower ∧ 0 < d.upper ∧ 0 < d.lo ∧ d.lo ≤ d.hi ∧ 0 ≤ d.shear

/-- Data of the trace-free wave gradient, and the correction
of the measured matrix in physical coordinates. -/
structure Wave where
  f : ℝ
  A : ℝ → Mat
  R : ℝ → Mat

structure Stage (b : ℝ) where
  M : ℝ → Mat
  F : Frame (T b) M
  ref : ℝ → ℝ

variable {d : WaveBounds} {α b c C τ c₀ : ℝ} {n i : ℕ}

def Wave.first (w : Wave) (d : WaveBounds) (b τ : ℝ) : Prop :=
  w.f ∈ Icc d.lo d.hi ∧
  FirstStretch.Data d.lower d.upper w.f τ (L b 0) w.A w.R

def Wave.seed (w : Wave) (F : Frame (T b) (w.A + w.R)) : Stage b :=
  ⟨_,F,FirstStretch.b₀ w.A F⟩

def Stage.speed (y : Stage b) (α : ℝ) (i : ℕ) :=
  TimeChange.speed α (H b (i+1)) (T b) y.F.g

def Wave.next (w : Wave) (d : WaveBounds) (α τ c₀ : ℝ) (i : ℕ) (y : Stage b) : Prop :=
  w.f ∈ Icc d.lo d.hi ∧
  LaterStretch.Input (T b) (Q b (i+1)) (L b (i+1))
    (FirstScale.duration c₀ w.f (L b (i+1))) d.shear d.lower d.upper w.f τ
    (H b (i+1)) (y.speed α i) w.A w.R

def Wave.coeff (w : Wave) (α : ℝ) (i : ℕ) (y : Stage b) :=
  EarlyStretch.update y.F (y.speed α i) w.A w.R

def Wave.advance (w : Wave) (α : ℝ) (i : ℕ) (y : Stage b)
    (F : Frame (T b) (w.coeff α i y)) : Stage b :=
  ⟨_,F,FirstStretch.b₀ (PredictionRate.predicted y.F (y.speed α i) w.A) F⟩

def Stage.admissible (y : Stage b) (c C τ : ℝ) (i : ℕ) : Prop :=
  LaterStretch.Member c C τ (L b i) (H b i) (Ladder.p (L b 0) i) y.F y.ref

def laws (d : WaveBounds) (α b c C τ c₀ : ℝ) : Prop :=
  1 ≤ L b 0 ∧ 8 ≤ log (L b 0) ∧
  (∀ w : Wave, w.first d b τ → Nonempty (Frame (T b) (w.A + w.R)) ∧
      ∀ F : Frame (T b) (w.A + w.R), (w.seed (b := b) F).admissible c C τ 0) ∧
  ∀ i, LaterStretch.Transition α τ c₀ d.shear d.lower d.upper d.lo d.hi c C
    (Ladder.L (L b 0) i)

theorem eventually_laws (hd : d.good) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
      ∀ α τ c₀ : ℝ, 0 < α → α < 2 → 0 < τ → τ ≤ Stretch.window d.hi →
      0 < c₀ → c₀ ≤ 1 → ∀ᶠ b : ℝ in atTop, laws d α b c C τ c₀ := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hd
  obtain ⟨c,C,hc,hc',hC,hl⟩ := LaterStretch.stretching h₁ h₂ h₃ h₄ h₅
  refine ⟨c,C,hc,hc',hC,?_⟩
  intro α τ c₀ hα hu ht ht' h₀ h₀'
  have h : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using (tendsto_exp_atTop : Tendsto exp atTop atTop)
  filter_upwards [h.eventually (hl α τ c₀ hα hu ht ht' h₀ h₀')] with b hb
  refine ⟨hb.1,hb.2.1,?_,hb.2.2.2⟩
  intro w hw
  obtain ⟨he,hm⟩ := hb.2.2.1 w.f hw.1 w.A w.R hw.2
  refine ⟨he,fun F => ?_⟩
  rw [Stage.admissible, H_zero]
  exact hm F

theorem ladder (b : ℝ) (i : ℕ) :
    Ladder.L (L b 0) i = L b i ∧ Ladder.Q (L b 0) i = Q b i ∧
      Ladder.H (L b 0) i = H b i := by
  rw [L_zero, Ladder.L_exp, Ladder.Q_exp, Ladder.H_exp]
  exact ⟨rfl,rfl,rfl⟩

def budget (d : WaveBounds) (c₀ C : ℝ) := max C (2*c₀/d.lo)

theorem budget_pos (hC : 1 ≤ C) : 0 < budget d c₀ C :=
  (zero_lt_one.trans_le hC).trans_le (le_max_left _ _)

def follows (b C : ℝ) (i : ℕ) (g k : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 (T b), C * (L b (i+1)^41 / H b (i+1)) ≤ T b - t → k t ≤ 2 * g t

theorem Wave.elapsed (hd : d.good) (h₀ : 0 < c₀) {w : Wave}
    (hf : w.f ∈ Icc d.lo d.hi) :
    2 * FirstScale.duration c₀ w.f (L b i) / H b i ≤
      budget d c₀ C * (L b i ^ 41 / H b i) := by
  have hH := H_pos b i
  have hL := L_pos b i
  have hv := (FirstScale.duration_bounds hL h₀ hd.2.2.1 hf.1 hf.2).2
  calc
    _ ≤ 2 * (c₀ * L b i ^ 41 / d.lo) / H b i :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hH.le
    _ = 2*c₀/d.lo * (L b i ^ 41 / H b i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem advance (hd : d.good) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀)
    (hl : laws d α b c C τ c₀) {y : Stage b} (hy : y.admissible c C τ i)
    {w : Wave} (hw : w.next d α τ c₀ i y) :
    Nonempty (Frame (T b) (w.coeff α i y)) ∧
    ∀ F : Frame (T b) (w.coeff α i y),
      (w.advance α i y F).admissible c C τ (i+1) ∧
      (∀ t ∈ Icc 0 (T b), y.F.g t / 2 ≤ F.g t) ∧
      follows b (budget d c₀ C) i y.F.g F.g ∧
      (∀ z ∈ LaterStretch.interval (T b) τ (L b (i+1)) (H b (i+1)),
        ∀ z' ∈ LaterStretch.interval (T b) τ (L b (i+1)) (H b (i+1)),
          let B := PredictionRate.predicted y.F (y.speed α i) w.A
          ‖B z-B z'‖ ≤ PredictionRate.bound d.upper * H b (i+1)^2 *
            ((L b (i+1))⁻¹)^78 * |z-z'|) := by
  have ho : LaterStretch.Member c C τ (Ladder.L (L b 0) i) (Ladder.H (L b 0) i)
      (Ladder.p (L b 0) i) y.F y.ref := by
    rw [(ladder b i).1,(ladder b i).2.2]
    exact hy
  have h := (hl.2.2.2 i).next hl.1 hl.2.1 ht ht' hw.1 ho w.A w.R
  dsimp only at h
  rw [(ladder b (i+1)).1, (ladder b (i+1)).2.1, (ladder b (i+1)).2.2] at h
  obtain ⟨he,hh⟩ := h hw.2
  refine ⟨he,fun F => ?_⟩
  obtain ⟨hm,hf,hp,hc⟩ := hh F
  exact ⟨hm,hf,fun t ht hs => hp t ht ((Wave.elapsed hd h₀ hw.1).trans hs),hc⟩

end GsqgSingular.FrameChain
