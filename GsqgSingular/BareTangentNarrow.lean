/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPrevious
public import GsqgSingular.OldFlowCost
public import GsqgSingular.OldFlowTube

@[expose] public section

/-!
# Transporting the initial bare support into an observation tube

The central lift and its periodic copies are handled separately. Only
the central lift is needed in the hypotheses about paths.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.BareTangent

open Scales LayerScale FrameChain TorusFlow TrialWidths
open OldFlow (Range Margins Supports allowance bareRadius narrow)
open OldField (tube reach)

variable {b first c C t α K R S : ℝ} {M n i : ℕ} {y : ℕ → Stage b}

def rowNarrow (first : ℝ) (y : ℕ → Stage b) (i : ℕ) :=
  narrow (previousStage y i).F (previousWidth b first i) (L b i) ((L b i)^6)

theorem eventually_small_width :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ, 4 * w b i * (L b (i+1))^6 ≤ 1 := by
  filter_upwards [uniform_log_cost (p := 9/10) (q := 0) (ε := 1)
    (by norm_num) (by norm_num) one_pos (log 4) (6*(5/4)) 0 0] with b h
  intro i
  have hw := w_pos b i
  have hl := L_pos b (i+1)
  rw [← log_le_log_iff (by positivity) one_pos,log_one,log_mul (by positivity)
    (by positivity),log_mul (by norm_num) hw.ne',log_pow,w,log_exp,log_L_succ]
  push_cast
  linarith only [h i]

theorem small_previous (hg : Growth b c C n (lengths y)) (hi : i ≤ n)
    (ht : t ∈ Icc 0 (T b)) (hf : 4 * first * (L b 0)^6 ≤ 1)
    (hw : ∀ j : ℕ, 4 * w b j * (L b (j+1))^6 ≤ 1) :
    2 * (previousStage y i).F.δ (previousWidth b first i) t * (L b i)^6 ≤ 1 := by
  rw [previous_delta]
  cases i with
  | zero =>
    rw [width_zero]
    linarith only [hf]
  | succ i =>
    have h := width_succ_le (first := first) hg (Nat.le_of_succ_le hi) ht
    linarith only [hw i,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (L b (i+1))^6)]

theorem row_reach (hM : 1 ≤ M) (hR : (L b 0)^6 ≤ R)
    (hr : Range K (L b i) (Q b i) (Q b (i+1)) (T b)) :
    (L b i)^6 ≤ reach b R M i := by
  cases i with
  | zero => exact hR
  | succ i =>
    have hl : 1 ≤ L b (i+1) := by linarith only [hr.large]
    exact (pow_le_pow_right₀ hl (by decide : 6 ≤ 201)).trans
      (hr.room.trans (le_self_pow₀ (one_le_Q _ _) (by omega : M ≠ 0)))

theorem narrow_tube (hf : 0 < first) (hM : 1 ≤ M) (hR : (L b 0)^6 ≤ R)
    (hr : Range K (L b i) (Q b i) (Q b (i+1)) (T b))
    (y : ℕ → Stage b) (ht : t ∈ Icc 0 (T b)) :
    Convex ℝ (rowNarrow first y i t) ∧ rowNarrow first y i t ⊆ tube first R y M i t := by
  refine ⟨OldFlow.narrow_convex _ _ _ _ _,?_⟩
  have h := OldFlow.narrow_subset (F := (previousStage y i).F) (R := (L b i)^6)
    (previous_pos hf b i) ht (show 4 ≤ L b i by linarith only [hr.large])
  have hd := (previousStage y i).F.δ_pos (previous_pos hf b i) ht
  rw [previous_delta] at hd
  rw [previous_axis,previous_delta] at h
  exact h.trans (OldField.rectangle_mono
    (mul_le_mul_of_nonneg_left (row_reach hM hR hr) hd.le) le_rfl)

theorem eventually_narrow (α : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {first : ℝ}, 0 < first → 4 * first * (L b 0)^6 ≤ 1 →
      ∀ {n : ℕ} {c' C' R S : ℝ} {M : ℕ} (y : ℕ → Stage b),
        Growth b c' C' n (lengths y) → 1 ≤ M → (L b 0)^6 ≤ R → S ≤ T b →
        ∀ i ≤ n,
        let F := (previousStage y i).F
        let d := previousWidth b first i
        let l := L b i
        let δ := (y i).F.δ (w b i)
        let Ω := Metric.closedBall (0:Point) (w b i*bareRadius α l (Q b (i+1)))
        ∀ {U V : Velocity} (u : Regular S U) {a : ℝ},
          Supports F d l a S V δ (allowance l) →
          (∀ t ∈ Icc 0 S, ∀ x, PV.radius (U t x-V t x) ≤ δ t * (l⁻¹)^400) →
          (∀ t ∈ Icc 0 S, Convex ℝ (rowNarrow first y i t) ∧
            rowNarrow first y i t ⊆ tube first R y M i t) ∧
          (∀ t : Icc 0 S, BareTangent.transported u Ω t ⊆ rowNarrow first y i t ∧
            BareTangent.transported u Ω t ⊆ Metric.closedBall 0 1) := by
  filter_upwards [OldFlow.eventually_range 0,OldFlow.eventually_margins 0 0,
    OldFlow.eventually_start_budget α,OldFlow.eventually_force_budget 0,
    eventually_small_width] with b hr hm hst hfb hw
  intro first hf h₀ n c' C' R S M y hg hM hR hS i hi F d l δ Ω U V u a hs hv
  have hl : 1 < l := by linarith only [(hr i).large]
  have hforce : S * (l⁻¹)^400 ≤ allowance l / 2 := by
    have hc := pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans hl)).le
      (inv_le_one_of_one_le₀ hl.le) (n := 400)
    exact ((mul_le_of_le_one_right u.positive.le hc).trans hS).trans (by simpa [l] using hfb i)
  have hw' (t) (ht : t ∈ Icc 0 S) :=
    small_previous hg hi (Icc_subset_Icc_right hS ht) h₀ hw
  refine ⟨fun t ht => narrow_tube hf hM hR (hr i) y (Icc_subset_Icc_right hS ht),?_⟩
  exact hs.transported_ball u (by positivity : 0 ≤ (l⁻¹)^400) hv hforce (w_pos b i) (hst i)
    (previous_pos hf b i) hS (hm i) hl le_rfl hw'

end GsqgSingular.BareTangent
