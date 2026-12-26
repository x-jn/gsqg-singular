/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticRatio

@[expose] public section

/-!
# Absorbing the transverse shear error into any fixed power of epsilon
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.TrialChoice
open Scales FrameChain Filter Real
open StripTimes (q q_pos epsilon exponent)
open TimeChange (H2 transverse)

def hatLoss (α l : ℝ) := 2 * q l ^ exponent α * exp (-(l ^ (1/10:ℝ)))

theorem hat_loss (α : ℝ) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, hatLoss α l ≤ epsilon l ^ n := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    StripTimes.log_losses (log 2) (exponent α) (n:ℝ) (by norm_num : (0:ℝ) < 1/10)
      (by norm_num : (1:ℝ)/12 < 1/10) (by norm_num : (0:ℝ) < 1)] with l hl h
  have hq := q_pos l
  rw [hatLoss,StripTimes.epsilon_eq hl,
    ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow hq,Real.log_exp,Real.log_pow,Real.log_exp]
  linarith

def HatBudget (α : ℝ) (n : ℕ) (b : ℝ) : Prop :=
  8 ≤ b ∧ ∀ i, 2 ≤ L b i ∧ hatLoss α (L b i) ≤ epsilon (L b i)^n

theorem eventually_hat_budget (α : ℝ) (n : ℕ) :
    ∀ᶠ b : ℝ in atTop, HatBudget α n b := by
  filter_upwards [eventually_ge_atTop 8,eventually_all_L (eventually_ge_atTop (2:ℝ)),
    eventually_all_L (hat_loss α n)] with b hb hl he
  exact ⟨hb,fun i => ⟨hl i,he i⟩⟩


theorem timed.hat_sharp {α c₀ c b f C : ℝ} {i : ℕ} {X : Type*} [TopologicalSpace X]
    {Y : X → Stage b} {a : X → ℝ}
    (h : timed α c₀ f C i Y a) (hL : 1 ≤ StripTimes.nextScale (L b i))
    (hr : c₀ ∈ Ioc (0:ℝ) 1) (hf : 0 < f)
    (hc : ClockContinuity.Coefficients α (q (L b i)*H b i) f (q (L b i))
      (fun x => (Y x).F) (fun x => (Y x).ref) a)
    (x : X) (h₂ : H2 (a x) (T b) c C (H b i) (L b i)
      (TimeChange.longitudinal (Y x).F) (Y x).ref (transverse (Y x).F)) :
    ‖(h.graph hL hr hf x).shearPath - h.shearHat hL hr hf hc x‖ ≤ hatLoss α (L b i) := by
  have hp : 0 ≤ hatLoss α (L b i) := by
    have := q_pos (L b i)
    unfold hatLoss
    positivity
  refine (ContinuousMap.norm_le _ hp).mpr fun s => ?_
  rw [sub_apply,Real.norm_eq_abs,abs_sub_comm]
  exact (h x).sharp_error h₂ s.property

end GsqgSingular.TrialChoice
