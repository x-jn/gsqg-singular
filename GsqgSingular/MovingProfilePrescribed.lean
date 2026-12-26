/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileWindow
public import GsqgSingular.EarlyEnergyExterior
public import GsqgSingular.PreparedOldField
public import GsqgSingular.PreparedYoungTrial
public import GsqgSingular.PreparedYoungBounds
public import GsqgSingular.PacketBudgetScale

@[expose] public section

/-!
# Prescribed physical fields at the gradient

The old velocity is taken from the actual prepared stream and the
young velocity from the full separated convolution, before multiplication
by the vertical masks. Their sum is small on the late window.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open StripTimes PacketBudget EarlyEnergy
open PreparedYoung (strength strength_pos sourceMass)
open Real (exp)

variable {α H C C₀ c₁ lo hi l : ℝ}

theorem source_budget (ha : 1 < α) (hc : 0 < c₁) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      PreparedOld.upperPower α C l + strength ha 0 * sourceMass c₁ l ≤ start l := by
  have hK := strength_pos ha 0
  filter_upwards [old_decay ha (2002+4*C) (-1),trace_decay hc 2 (-1),
    neg_power_small (by positivity : 0 < 1+strength ha 0) zero_lt_one zero_lt_one 78]
    with l h₁ h₂ h₃
  have he : sourceMass c₁ l = traceRate c₁ 2 l := by
    rw [sourceMass,traceRate,Real.rpow_two]
  change oldRate α (2002+4*C) l + strength ha 0 * sourceMass c₁ l ≤ _
  rw [he]
  rw [add_mul,one_mul,one_mul] at h₃
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hK.le)).trans h₃

theorem residual_budget (hC : 0 < C) :
    ∀ᶠ l : ℝ in atTop, exp (-250*mass C l) ≤ start l := by
  filter_upwards [residual_conversion hC (by norm_num : (0:ℝ) < 250) 1,
    neg_power_small zero_lt_one zero_lt_one zero_lt_one 78] with l h₁ h₂
  simp only [neg_zero,zero_mul,Real.exp_zero,Real.rpow_one] at h₁
  rw [one_mul,one_mul,Real.rpow_neg_one] at h₂
  exact ((le_inv_mul_iff₀ (q_pos l)).mpr h₁).trans
    (by rw [mul_one]; exact h₂)

def prescribed (α C C₀ H l lam : ℝ) (P : PreparedOld.Input α C₀ l) (θ : Field) :
    Point → Point :=
  PreparedOld.speed C H lam P + PreparedYoung.velocity α (radius α 20 l) θ

theorem prescribed_bound (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo) (hc : 0 < c₁) (hi : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {lam : ℝ} (P : PreparedOld.Input α C₀ l) {θ : Field},
      lam ∈ Icc (lo/2) (2*hi) → Integrable θ → PreparedYoung.size θ ≤ sourceMass c₁ l →
      ∀ z : Point, |z.2| ≤ 2 → ‖prescribed α C C₀ H l lam P θ z‖ ≤ start l := by
  filter_upwards [PreparedOld.field_bands ha hu hH hC hC₀ (half_pos hlo),
    source_budget ha hc C,(cutoff_limit ha hu).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*hi)]
    with l ho hb hd hl hL lam P θ hlam hθ hsize z hz
  have hp : 0 < l := zero_lt_one.trans_le hl
  have h₁ : lo/2/l^2 ≤ lam :=
    (div_le_self (half_pos hlo).le (one_le_pow₀ hl)).trans hlam.1
  have h₂ : lam ≤ exp ((2*H+1)*l) := by
    linarith only [hlam.2,hL,Real.add_one_le_exp ((2*H+1)*l),mul_nonneg hH hp.le]
  have h₃ : ‖PreparedOld.speed C H lam P z‖ ≤ PreparedOld.upperPower α C l :=
    (ho P lam h₁ h₂).2 [] z hz
  have h₄ := PreparedYoung.velocity_bound ha hd hθ 0 z
  rw [norm_iteratedFDeriv_zero] at h₄
  exact (norm_add_le _ _).trans ((add_le_add h₃
    (h₄.trans (mul_le_mul_of_nonneg_left hsize (strength_pos ha 0).le))).trans hb)

end GsqgSingular.MovingProfile
end
