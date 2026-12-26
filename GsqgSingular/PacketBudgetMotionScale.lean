/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotion
public import GsqgSingular.PacketBudgetPlainScale

@[expose] public section

/-!
# Plain norm prices for the physical motion

The cost is uniform in the two integer exponents of the moving norm.
A frequency band separated from zero ensures the reciprocal bound.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes
open LateGraph (Motion Moving)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 840000

variable {l E c Ω η N δ : ℝ}

theorem motion_window (A : Motion (nextScale l) E)
    (hc : c ≤ A.c₀) (hf : A.f ≤ Ω) (α : ℝ) (b j : ℕ) :
    let P := A.clock α b j
    let S := A.stretch α b j
    P.re ≤ edge c l ∧ ∀ t : P.Time, (t:ℝ) ∈ P.J → S.lam t ≤ Ω+1 := by
  intro P S
  have h₁ : c * nextScale l ≤ P.h * P.S :=
    (mul_le_mul_of_nonneg_right hc A.positive.le).trans_eq (A.growth_duration α b j).symm
  have hh : TimeChange.Evolution P.a (q l) P.S P.f E A.lam A.B := A.law
  constructor
  · have hr : P.r₀ = start l := motion_start A α b j
    change P.r₀ * Real.exp (P.h * -P.S) ≤ start l * Real.exp (-c * nextScale l)
    rw [← hr,mul_neg,neg_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h₁)) P.rpos.le
  intro t ht
  have h₂ := hh.terminal t ⟨by linarith only [ht.1,P.Spos],ht.2⟩
  have h₃ : q l ^ (-(1/2):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (q_ge_one l) (by norm_num)
  change A.lam t ≤ Ω + 1
  have h₄ : P.f ≤ Ω := hf
  linarith only [h₄,(hh.pos _ t.property).2,h₂,h₃,le_abs_self (A.lam t - P.f)]

theorem motion_plain_room (hc : 0 < c) (hδ : 0 < δ) (hΩ : 0 ≤ Ω)
    (hη : 0 < η) (E : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ A : Motion (nextScale l) E,
      c ≤ A.c₀ → δ ≤ A.f → A.f ≤ Ω →
      ∀ (α : ℝ) (b j : ℕ),
      let P := A.clock α b j
      let S := A.stretch α b j
      (∀ t : P.Time, (t:ℝ) ∈ P.J → S.lam t ≤ Ω+1) ∧
      ∀ X Y : ℝ, 0 ≤ X → X ≤ N → Y ≤ N →
        S.maxScale^m * P.re * X + (Ω+1)^m * P.r₀ * Y ≤ η := by
  filter_upwards [tendsto_q.eventually_ge_atTop δ⁻¹,
    plain_room (N := N) hc (show 0 ≤ Ω+1 by positivity) hη E m] with l hq hh
  intro A hr hf hf' α b j P S
  obtain ⟨he,hj⟩ := motion_window A hr hf' α b j
  refine ⟨hj,?_⟩
  intro X Y hX hX' hY'
  have hinv : A.f⁻¹ ≤ q l := by
    have hv := one_div_le_one_div_of_le hδ hf
    rw [one_div, one_div] at hv
    exact hv.trans hq
  have h₀ : P.r₀ = start l := motion_start A α b j
  rw [h₀]
  exact hh S.maxScale P.re X Y S.nonneg (A.stretch_bound α b j hinv)
    P.re_pos.le he hX hX' hY'

end GsqgSingular.PacketBudget
