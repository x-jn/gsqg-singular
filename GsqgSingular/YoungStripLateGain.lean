/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateMoving
public import GsqgSingular.LateGraphCompare

@[expose] public section

/-!
# The moving source price after division by the minimum allowance
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Filter
open StripTimes (q q_pos nextScale epsilon)
open scoped GsqgSingular.LateGraph.Moving
open PacketBudget (edge start)
open LateGraph (Observation Moving)

namespace Late

/-- Reserve for the small denominators. All powers are real, in
particular the conclusion holds for any fixed number below seven
of factors of the inverse joining allowance. -/
theorem reserve {r j : ℝ} (hr : 0 < r) (hj : j < 7) (A B : ℝ) :
    ∀ᶠ l : ℝ in atTop, q l ^ A * Real.exp (-(7*r*nextScale l)) ≤
      epsilon l ^ B * edge r l ^ j := by
  have hg : 0 < (7-j)*r := mul_pos (sub_pos.mpr hj) hr
  filter_upwards [eventually_gt_atTop 0,StripTimes.log_losses 0 (A+1) B
    (by norm_num : (0:ℝ) < 5/4) (by norm_num : (1:ℝ)/12 < 5/4) hg,
    StripTimes.power_absorbed 1 (5/4*78*j) zero_lt_one] with l hl h hL
  have hp : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hq := q_pos l
  have hs : 0 < start l := Real.rpow_pos_of_pos hp _
  have he : 0 < epsilon l := StripTimes.epsilon_pos _
  have hd : 0 < edge r l := mul_pos hs (Real.exp_pos _)
  rw [one_mul,Real.rpow_one] at hL
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hl _) hL
  rw [Real.log_rpow hl] at hlog
  have hx : Real.log (start l) = (-78:ℝ)*(5/4*Real.log l) := by
    rw [start,Real.log_rpow hp,nextScale,Real.log_rpow hl]
  have hy : Real.log (epsilon l) = -(l ^ (1/12:ℝ)) := by
    rw [StripTimes.epsilon_eq hl,Real.log_exp]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (Real.rpow_pos_of_pos hq A).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos he B).ne' (Real.rpow_pos_of_pos hd j).ne',
    Real.log_rpow hq,Real.log_rpow he,Real.log_rpow hd,Real.log_exp,hy,
    edge,Real.log_mul hs.ne' (Real.exp_pos _).ne',Real.log_exp,hx,nextScale]
  linarith only [h,hlog]

variable {X : Type*} [TopologicalSpace X] {P : Moving}
    {ε α C H l D T : ℝ} {m : ℕ} {a : X → Path}
    {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
    {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (O : Observation (domain ε) m F)

namespace MovingEstimates

variable (h : MovingEstimates P ε α C H l D m a τ L U g)
    (z : X) {u v : Graph P.W ε C H l m}
    (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32) (hv : ‖plain P.W ε C H l m v‖ ≤ 1/32)

include h hu
theorem source :
    P.Y O (g z u) ≤ P.yCost m * (P.re⁻¹ * D) :=
  (P.Y_upper O _).trans (mul_le_mul_of_nonneg_left (h.1 z u hu).2 (P.yCost_pos m).le)

include hv in
theorem source_sub :
    P.Y O (g z u - g z v) ≤
      P.yCost m * (D * P.jetCost m) * (P.Z O).mass (u-v) := by
  refine (P.Y_upper O _).trans ?_
  rw [mul_assoc (P.yCost m),mul_assoc D]
  refine mul_le_mul_of_nonneg_left ((h.2.1 z u v hu hv).1.trans ?_) (P.yCost_pos m).le
  have hD : 0 ≤ D := by
    have h₁ := (norm_nonneg _).trans (h.1 z u hu).2
    exact nonneg_of_mul_nonneg_right h₁ (inv_pos.mpr P.re_pos)
  exact mul_le_mul_of_nonneg_left (P.Z_compare O _).2 hD

end MovingEstimates


/-- Bounds on the two factors required independently at zero and for
a difference of two sources. All interval, lattice and order choices
enter only through the three displayed inequalities. -/
theorem small_cost {r : ℝ} (hr : 0 < r) (A B : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Moving) (m : ℕ), edge r l ≤ P.re →
      P.yCost m ≤ q l ^ A → P.jetCost m ≤ q l ^ A →
      let D := Real.exp (-(7*r*nextScale l))
      P.yCost m * (P.re⁻¹ * D) ≤ epsilon l ^ B ∧
      P.yCost m * (D * P.jetCost m) ≤ epsilon l ^ B := by
  filter_upwards [reserve hr (by norm_num : (1:ℝ) < 7) A B,
    reserve hr (by norm_num : (0:ℝ) < 7) (A+A) B] with l h₁ h₂
  intro P m hp hy hj D
  rw [Real.rpow_one] at h₁
  rw [Real.rpow_zero,mul_one,Real.rpow_add (q_pos l)] at h₂
  have he := Real.rpow_pos_of_pos (StripTimes.epsilon_pos l) B
  have hd : 0 < D := Real.exp_pos _
  constructor
  · rw [mul_left_comm,inv_mul_le_iff₀ P.re_pos,mul_comm P.re]
    exact ((mul_le_mul_of_nonneg_right hy hd.le).trans h₁).trans
      (mul_le_mul_of_nonneg_left hp he.le)
  · rw [mul_comm D,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hy hj (P.jetCost_pos m).le (Real.rpow_pos_of_pos (q_pos l) A).le)
      hd.le).trans h₂

theorem source_small {r : ℝ} (hr : 0 < r) (A B : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Moving), edge r l ≤ P.re →
      P.yCost m ≤ q l ^ A → P.jetCost m ≤ q l ^ A →
      ∀ {X : Type*} [TopologicalSpace X] {ε C H T : ℝ} {a : X → Path}
        {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
        (O : Observation (domain ε) m F)
        {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
        {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m},
        MovingEstimates P ε α C H l (Real.exp (-(7*r*nextScale l))) m a τ L U g →
        ∀ z u, ‖plain P.W ε C H l m u‖ ≤ 1/32 →
          P.Y O (g z u) ≤ epsilon l ^ B ∧
          ∀ v, ‖plain P.W ε C H l m v‖ ≤ 1/32 →
            P.Y O (g z u - g z v) ≤ epsilon l ^ B * (P.Z O).mass (u-v) := by
  filter_upwards [small_cost hr A B] with l h
  intro P hp hy hj X _ ε C H T a F _ _ O τ L U g hg z u hu
  obtain ⟨h₁,h₂⟩ := h P m hp hy hj
  exact ⟨(hg.source O z hu).trans h₁,fun v hv =>
    (hg.source_sub O z hu hv).trans (mul_le_mul_of_nonneg_right h₂ ((P.Z O).mass_nonneg _))⟩

end Late
end GsqgSingular.YoungStrip

