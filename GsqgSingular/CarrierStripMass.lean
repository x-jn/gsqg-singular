/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripDegree
public import GsqgSingular.CarrierStripModes
public import GsqgSingular.CarrierStripLate
public import GsqgSingular.CarrierStripDiscount

@[expose] public section

/-!
# Summing localized homogeneous carriers in both moving intervals

A quadratic shell earns the early amplitude on the early interval,
not merely the terminal amplitude. The first shell has a separate
estimate in the undivided spectral norm.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000

namespace Allowance
variable {α ε B C Ω : ℝ} {p j : ℕ} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {D : coefficientData} (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ)

theorem shell_prices (hZ : ∀ j k, Regular ε (Z j k))
    (hb : ‖shellWave (square P) (integers G) m hZ (amp P) j‖ ≤ C) :
    ‖shellPath P G K m hZ j‖ ≤ P.r₀ * C ∧
      P.sliceMass P.I (shellPath P G K m hZ j) ≤ P.re * C := by
  let u := toGrid G (ENNReal.ofReal K) (square P) ε m
    (shellWave (square P) (integers G) m hZ (amp P) j)
  have he : shellPath P G K m hZ j = (discount P G K).map (domain ε) m u := by
    apply Capped.ext
    intro i
    unfold u
    rw [discount_coeff,shellPath_coeff _ _ _ _ _ _ (square P),toGrid_coeff]
  have hu : ‖u‖ ≤ C := (toGrid_norm _).trans hb
  rw [he]
  exact ⟨(discount_norm P _).trans (mul_le_mul_of_nonneg_left hu P.rpos.le),
    (discount_slice P _).trans (mul_le_mul_of_nonneg_left hu P.re_pos.le)⟩

theorem shell_first (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
    (H : Region α ε P.f φ) (res : Resolves α ε P.f (P.L^(-40:ℝ)) φ)
    (hΩ : P.f ≤ Ω) (h₁ : 1 ≤ Ω) (hp : 1 ≤ p)
    (hc : Entries p ε (P.L^(-40:ℝ)) Z D) :
    ‖shellPath P G K m s.regular 1‖ ≤ leadCost Ω Ω m D := by
  have hu : ∀ t, |amp P t| / P.W.w t ≤ 1 := by
    intro t
    rw [div_le_iff₀ (P.W.w_pos t),one_mul]
    change |P.r t| ≤ P.r (max (t:ℝ) (-P.S))
    rw [abs_of_pos (P.r_pos _)]
    exact P.r_mono (le_max_left _ _)
  have he := pair_bounded (W := P.W) (integers G) m s.regular H.small H.upper (s.mean H res)
    hc hp (fun _ => h₁) (zero_le_one.trans h₁) (radius_le P hΩ) zero_le_one hu
  rw [mul_one,wave_one] at he
  exact (toGrid_norm _).trans he

def powers (B : ℝ) (p : ℕ) := ∑ j ∈ Finset.Icc 2 p, B^j

def markedPowers (B : ℝ) (p : ℕ) := ∑ j ∈ Finset.Icc 2 p, (j:ℝ) * B^(j-1)

theorem price_sum {a x : ℕ → ℝ} {u : ℝ} (ha : ∀ j, 0 ≤ a j)
    (hx : ∀ j ∈ Finset.Icc 2 p, x j ≤ u) :
    (∑ j ∈ Finset.Icc 2 p, a j * x j) ≤ (∑ j ∈ Finset.Icc 2 p, a j) * u := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hx j hj) (ha j)

theorem price_both {A F R L : ℝ} {x : ℕ → ℝ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    (hF : 0 ≤ F) (hr : L^2 * R ≤ 1) (hx₁ : x 1 ≤ A)
    (hx : ∀ j ∈ Finset.Icc 2 p, x j ≤ R * (F * L^2)) :
    (∑ j ∈ Finset.Icc 1 p, B^j * x j) ≤ B * A + powers B p * F ∧
      (∑ j ∈ Finset.Icc 2 p, B^j * x j) ≤ powers B p * F * R * L^2 := by
  have he : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hu : (∑ j ∈ Finset.Icc 2 p, B^j * x j) ≤ powers B p * F * R * L^2 := by
    refine (price_sum (fun j => pow_nonneg hB j) hx).trans_eq ?_
    unfold powers
    ring
  refine ⟨?_,hu⟩
  rw [he,Finset.sum_insert (by simp),pow_one]
  refine add_le_add (mul_le_mul_of_nonneg_left hx₁ hB) (hu.trans ?_)
  rw [mul_assoc,mul_comm R]
  exact mul_le_of_le_one_right (mul_nonneg
    (Finset.sum_nonneg fun _ _ => pow_nonneg hB _) hF) hr

end Allowance
end GsqgSingular.Carrier.Lift
