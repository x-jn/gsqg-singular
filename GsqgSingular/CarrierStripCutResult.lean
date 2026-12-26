/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripCut
public import GsqgSingular.CarrierStripLate

@[expose] public section

/-!
# Uniform localization of the true potential remainder

The large-scale threshold precedes the chosen wave, grid and cap.
The common constant bounds both the full moving path and its early
restriction, with the appropriate factors of r₀ and rₑ.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PreparedYoung.Packet PacketBudget Filter
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

namespace Allowance
variable {α ε Ω B c : ℝ} {p : ℕ} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {D : coefficientData}

def Localized (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (hK : 0 ≤ K) (Δ : ℝ) (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
    (H : Region α ε P.f φ) (C : ℝ) : Prop :=
  let e := cutError P G K m hK Δ s H
  HasSum (cutTerm P G K m hK Δ s H) e ∧
    ‖e‖ ≤ P.r₀ * C ∧ P.sliceMass P.I e ≤ P.re * C ∧
    ∀ (t : P.Time) (x : ℝ) (y : domain ε),
      Capped.observe G (ENNReal.ofReal K) P.W m t x y e =
        (potentialChange α P.f φ p Z (eta G Δ 0 x * P.r t) x y:ℂ) -
          polynomial p (bundle α ε P.f φ p Z) (eta G Δ 0 x * P.r t) x y

theorem cut_result (α Ω : ℝ) (b : Band.Bump ε φ) (m : ℕ) (hp : 1 ≤ p)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (P : LateGraph.Moving), P.L = L → P.f ≤ Ω → P.r₀ ≤ P.L^(-78:ℝ) →
      ∀ {f : ℝ → ℂ} {Z : Coeff} (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
        (H : Region α ε P.f φ),
      Resolves α ε P.f (P.L^(-40:ℝ)) φ →
      Band.SmoothWave ε φ (α-1) P.f (P.L^(-40:ℝ)) f →
      Entries p ε (P.L^(-40:ℝ)) Z D →
      ∀ (G : Capped.Grid) (K : ℝ) (hK : 0 ≤ K) (Δ : ℝ) {c : ℝ},
        CutBound G Δ 0 m K P.base B c →
        Localized P G K m hK Δ s H (C * (1/P.L^38)^(p-1)) := by


  obtain ⟨C,hc⟩ := uniform_marked α Ω b m hp hd
    (mul_nonneg hB (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [hc,PacketBudget.threshold (2 * waveRadius p 1 Ω D)] with L hl ht
  intro P hL hΩ hr f Z s H res hf hsize G K hK Δ c hb
  subst L
  obtain ⟨hs,hu⟩ := hl s H hsize hΩ (integers G) (square P) (amp P) (fun _ => le_rfl)
    (radius_le P hΩ) (amp_weight P) (amp_limit P hr)
  have hL₀ := P.Lpos
  obtain ⟨he,ha,hb'⟩ := cut_bound P G K m hK Δ s H hb hB hs
    (hu.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  refine ⟨he,ha,hb',cut_observe P G K m hK Δ s H hb he ?_⟩
  intro t x z y hy
  have hr' : |eta G Δ 0 x * P.r t| ≤ P.L^(-78:ℝ) := by
    obtain ⟨h₁,h₂⟩ := eta_range G Δ 0 x
    rw [abs_of_nonneg (mul_nonneg h₁ (P.r_pos _).le)]
    exact (mul_le_of_le_one_left (P.r_pos _).le h₂).trans ((r_upper P t).trans hr)
  exact tail_identity (s.actual_series H hΩ P.large hp hf res hd hsize ht.2 hr' z hy)

theorem cost_small (C β : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * (1/L^38)^(PacketBudget.degree β-1) ≤ L^(-3*β) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), power_small C
    (show PacketBudget.defect (PacketBudget.degree β) < -3*β by
      linarith [PacketBudget.defect_le β]) zero_lt_one] with L hL h
  rwa [loss_eq hL,one_mul] at h

end Allowance
end GsqgSingular.Carrier.Lift
