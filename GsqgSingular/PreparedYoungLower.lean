/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungOrder
public import GsqgSingular.PreparedYoungHarmonics
public import GsqgSingular.CarrierPrincipalOrder

@[expose] public section

/-!
# Consistency across jet orders

In the actual packet one path supplies both the strong estimates
and the initial state of the iteration.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
open Set Real Filter
open scoped ENNReal
namespace GsqgSingular.PreparedYoung.Packet
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving CutBound)
open Carrier Carrier.Lift
open Carrier.Principal (down ell)

variable {α ε B c : ℝ} {p : ℕ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {Z : Coeff}
    (P : Moving) (G : Grid) (K : ℝ) (m : ℕ)
    (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
    (H : Region α ε P.f φ)
    (hK : 0 ≤ K) (Δ : ℝ) (U : C(P.Time,Jet (domain ε) (m+1)))
    (hb : CutBound G Δ 0 (m+1) K P.base B c)

theorem project_shell (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hZ : ∀ j k, Regular ε (Z j k)) (j : ℕ) :
    project (Allowance.shellPath P G K (m+1) hZ j) = Allowance.shellPath P G K m hZ j := by
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  rw [project_coeff]
  exact Allowance.shellPath_lower P G K (m+1) hZ j (Nat.le_succ m) h₀ hε i t

theorem project_ell (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    project (ell G (ENNReal.ofReal K) P.W h₀ hε U) =
      ell G (ENNReal.ofReal K) P.W h₀ hε (down (show 0+m ≤ m+1 by omega) U) := by
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  rw [project_coeff]
  exact (Carrier.Principal.down_ell h₀ hε G _ P.W U (show 0+m ≤ m+1 by omega) i t).symm

theorem project_antiderivative (h₀ : 0 < ε) (hε : ε ≤ 1/10) :
    project (Carrier.Principal.primitive G (ENNReal.ofReal K) P.W h₀ hε U) =
      Carrier.Principal.primitive G (ENNReal.ofReal K) P.W h₀ hε
        (down (show 0+m ≤ m+1 by omega) U) := by
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  rw [project_coeff]
  exact (Carrier.Principal.down_primitive h₀ hε G _ P.W U
    (show 0+m ≤ m+1 by omega) i t).symm

include hb
theorem project_vRest :
    project (vRest P G K (m+1) s H hK Δ U) =
      vRest P G K m s H hK Δ (down (show 0+m ≤ m+1 by omega) U) := by
  simp only [vRest,project_remainder _ hb,project_antiderivative,
    project_shell P G K m H.small H.upper]

theorem project_vZero :
    project (vZero P G K (m+1) s H hK Δ U) =
      vZero P G K m s H hK Δ (down (show 0+m ≤ m+1 by omega) U) := by
  simp only [vZero,project_initial _ hb,project_ell,project_antiderivative,
    project_shell P G K m H.small H.upper]

theorem project_uZero :
    project (uZero P G K (m+1) s H hK Δ U) =
      uZero P G K m s H hK Δ (down (show 0+m ≤ m+1 by omega) U) := by
  simp only [uZero,project_primitive _ hb,project_antiderivative,
    project_shell P G K m H.small H.upper]

end GsqgSingular.PreparedYoung.Packet
