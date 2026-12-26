/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartTail
public import GsqgSingular.CarrierStripWindow

@[expose] public section

/-!
# Identification with the prescribed carrier at the terminal scale
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Propagator (StripProfile signedProfile)
open Moving.Stretch (data finiteKernel)
open Carrier Carrier.Lift
open Carrier.Lift.Allowance (shellPath FrozenOutput cutError)
open PacketBudget StripTimes

variable {α ε ω μ Q E H M l K d Δ B b₀ δ : ℝ} {φ χ : ℝ → ℝ}
    {p m : ℕ} {P : Moving} {G : Grid} {hK : 0 ≤ K}
    {f : ℝ → ℂ} {Z : Coeff}
    (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hχ : GraphKernel.Window χ)

theorem terminal_evaluation
    (d : ℝ) (T : P.Stretch) (hT : ∀ t, T.lam t = P.f)
    (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z) (r : Region α ε P.f φ)
    (hu : FrozenOutput P G K m hK Δ s r δ) :
    TerminalEvaluation T (finiteKernel (data w hm hp) hχ d)
      (shellPath P G K m s.regular) (shellPath P G K m (s.potential r)) hK Δ p δ := by
  let D := finiteKernel (data w hm hp) hχ d
  obtain ⟨hsmall,hv⟩ := hu.2 T hT
  refine ⟨cutError P G K m hK Δ s r,hu.1.2.1,hu.1.2.2.1,?_,hv D.full rfl rfl rfl rfl⟩
  intro x
  have he := eta_range G Δ 0 x
  have hb := hsmall (eta G Δ 0 x) ((abs_of_nonneg he.1).trans_le he.2)
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 8)).trans_lt (by norm_num)

end GsqgSingular.LateStart
