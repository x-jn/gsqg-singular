/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetLatticeValue
public import GsqgSingular.LateAnalyticDefs
public import GsqgSingular.Horizontal.LatticeLinear
public import GsqgSingular.Horizontal.LatticeScale

@[expose] public section

/-!
# Physical and plain observations of the moving kernel

The zero mode is preserved by the changes of weights. The order-one
family coincides coefficient by coefficient with the first operator
of the stretched evolution.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open LateGraph (Moving)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 860000

variable {P : Moving} (S : P.Stretch) {G : Grid} {K ε : ℝ} {m : ℕ}

theorem observe_plain (U : P.Paths G K (domain ε) m)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    observe G (ENNReal.ofReal K) S.plain m t x y (S.toPlain U) =
      observe G (ENNReal.ofReal K) P.W m t x y U :=
  congrArg (coordCLM (domain ε) m 0 y) (Capped.synth_congr (S.coeff_toPlain U) x t)

variable (D : KernelData ε m)

theorem kernel_plain (U : P.Paths G K (domain ε) m) :
    S.toPlain ((S.kernel D).act G K U) =
      ((graph G S.plain D S.plain_le).family 0).operator (ENNReal.ofReal K)
        (fun _ => S.toPlain U) := by
  refine Capped.ext fun j => ?_
  rw [S.coeff_toPlain,Moving.Diagonal.coefficient,S.kernel_eq,Family.singleton,S.coeff_toPlain]
  rfl

theorem full_plain (U : P.Paths G K (domain ε) m) (hu : ‖S.toPlain U‖ ≤ 1/32) :
    S.toPlain ((S.kernel D).act G K U + S.Q D U) =
      ((graph G S.plain D S.plain_le).series (ENNReal.ofReal K)).sum (S.toPlain U) := by
  rw [map_add,kernel_plain,S.toPlain_Q]
  exact ((graph G S.plain D S.plain_le).split (by linarith only [hu] :
    8 * ‖S.toPlain U‖ < 1)).symm

theorem observe_reduced (U U₁ V : P.Paths G K (domain ε) m)
    (he : U = U₁ + V) (hu : ‖S.toPlain U‖ ≤ 1/32)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    observe G (ENNReal.ofReal K) P.W m t x y ((S.kernel D).act G K V + S.Q D U) =
      reducedValue D S.plain_le t x y (S.toPlain U) (S.toPlain U₁) := by
  have hh : (S.kernel D).act G K V + S.Q D U =
      ((S.kernel D).act G K U + S.Q D U) - (S.kernel D).act G K U₁ := by
    rw [he,map_add]
    abel
  unfold reducedValue
  rw [hh,← observe_plain S,map_sub,full_plain S D U hu,kernel_plain,map_sub]

end GsqgSingular.PacketBudget
