/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripModes
public import GsqgSingular.CarrierStripDiscount
public import GsqgSingular.PreparedYoungPacket

@[expose] public section

/-!
# Localizing homogeneous shells on the moving circle

The same cutoff is used on the original path and the path measured
against the squared allowance. The two formulas agree mode by mode.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PreparedYoung.Packet
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

namespace Allowance
variable {ε Δ B c K : ℝ} {m p j : ℕ} {Z : Coeff}
    {E : Set ℝ} [CompactSpace E] {G : Capped.Grid}
    (P : LateGraph.Moving) (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)

include hb

theorem discount_win (u : Squared P G K E m) :
    (discount P G K).map E m (win (squareAdmissible P hK) Δ u) =
      win (P.admissible hK) Δ ((discount P G K).map E m u) := by
  refine Capped.ext fun i => ?_
  rw [discount_coeff]
  refine ((squareAdmissible P hK).mask_coeff hb.summable u i).unique
    (((P.admissible hK).mask_coeff hb.summable _ i).congr_fun ?_)
  intro n
  rw [discount_coeff]

theorem discount_layer (j : ℕ) (u : Squared P G K E m) :
    (discount P G K).map E m (layer (squareAdmissible P hK) Δ j u) =
      layer (P.admissible hK) Δ j ((discount P G K).map E m u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [layer_succ,discount_win P hK hb,ih,layer_succ]


theorem discount_shell (hZ : ∀ j k, Regular ε (Z j k)) (j : ℕ) :
    (discount P G K).map (domain ε) m
      (layer (squareAdmissible P hK) Δ j
        (toGrid G (ENNReal.ofReal K) (square P) ε m
          (shellWave (square P) (integers G) m hZ (amp P) j))) =
      layer (P.admissible hK) Δ j (shellPath P G K m hZ j) := by
  rw [discount_layer P hK hb]
  congr 1
  refine Capped.ext fun i => ?_
  rw [discount_coeff,toGrid_coeff,shellPath_coeff P G K m hZ j (square P)]

theorem layer_shell_observe (hZ : ∀ j k, Regular ε (Z j k)) (j : ℕ)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    Capped.observe G (ENNReal.ofReal K) P.W m t x y
      (layer (P.admissible hK) Δ j (shellPath P G K m hZ j)) =
      ((eta G Δ 0 x * P.r t : ℝ):ℂ)^j * synth Z j x y := by
  refine (eval_layer (P.admissible hK) hb x t y j (shellPath P G K m hZ j)).trans ?_
  rw [Complex.ofReal_mul,mul_pow,mul_assoc]
  exact congrArg _ (shellPath_observe P G K m hZ j t x y)

theorem series_shell_observe (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ) (hp : 1 ≤ p)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    Capped.observe G (ENNReal.ofReal K) P.W m t x y
      (series (P.admissible hK) Δ p (shellPath P G K m hZ)) =
      polynomial p Z (eta G Δ 0 x * P.r t) x y -
        polynomial 1 Z (eta G Δ 0 x * P.r t) x y := by
  have hj : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [polynomial,polynomial,Finset.Icc_self,Finset.sum_singleton,hj,
    Finset.sum_insert (by simp),add_sub_cancel_left,series,map_sum]
  exact Finset.sum_congr rfl fun j _ => layer_shell_observe P hK hb hZ j t x y

end Allowance
end GsqgSingular.Carrier.Lift
