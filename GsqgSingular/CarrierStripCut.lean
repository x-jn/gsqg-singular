/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLocalization
public import GsqgSingular.CarrierStripDegree
public import GsqgSingular.CarrierStripExact

@[expose] public section

/-!
# The true omitted series after localization

The jth term is multiplied by the jth power of the cutoff before
summing. We identify the sum at the physical displacement, including
the spatially constant mode in the potential.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PreparedYoung.Packet PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

namespace Allowance
variable {α ε ω μ B c C : ℝ} {p : ℕ} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (hK : 0 ≤ K) (Δ : ℝ) (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)

def cutTerm (i : ℕ) :=
  layer (P.admissible hK) Δ (i+(p+1)) (shellPath P G K m (s.potential H) (i+(p+1)))

def cutError := ∑' i, cutTerm P G K m hK Δ s H i

def squareTerm (i : ℕ) :=
  layer (squareAdmissible P hK) Δ (i+(p+1))
    (toGrid G (ENNReal.ofReal K) (square P) ε m
      (omitted (square P) (integers G) m s H (amp P) i))

variable (hb : CutBound G Δ 0 m K P.base B c)
include hb

theorem discount_term (i : ℕ) :
    (discount P G K).map (domain ε) m (squareTerm P G K m hK Δ s H i) =
      cutTerm P G K m hK Δ s H i :=
  discount_shell P hK hb (s.potential H) (i+(p+1))

theorem squareTerm_norm (hB : 0 ≤ B) (i : ℕ) :
    ‖squareTerm P G K m hK Δ s H i‖ ≤
      markedMass (B*Real.log 2) (square P) (integers G) m s H (amp P) i := by
  have hl : 0 ≤ B*Real.log 2 := mul_nonneg hB (Real.log_nonneg (by norm_num))
  refine (norm_layer (squareAdmissible P hK) hb hB (i+(p+1)) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (toGrid_norm _) (pow_nonneg hl _)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (pow_nonneg hl _)
      (le_add_of_nonneg_right (Nat.cast_nonneg _))) (norm_nonneg _)


theorem cut_bound (hB : 0 ≤ B)
    (hs : Summable (markedMass (B*Real.log 2) (square P) (integers G) m s H (amp P)))
    (hu : ∑' i, markedMass (B*Real.log 2) (square P) (integers G) m s H (amp P) i ≤ C) :
    HasSum (cutTerm P G K m hK Δ s H) (cutError P G K m hK Δ s H) ∧
    ‖cutError P G K m hK Δ s H‖ ≤ P.r₀ * C ∧
    P.sliceMass P.I (cutError P G K m hK Δ s H) ≤ P.re * C := by
  let F := squareTerm P G K m hK Δ s H
  let U := ∑' i, F i
  have hm := squareTerm_norm P G K m hK Δ s H hb hB
  have hv : Summable (fun i => ‖F i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hm hs
  have hh : ‖U‖ ≤ C := (norm_tsum_le_tsum_norm hv).trans ((hv.tsum_le_tsum hm hs).trans hu)
  have he : HasSum (cutTerm P G K m hK Δ s H) ((discount P G K).map (domain ε) m U) :=
    (((discount P G K).map (domain ε) m).hasSum hv.of_norm.hasSum).congr_fun
      (fun i => (discount_term P G K m hK Δ s H hb i).symm)
  rw [cutError,he.tsum_eq]
  exact ⟨he,(discount_norm P U).trans (mul_le_mul_of_nonneg_left hh P.rpos.le),
    (discount_slice P U).trans (mul_le_mul_of_nonneg_left hh P.re_pos.le)⟩

theorem cut_observe
    (hs : HasSum (cutTerm P G K m hK Δ s H) (cutError P G K m hK Δ s H))
    (ht : ∀ t : P.Time, ∀ x, Taylor α ε ω φ p Z (eta G Δ 0 x * P.r t))
    (t : P.Time) (x : ℝ) (y : domain ε) :
    Capped.observe G (ENNReal.ofReal K) P.W m t x y (cutError P G K m hK Δ s H) =
      (potentialChange α ω φ p Z (eta G Δ 0 x * P.r t) x y:ℂ) -
        polynomial p (bundle α ε ω φ p Z) (eta G Δ 0 x * P.r t) x y :=
  ((Capped.observe G (ENNReal.ofReal K) P.W m t x y).hasSum hs).unique
    ((ht t x x y y.property).congr_fun
      fun i => layer_shell_observe P hK hb (s.potential H) (i+(p+1)) t x y)

end Allowance
end GsqgSingular.Carrier.Lift
