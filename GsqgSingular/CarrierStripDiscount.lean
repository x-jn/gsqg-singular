/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLatePaths
public import GsqgSingular.Horizontal.LatticeProjection

@[expose] public section

/-!
# Changing the time weight without changing the cutoff

The loss is r₀ in the global norm and rₑ on the early interval,
independently of the spatial cap.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph Propagator
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

namespace Allowance
variable {ε K : ℝ} {m : ℕ} {E : Set ℝ} [CompactSpace E] {G : Capped.Grid}
    (P : LateGraph.Moving)

theorem squareAdmissible (hK : 0 ≤ K) : Admissible (square P) K P.base :=
  ⟨hK,P.base_pos.le,fun _ => le_rfl,fun t => (P.radius_bounds t).2⟩

abbrev Squared (G : Capped.Grid) (K : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  Capped.Space G (ENNReal.ofReal K) (square P) E m

def discount (G : Capped.Grid) (K : ℝ) :
    Capped.Mask G (ENNReal.ofReal K) (ENNReal.ofReal K) (square P) P.W where
  scalar _ := 1
  cost := P.r₀
  nonneg := P.rpos.le
  scale _ := le_rfl
  factor i t := by
    rw [norm_one,one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (allowance_upper P t)
      ((Capped.atFreq (square P) (ENNReal.ofReal K) (G.freq i)).factor_pos _ _).le)
    rw [Capped.factor_eq,Capped.factor_eq]
    change Real.exp (P.radius t * _) / P.allowance t ≤
      P.allowance t * (Real.exp (P.radius t * _) / P.allowance t ^ 2)
    have ha := P.allowance_pos t
    field_simp; exact le_rfl

theorem discount_coeff (u : Squared P G K E m) (i : ℤ) :
    Capped.coeff ((discount P G K).map E m u) i = Capped.coeff u i := by
  rw [Capped.Mask.coefficient]
  exact one_smul ℂ _

theorem discount_norm (u : Squared P G K E m) :
    ‖(discount P G K).map E m u‖ ≤ P.r₀ * ‖u‖ :=
  (discount P G K).sum_bound u

theorem discounted_work (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :
    P.work K k u t ≤ P.allowance t * Capped.weight (square P) (ENNReal.ofReal K) k u := by
  have hx := (Capped.atFreq (square P) (ENNReal.ofReal K) k).le_envelope k u t
  rw [Capped.factor_eq] at hx
  change Real.exp (P.radius t * Capped.height (ENNReal.ofReal K) k) / P.allowance t^2 *
    A 1 k (u t) ≤ _ at hx
  rw [div_mul_eq_mul_div,div_le_iff₀' (sq_pos_of_pos (P.allowance_pos _))] at hx
  rw [Moving.work,div_mul_eq_mul_div,div_le_iff₀' (P.allowance_pos _),← mul_assoc,← sq]
  exact hx

theorem discount_slice (u : Squared P G K E m) :
    P.sliceMass P.I ((discount P G K).map E m u) ≤ P.re * ‖u‖ := by
  refine hasSum_le ?_ (P.slice_summable P.I _).hasSum ((Capped.hasSum_weight u).mul_left P.re)
  intro i
  rw [discount_coeff]
  apply P.slice_le (mul_nonneg P.re_pos.le (Capped.weight_nonneg ..))
  intro t ht
  exact (discounted_work P K (G.freq i) _ t).trans_eq (by rw [P.allowance_early ht.2])

end Allowance
end GsqgSingular.Carrier.Lift
