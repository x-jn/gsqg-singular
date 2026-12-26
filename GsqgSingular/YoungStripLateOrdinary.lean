/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateMoving
public import GsqgSingular.LateGraphEnergy

@[expose] public section

/-!
# The ordinary radius of the moving corrector
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open LateGraph (Observation Moving)
open scoped GsqgSingular.LateGraph.Moving
open Propagator (activeAmplitude activeAmplitude_nonneg amplitude_le)
open PacketBudget (cap)
open PreparedYoung (packetGrid)

namespace Late

/-- In the unweighted norm, the large jet constant B only multiplies
the value at the joining time. This keeps the ordinary radius independent
of an exponentially smaller joining allowance. -/
def ordinaryPrice (P : Moving) (m : ℕ) :=
  P.B^(m+1) * P.re + (P.η⁻¹)^(m+1) * P.r₀

theorem ordinaryPrice_pos (P : Moving) (m : ℕ) : 0 < ordinaryPrice P m :=
  add_pos (mul_pos (pow_pos P.Bpos _) P.re_pos)
    (mul_pos (pow_pos (inv_pos.mpr P.ηpos) _) P.rpos)

theorem jet_price (P : Moving) {j m : ℕ} (hj : j ≤ m) (t : P.Time) :
    P.w j t ≤ ordinaryPrice P m := by
  have ha : activeAmplitude P.r₀ P.h P.S t ≤ P.r₀ := by
    unfold activeAmplitude
    split
    · exact P.rpos.le
    · exact amplitude_le P.rpos.le P.growth t.property.2
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.jet (Nat.succ_le_succ hj)) P.re_pos.le)
    (mul_le_mul (pow_le_pow_right₀ P.ηinv (Nat.succ_le_succ hj)) ha
      (activeAmplitude_nonneg P.rpos.le _ _ _) (pow_nonneg (inv_nonneg.mpr P.ηpos.le) _))

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Grid} {K : ℝ} {ε C H l : ℝ}
    (P : Moving)

theorem mode_price (O : Observation E m F) (K k : ℝ) (u : C(P.Time,Jet E m)) :
    weight (uniform P.W) (ENNReal.ofReal K) k u ≤ ordinaryPrice P m * (P.Z O).mode K k u := by
  have hn := (ordinaryPrice_pos P m).le
  refine Weights.envelope_le _ _ _ (mul_nonneg hn ((P.Z O).mode_nonneg ..)) fun t => ?_
  rw [factor_eq,show (uniform P.W).w t = 1 from rfl,div_one]
  change Real.exp (P.radius t * _) * A 1 k (u t) ≤ _
  rw [Moving.A_components,Finset.mul_sum,LateGraph.GraphNorm.mode]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (LateGraph.discount_pos (P.Z O).large _).le
      ((P.Z O).energy.value_nonneg ..))) hn)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have he := ((P.Z O).jet j).point_le K k u t
  rw [P.Z_jet,div_le_iff₀ (P.w_pos _ _),mul_comm _ (P.w j t)] at he
  rw [← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right
    (jet_price P (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) t)
    (((P.Z O).jet j).value_nonneg ..))


theorem ordinary (O : Observation E m F) (u : P.Paths G K E m) :
    ‖(normalize G (ENNReal.ofReal K) P.W).map E m u‖ ≤
      ordinaryPrice P m * (P.Z O).mass u := by
  refine hasSum_le (fun j => ?_) (hasSum_weight _)
    (((P.Z O).summable u).hasSum.mul_left (ordinaryPrice P m))
  rw [normalize_coeff]
  exact mode_price P O _ _ _

theorem in_radius (O : Observation (domain ε) m F) {b : ℝ}
    {x u : Graph P.W ε C H l m} (hu : (P.Z O).mass u ≤ b)
    (hr : ‖plain P.W ε C H l m x‖ + ordinaryPrice P m * b ≤ 1/32) :
    ‖plain P.W ε C H l m (x+u)‖ ≤ 1/32 := by
  rw [map_add]
  exact (norm_add_le _ _).trans ((add_le_add le_rfl ((ordinary P O u).trans
    (mul_le_mul_of_nonneg_left hu (ordinaryPrice_pos _ _).le))).trans hr)

end Late
end GsqgSingular.YoungStrip

