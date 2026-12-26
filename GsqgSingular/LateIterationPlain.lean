/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationPrices
public import GsqgSingular.LateLipschitzShift
public import GsqgSingular.LateAnalyticDefs
public import GsqgSingular.YoungStripLateAllowance

@[expose] public section

/-!
# Analytic smallness for both actual nonlinearities

The inner series uses a stretched horizontal derivative. The exterior
series uses the ordinary derivative. The same estimate controls both
with the time allowance removed and the full capped radius retained.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open LateGraph.Moving (Stretch)
open scoped LateGraph.Moving

variable {P : Moving} {G : Grid} {K R β : ℝ} {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (S : Stretch P) (O : Observation E m V)

abbrev external (u : P.Paths G K E m) :=
  (YoungStrip.Late.normalize G (ENNReal.ofReal K) P.W).map E m u

def PlainSmall (u : P.Paths G K E m) (r : ℝ) : Prop :=
  ‖S.toPlain u‖ ≤ r ∧ ‖external u‖ ≤ r

def JetBudget (m : ℕ) (R : ℝ) : Prop :=
  ∀ t : P.Time, (max 1 (S.lam t))^m * P.w m t ≤ R

theorem plain_point {k : ℝ} (v : C(P.Time,Jet E m)) (t : P.Time)
    (h : JetBudget S m R) :
    S.plainWork K k v t ≤ R * (P.Z O).mode K k v ∧
    LateLipschitz.multiplier P K k t * Horizontal.A 1 k (v t) ≤
      R * (P.Z O).mode K k v := by
  have hl : 1 ≤ max 1 (S.lam t) := le_max_left _ _
  have hd := LateLipschitz.free_full P O K k v t
  have hg := (P.Z O).mode_nonneg K k v

  constructor
  · have hh := Moving.A_compare hl (S.pos t).le zero_le_one
      (show S.lam t ≤ max 1 (S.lam t) * 1 by rw [mul_one]; exact le_max_right _ _) k (v t)
    refine (mul_le_mul_of_nonneg_left hh
      (LateLipschitz.multiplier_pos P K k t).le).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hd (pow_nonneg (zero_le_one.trans hl) _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h t) hg
  · exact hd.trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (P.w_pos _ _).le (one_le_pow₀ hl)).trans (h t)) hg)

theorem plain_mass (u : P.Paths G K E m) (hR : 0 ≤ R)
    (h : JetBudget S m R) :
    PlainSmall S u (R * (P.Z O).mass u) := by
  have hs := ((P.Z O).summable u).hasSum.mul_left R
  constructor
  · refine hasSum_le (fun j => ?_) (hasSum_weight _) hs
    rw [S.coeff_toPlain]
    refine S.plainWeight_le (mul_nonneg hR ((P.Z O).mode_nonneg ..)) fun t => ?_
    exact (plain_point S O _ t h).1
  · refine hasSum_le (fun j => ?_) (hasSum_weight _) hs
    rw [external,YoungStrip.Late.normalize_coeff]
    refine Weights.envelope_le _ _ _ (mul_nonneg hR ((P.Z O).mode_nonneg ..)) fun t => ?_
    rw [factor_eq,show (YoungStrip.Late.uniform P.W).w t = 1 from rfl,div_one]
    exact (plain_point S O _ t h).2

variable {S O} {u v z : P.Paths G K E m} {r s : ℝ}

theorem PlainSmall.mono (h : PlainSmall S u r) (hs : r ≤ s) :
    PlainSmall S u s := ⟨h.1.trans hs,h.2.trans hs⟩

theorem PlainSmall.add (hu : PlainSmall S u r) (hv : PlainSmall S v s) :
    PlainSmall S (u+v) (r+s) := by
  constructor
  · rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add hu.1 hv.1)
  · rw [external,map_add]
    exact (norm_add_le _ _).trans (add_le_add hu.2 hv.2)

theorem JetBudget.ball (h : JetBudget S m (P.L^β / 128))
    (hz : (P.Z O).mass z ≤ P.L^(-β)) : PlainSmall S z (1/128) := by
  have hp := Real.rpow_pos_of_pos P.Lpos β
  have hR : 0 ≤ P.L^β / 128 := by positivity
  refine (plain_mass S O z hR h).mono ((mul_le_mul_of_nonneg_left hz hR).trans_eq ?_)
  rw [Real.rpow_neg P.Lpos.le]
  field_simp

theorem JetBudget.perturb (h : JetBudget S m (P.L^β / 128))
    (hu : PlainSmall S u (1/64)) (hz : (P.Z O).mass (v-u) ≤ P.L^(-β)) :
    PlainSmall S v (1/32) := by
  have hp := hu.add (h.ball hz)
  rw [add_sub_cancel] at hp
  exact hp.mono (by norm_num)

theorem JetBudget.background (h : JetBudget S m (P.L^β / 128))
    (hf : PlainSmall S z (1/128)) (hu : PlainSmall S u (1/128))
    (hz : (P.Z O).mass (v-u) ≤ P.L^(-β)) :
    PlainSmall S (z+v) (1/32) := by
  exact h.perturb (O := O) ((hf.add hu).mono (by norm_num)) (by
    rw [add_sub_add_left_eq_sub]
    exact hz)

end GsqgSingular.LateIteration
