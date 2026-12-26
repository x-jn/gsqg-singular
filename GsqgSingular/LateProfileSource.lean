/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSnapshot
public import GsqgSingular.LateGraphCompare

@[expose] public section

/-!
# Source and graph norms on the moving clock

At the early times the allowance equals rₑ. It must be retained in
the trace of the graph correction, but can be dropped for the
absolute size of the discarded sources.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
namespace GsqgSingular.LateProfile.Lattice
open scoped LateGraph.Moving
open Horizontal Horizontal.Capped
open GraphLevel.Estimates LateGraph

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {E : Set ℝ} [CompactSpace E] {G : Grid} {K A B e : ℝ} {m i : ℕ}
  {P : Moving} {O : Observation E m H} {X : P.Paths G K E m}

theorem graph_weight (t : P.Time) (hx : (P.Z O).mass X ≤ A) :
    2^m * P.W.w t * ‖X‖ ≤ 2^m * P.jetCost m * A * P.allowance t := by
  have hh := (P.Z_compare O X).2.trans (mul_le_mul_of_nonneg_left hx (P.jetCost_pos m).le)
  refine (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by positivity : (0:ℝ) ≤ 2^m) (P.W.w_pos t).le)).trans_eq ?_
  change 2^m*P.allowance t*(P.jetCost m*A) = _
  ring

theorem source_weight (t : P.Time) (hx : P.Y O X ≤ A) :
    2^m * P.W.w t * ‖X‖ ≤ 2^m * P.workCost m * A * P.allowance t := by
  have hh := ((P.workMass_compare X).1.trans (P.work_le_Y O X)).trans
    (mul_le_mul_of_nonneg_left hx (P.workCost_pos m).le)
  refine (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by positivity : (0:ℝ) ≤ 2^m) (P.W.w_pos t).le)).trans_eq ?_
  change 2^m*P.allowance t*(P.workCost m*A) = _
  ring

theorem geometric_weight (t : P.Time) (h₀ : P.r₀ ≤ 1)
    (hcost : 2^m * P.workCost m ≤ B)
    (hx : P.Y O X ≤ (1/2:ℝ)^i * A) (ha : A ≤ 1) :
    2^m * P.W.w t * ‖X‖ ≤ B * (1/2:ℝ)^i := by
  have hh : P.allowance t ≤ 1 := by
    refine (P.allowance_mono t.property.2).trans ?_
    rw [P.allowance_late (neg_nonpos.mpr P.Spos.le)]
    simpa [Moving.r,Propagator.amplitude] using h₀
  have hx' := hx.trans (mul_le_of_le_one_right (by positivity) ha)
  refine (source_weight t hx').trans ?_
  have hp := P.workCost_pos m
  exact (mul_le_of_le_one_right (by positivity) hh).trans
    (mul_le_mul_of_nonneg_right hcost (by positivity))

variable {O₀ : Observation (VerticalJet.domain e) m H}
    {X₀ : P.Paths G K (VerticalJet.domain e) m} {f : Field} {t : P.Time}

theorem graph_bound (he : 0 < e) (he' : e ≤ 1/10) (hu : Realizes X₀ t f)
    (hx : (P.Z O₀).mass X₀ ≤ A) :
    Bounded (domain e) m (2^m * P.jetCost m * A * P.allowance t) f :=
  (fixed_bound he he' rfl hu).enlarge (graph_weight t hx)

theorem graph_early (he : 0 < e) (he' : e ≤ 1/10) (hu : Realizes X₀ t f)
    (hx : (P.Z O₀).mass X₀ ≤ A)
    (ht : (t:ℝ) ∈ P.I) :
    Bounded (domain e) m (2^m * P.jetCost m * A * P.re) f := by
  simpa only [P.allowance_early ht.2] using graph_bound he he' hu hx


open Propagator

/-- Freezing before taking the absolute sum retains the degree-dependent
vertical price. This avoids a factor B^(m+1) on the active amplitude. -/
theorem point_weight (P : Moving) (O : Observation E m H)
    (t : P.Time) (K k : ℝ) (u : C(P.Time,VerticalJet.Jet E m)) :
    P.allowance t *
      weight (fixed P.W t) (ENNReal.ofReal K) k (ContinuousMap.const _ (u t)) ≤
        P.w m t * (P.Z O).mode K k u := by
  have hf : weight (fixed P.W t) (ENNReal.ofReal K) k (ContinuousMap.const _ (u t)) ≤
      P.work K k u t := by
    refine Weights.envelope_le _ _ _ (P.work_nonneg ..) fun s => ?_
    rw [factor_eq]
    exact le_rfl
  apply le_trans (mul_le_mul_of_nonneg_left hf (P.allowance_pos _).le)
  rw [P.work_sum,Finset.mul_sum,GraphNorm.mode]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (discount_pos (P.Z O).large _).le ((P.Z O).energy.value_nonneg ..)))
      (P.w_pos _ _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have he := ((P.Z O).jet j).point_le K k u t
  rw [P.Z_jet,div_le_iff₀ (P.w_pos _ _),mul_comm _ (P.w j _)] at he
  rw [mul_div_cancel₀ _ (P.allowance_pos _).ne']
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (((P.Z O).jet j).value_nonneg ..)
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold Moving.w jetWeight
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.jet (Nat.succ_le_succ h))
    P.re_pos.le) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.ηinv (Nat.succ_le_succ h))
      (activeAmplitude_nonneg P.rpos.le _ _ _))

theorem freeze_weight (t : P.Time) (hx : (P.Z O).mass X ≤ A) :
    P.allowance t * ‖freeze t X‖ ≤ P.w m t * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (P.w_pos _ _).le)
  refine hasSum_le ?_ ((hasSum_weight (freeze t X)).mul_left (P.allowance t))
    (((P.Z O).summable X).hasSum.mul_left (P.w m t))
  intro j
  simp only [freeze,Capped.Finite.coefficient]
  exact point_weight P O t K _ _

theorem graph_active (he : 0 < e) (he' : e ≤ 1/10) (hu : Realizes X₀ t f)
    (hx : (P.Z O₀).mass X₀ ≤ A) :
    Bounded (domain e) m (2^m * P.w m t * A) f := by
  apply (hu.freeze.bound he he' rfl).enlarge
  change 2^m * P.allowance t * ‖freeze t X₀‖ ≤ _
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (freeze_weight t hx) (by positivity)

end GsqgSingular.LateProfile.Lattice
