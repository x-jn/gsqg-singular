/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticDefs
public import GsqgSingular.LateIterationTracked

@[expose] public section

/-!
# Sharp extension estimates on the common parameter interval
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateIteration

variable (I : Set ℝ) [CompactSpace I] {G : Grid} {K ε : ℝ}
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {P : Moving}

def padLinear : P.Paths G K E m →ₗ[ℂ] Common I G E m where
  toFun := pad I
  map_add' := pad_add I
  map_smul' c u := by
    refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
    rw [RingHom.id_apply,pad_apply,coeff_smul,smul_apply,coeff_smul,
      smul_apply,pad_apply]

theorem norm_pad (u : P.Paths G K E m) : ‖pad I u‖ ≤ P.r₀ * ‖u‖ := by
  refine hasSum_le (fun j => ?_) (hasSum_weight _) ((hasSum_weight u).mul_left P.r₀)
  rw [pad_coeff]
  exact pad_weight I _ _

def padMap : P.Paths G K E m →L[ℂ] Common I G E m :=
  (padLinear I).mkContinuous P.r₀ (norm_pad I)

theorem pad_sum {ι : Type*} {f : ι → P.Paths G K E m} {v : P.Paths G K E m}
    (h : HasSum f v) : HasSum (fun i => pad I (f i)) (pad I v) :=
  (padMap I).hasSum h

variable (S : Stretch P)

theorem pad_ofPlain_weight (K k : ℝ) (u : C(P.Time,Jet E m)) :
    weight (uniform I) 0 k (u.comp (clamp I P)) ≤
      S.maxScale ^ m * weight S.plain (ENNReal.ofReal K) k u := by
  have hp := pow_nonneg S.nonneg m
  refine Weights.envelope_le _ _ _ (mul_nonneg hp (weight_nonneg ..)) fun t => ?_
  let s := clamp I P t
  rw [factor_eq]
  change Real.exp (0 * height 0 k) / 1 * A 1 k (u s) ≤ _
  rw [zero_mul, Real.exp_zero,div_one,one_mul]
  refine (S.to_one s k _).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (S.plainWork_le K k u s)) hp)
  exact le_mul_of_one_le_left (A_nonneg (S.pos s).le _ _)
    (Real.one_le_exp (mul_nonneg (P.W.ρ_nonneg s) (height_nonneg _ _)))

theorem pad_ofPlain (u : S.Plain G K E m) :
    ‖pad I (S.ofPlain u)‖ ≤ S.maxScale ^ m * ‖u‖ := by
  refine hasSum_le (fun j => ?_) (hasSum_weight _)
    ((hasSum_weight u).mul_left (S.maxScale ^ m))
  rw [pad_coeff,coeff_ofPlain]
  exact S.pad_ofPlain_weight I K _ _

theorem pad_Qterm_le (D : KernelData ε m) (n : ℕ) {u : P.Paths G K (domain ε) m}
    {L r : ℝ} (hL : S.maxScale ≤ L) (hu : ‖S.toPlain u‖ ≤ r) :
    ‖pad I (S.Qterm D n (fun _ => u))‖ ≤
      L ^ m * (D.cost * (↑(n+2) + 1 : ℝ)^m * (8*r)^(n+2)) := by
  let F := graph G S.plain D S.plain_le
  have hc := D.cost_nonneg
  have hL' := S.nonneg.trans hL
  refine (S.pad_ofPlain I _).trans (mul_le_mul (pow_le_pow_left₀ S.nonneg hL _)
    ?_ (norm_nonneg _) (by positivity))
  refine (((F.family (n+1)).operator (ENNReal.ofReal K)).le_opNorm
    (fun _ => S.toPlain u)).trans ?_
  rw [Fin.prod_const,mul_pow,← mul_assoc]
  exact mul_le_mul (((F.family (n+1)).operator_norm _).trans (F.bound (n+1)))
    (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity) (by positivity)

end GsqgSingular.LateGraph.Moving.Stretch
