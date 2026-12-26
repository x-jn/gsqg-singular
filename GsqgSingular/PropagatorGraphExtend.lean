module

public import GsqgSingular.PropagatorGraphSpace

@[expose] public section

/-! # Constant extension of graph paths to the full moving interval

First control the underlying Banach space map at a fixed cap. The
sharper result for paths whose initial data have bounded support is
proved directly on the graph probes, so its bound is independent of
the equivalence constants between norms.
-/

noncomputable section
namespace GsqgSingular.Propagator.GraphExtension

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving Observation)
open scoped ENNReal LateGraph.Moving

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable (P : Moving) {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {G : Grid} {K R k : ℝ}

def full : Moving :=
  { P with a := -(P.Q^2), start := le_rfl, early := P.start.trans P.early }

def clamp : C((full P).Time,P.Time) :=
  ⟨fun t => ⟨max t.val P.a,le_max_right _ _,max_le t.property.2 P.interval⟩,
    by fun_prop⟩

def left : P.Time := ⟨P.a,left_mem_Icc.mpr P.interval⟩

theorem clamp_eq (t : (full P).Time) (ht : P.a ≤ t.val) : (clamp P t).val = t.val :=
  max_eq_left ht

theorem clamp_left (t : (full P).Time) (ht : t.val ≤ P.a) : clamp P t = left P :=
  Subtype.ext (max_eq_right ht)

theorem allowance_eq (t : (full P).Time) :
    (full P).allowance t = P.allowance (clamp P t) := by
  change P.r (max t.val (-P.S)) = P.r (max (max t.val P.a) (-P.S))
  rw [max_assoc,max_eq_right P.early]

theorem radius_factor (t : (full P).Time) {d : ℝ} (hd : 0 ≤ d) (hb : d ≤ R) :
    Real.exp ((full P).radius t * d) ≤
      Real.exp (P.base*R) * Real.exp (P.radius (clamp P t)*d) := by
  refine (Real.exp_le_exp.mpr (mul_le_mul ((full P).radius_bounds t).2 hb
    hd P.base_pos.le)).trans ?_
  exact le_mul_of_one_le_right (Real.exp_pos _).le
    (Real.one_le_exp (mul_nonneg (P.W.ρ_nonneg _) hd))

theorem weight_bound (hK : 0 ≤ K) (k : ℝ) (u : C(P.Time,Jet E M)) :
    weight (full P).W (ENNReal.ofReal K) k (u.comp (clamp P)) ≤
      Real.exp (P.base*K) * weight P.W (ENNReal.ofReal K) k u := by
  apply (full P).weight_le (mul_nonneg (Real.exp_pos _).le (weight_nonneg ..))
  intro t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.work_le K k u (clamp P t))
    (Real.exp_pos _).le)
  have he := radius_factor P t (height_nonneg (ENNReal.ofReal K) k)
    (show height (ENNReal.ofReal K) k ≤ K by
      rw [height_finite hK]; exact min_le_right _ _)
  rw [Moving.work,Moving.work,allowance_eq,← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (P.allowance_pos _).le)
    (A_nonneg zero_le_one _ _)

theorem finite (hK : 0 ≤ K) (u : P.Paths G K E M) :
    Capped.Finite G (ENNReal.ofReal K) (full P).W
      (fun j => (coeff u j).comp (clamp P)) :=
  Summable.of_nonneg_of_le (fun _ => weight_nonneg ..) (fun _ => weight_bound P hK _ _)
    ((hasSum_weight u).summable.mul_left (Real.exp (P.base*K)))

theorem bound (hK : 0 ≤ K) (u : P.Paths G K E M) :
    ‖(finite P hK u).toSpace‖ ≤ Real.exp (P.base*K) * ‖u‖ := by
  rw [Capped.Finite.norm]
  exact hasSum_le (fun _ => weight_bound P hK _ _) (Summable.hasSum (finite P hK u))
    ((hasSum_weight u).mul_left (Real.exp (P.base*K)))

def linear (G : Grid) (hK : 0 ≤ K) (E : Set ℝ) [CompactSpace E] (M : ℕ) :
    P.Paths G K E M →ₗ[ℂ] (full P).Paths G K E M where
  toFun u := (finite P hK u).toSpace
  map_add' x y := by
    refine Capped.ext fun j => ?_
    rw [coeff_add,Capped.Finite.coefficient,Capped.Finite.coefficient,
      Capped.Finite.coefficient,coeff_add]
    rfl
  map_smul' z x := by
    refine Capped.ext fun j => ?_
    rw [coeff_smul,Capped.Finite.coefficient,Capped.Finite.coefficient,
      coeff_smul,RingHom.id_apply]
    rfl

def extend (G : Grid) (hK : 0 ≤ K) (E : Set ℝ) [CompactSpace E] (M : ℕ) :
    P.Paths G K E M →L[ℂ] (full P).Paths G K E M :=
  (linear P G hK E M).mkContinuous (Real.exp (P.base*K)) (bound P hK)

theorem norm_extend (G : Grid) (hK : 0 ≤ K) (E : Set ℝ) [CompactSpace E] (M : ℕ) :
    ‖extend P G hK E M‖ ≤ Real.exp (P.base*K) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (bound P hK)

theorem coeff_extend (hK : 0 ≤ K) (u : P.Paths G K E M) (j : ℤ) :
    coeff (extend P G hK E M u) j = (coeff u j).comp (clamp P) :=
  congrFun (finite P hK u).coefficient j

end GsqgSingular.Propagator.GraphExtension
