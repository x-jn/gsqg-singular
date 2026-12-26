/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticPad
public import GsqgSingular.Horizontal.LatticeTime

@[expose] public section

/-!
# Multiplication by a continuously varying scalar clock
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateIteration LateGraph
open LateGraph.Moving.Stretch

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {J : ℝ≥0∞} {W : Weights T} {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {K : ℝ} {P : Moving} {I : Set ℝ} [CompactSpace I]

def clockLinear (G : Grid) (J : ℝ≥0∞) (W : Weights T)
    (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    C(T,ℂ) →ₗ[ℂ] (Space G J W E m →L[ℂ] Space G J W E m) where
  toFun c := (clock G J W E m c).map
  map_add' c d := by
    refine ContinuousLinearMap.ext fun v => Capped.ext fun j => ContinuousMap.ext fun t => ?_
    rw [add_apply,coeff_add,add_apply,
      clock_coeff,clock_coeff,clock_coeff,add_apply,add_smul]
  map_smul' a c := by
    refine ContinuousLinearMap.ext fun v => Capped.ext fun j => ContinuousMap.ext fun t => ?_
    rw [RingHom.id_apply,smul_apply,coeff_smul,smul_apply,
      clock_coeff,clock_coeff,smul_apply,smul_eq_mul,mul_smul]

def clockMap (G : Grid) (J : ℝ≥0∞) (W : Weights T)
    (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    C(T,ℂ) →L[ℂ] (Space G J W E m →L[ℂ] Space G J W E m) :=
  (clockLinear G J W E m).mkContinuous 1 fun c =>
    ((clock G J W E m c).norm_map).trans_eq (one_mul _).symm

theorem pad_clock (I : Set ℝ) [CompactSpace I]
    (u : P.Paths G K E m) (c : C(P.Time,ℂ)) :
    pad I ((clock G (ENNReal.ofReal K) P.W E m c).map u) =
      clockMap G 0 (LateIteration.uniform I) E m (c.comp (clamp I P)) (pad I u) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  change _ = coeff ((clock G 0 (LateIteration.uniform I) E m
    (c.comp (clamp I P))).map (pad I u)) j t
  rw [pad_coeff,ContinuousMap.comp_apply,clock_coeff,clock_coeff,pad_coeff]
  rfl


variable {Z : Type*} [TopologicalSpace Z] {P' : Z → Moving}
    {u : ∀ z, (P' z).Paths G K E m}

def RealTracked (I : Set ℝ) (c : ∀ z, C((P' z).Time,ℝ)) :=
  Continuous fun z => (c z).comp (clamp I (P' z))

omit [CompactSpace I] in
theorem realTracked_sub {c d : ∀ z, C((P' z).Time,ℝ)}
    (hc : RealTracked I c) (hd : RealTracked I d) :
    RealTracked I (fun z => c z - d z) := by
  unfold RealTracked at *
  exact hc.sub hd

theorem tracked_clock (hu : Tracked I u) {c : ∀ z, C((P' z).Time,ℂ)}
    (hc : Continuous fun z => (c z).comp (clamp I (P' z))) :
    Tracked I (fun z => (clock G (ENNReal.ofReal K) (P' z).W E m (c z)).map (u z)) := by
  unfold Tracked at *
  simp_rw [pad_clock]
  exact ((clockMap G 0 (LateIteration.uniform I) E m).continuous.comp hc).clm_apply hu

theorem tracked_smul (hu : Tracked I u) (c : ℂ) :
    Tracked I (fun z => c • u z) := by
  unfold Tracked at *
  refine ((continuous_const (y := c)).smul hu).congr fun z => ?_
  exact (map_smul (padMap I) c (u z)).symm

end GsqgSingular.LateAnalytic
