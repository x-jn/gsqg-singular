/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticProduct

@[expose] public section

/-!
# Symmetry and continuity of the shear components
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

open scoped ComplexConjugate
namespace GsqgSingular.LateAnalytic
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateIteration LateGraph
open LateGraph.Moving.Stretch LateLipschitz

variable {G : Grid} {K ε α : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    {P : Moving} (w : Propagator.StripProfile α ε φ)

/-- Multiplication by the height, in the common norm. -/
def height (w : Propagator.StripProfile α ε φ) (I : Set ℝ) [CompactSpace I] (G : Grid) (m : ℕ) :
    Transform G 0 0 (LateIteration.uniform I) (LateIteration.uniform I) (domain ε) m m where
  symbol _ :=
    { toFun := pathProd (ContinuousMap.const I (w.heightJet m))
      map_add' := fun u v => ContinuousMap.ext fun t =>
        map_add (prodCLM (domain ε) m (w.heightJet m)) (u t) (v t)
      map_smul' := fun a u => ContinuousMap.ext fun t =>
        map_smul (prodCLM (domain ε) m (w.heightJet m)) a (u t) }
  cost := (2^(m+1)-1) * ‖w.heightJet m‖
  nonneg := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m+1))) (norm_nonneg _)
  bound j u := by
    have hc : 0 ≤ ((2:ℝ)^(m+1)-1) * ‖w.heightJet m‖ :=
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m+1))) (norm_nonneg _)
    refine Weights.envelope_le _ _ _ (mul_nonneg hc (weight_nonneg ..)) fun t => ?_
    have h := A_prod zero_le_one 0 (G.freq j) (w.heightJet m) (u t)
    rw [zero_add,A_zero_freq] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((atFreq (LateIteration.uniform I) 0 (G.freq j)).le_envelope (G.freq j) u t) hc)
    rw [mul_left_comm (((2:ℝ)^(m+1)-1) * ‖w.heightJet m‖)]
    exact mul_le_mul_of_nonneg_left h (Weights.factor_pos ..).le

def realClock (B : C(P.Time,ℝ)) : C(P.Time,ℂ) :=
  ⟨fun t => (B t:ℂ),Complex.continuous_ofReal.comp B.continuous⟩

theorem parity_shear (B : C(P.Time,ℝ)) {u : P.Paths G K (domain ε) m}
    (hu : Parity (-1) u) :
    Parity 1 ((Moving.vertical (Moving.shear w m B)).act G K u) := by
  constructor
  · intro j t y
    rw [shear_value,shear_value,hu.1,map_mul,Complex.conj_ofReal]
  · intro j t y
    have he := shear_value w B u (-j) t ⟨-y.val,band_neg y.property⟩
    refine he.trans ?_
    change ((B t * -y.val : ℝ):ℂ) * value 0 (coeff u (-j) t) (-y.val) = _
    rw [hu.2,one_mul,shear_value,mul_neg,Complex.ofReal_neg]
    ring

theorem pad_shear (I : Set ℝ) [CompactSpace I] (B : C(P.Time,ℝ))
    (u : P.Paths G K (domain ε) m) :
    pad I ((Moving.vertical (Moving.shear w m B)).act G K u) =
      clockMap G 0 (LateIteration.uniform I) (domain ε) m ((realClock B).comp (clamp I P))
        ((height w I G m).map (pad I u)) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  change _ = coeff ((clock G 0 (LateIteration.uniform I) (domain ε) m
    ((realClock B).comp (clamp I P))).map ((height w I G m).map (pad I u))) j t
  rw [pad_coeff,ContinuousMap.comp_apply,shear_coeff,clock_coeff,Transform.coefficient,pad_coeff]
  rfl


variable {Z : Type*} [TopologicalSpace Z] {P' : Z → Moving} {I : Set ℝ} [CompactSpace I]

theorem tracked_shear {B : ∀ z, C((P' z).Time,ℝ)} (hB : RealTracked I B)
    {u : ∀ z, (P' z).Paths G K (domain ε) m} (hu : Tracked I u) :
    Tracked I (fun z => (Moving.vertical (Moving.shear w m (B z))).act G K (u z)) := by
  unfold Tracked at *
  simp_rw [pad_shear]
  have hc : Continuous fun z => (realClock (B z)).comp (clamp I (P' z)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    unfold RealTracked at hB
    exact Complex.continuous_ofReal.comp ((hB.comp continuous_fst).eval continuous_snd)
  exact ((clockMap G 0 (LateIteration.uniform I) (domain ε) m).continuous.comp hc).clm_apply
    ((height w I G m).map.continuous.comp hu)

end GsqgSingular.LateAnalytic
