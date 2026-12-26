/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationIntegral
public import GsqgSingular.LateIterationParity

@[expose] public section

/-!
# Lifting a selected derivative to a primitive

The primitive is obtained by division on each nonzero horizontal mode.
At horizontal mode zero it is the integral of the selected velocity.
The common cap is finite but its inverse mesh size is unrestricted.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open MeasureTheory
open WeightedStep (extend extend_on)
open scoped ComplexConjugate

variable {G : Grid} {m : ℕ} {K ε a : ℝ} {E : Set ℝ} [CompactSpace E]
    {P : Moving} {X : Type*} [TopologicalSpace X] {Q : X → Moving}

theorem value_integralPath (v : C(P.Time,Jet E m)) (t : P.Time) {y : ℝ} (hy : y ∈ E) :
    value 0 (P.integralPath v t) y = ∫ s in P.a..t.val, value 0 (extend v s) y := by
  simp only [value,Compactness.rep_of_mem _ hy]
  let L := (ContinuousMap.evalCLM ℂ (⟨y,hy⟩ : E)).comp (component E m 0)
  exact (L.intervalIntegral_comp_comm
    ((Propagator.zeroExtend_integrable v).intervalIntegrable :
      IntervalIntegrable (extend v) volume P.a t.val)).symm

variable {U D V : P.Paths G K (domain ε) m}

theorem zero_parity (h : Parity 1 D) (t : P.Time) (y : domain ε) :
    value 0 (P.integralPath (coeff D 0) t) y =
      conj (value 0 (P.integralPath (coeff D 0) t) y) ∧
    value 0 (P.integralPath (coeff D 0) t) (-(y:ℝ)) =
      value 0 (P.integralPath (coeff D 0) t) y := by
  rw [value_integralPath _ _ y.property,value_integralPath _ _ (band_neg y.property)]
  have ht : Ioc P.a t.val ⊆ Icc P.a 0 := Ioc_subset_Icc_self.trans
    (Icc_subset_Icc_right t.property.2)
  rw [intervalIntegral.integral_of_le t.property.1,
    intervalIntegral.integral_of_le t.property.1,← integral_conj]
  constructor
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [extend_on _ (ht hs)]
    simpa only [neg_zero] using h.1 0 ⟨s,ht hs⟩ y
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [extend_on _ (ht hs)]
    simpa only [neg_zero,one_mul] using h.2 0 ⟨s,ht hs⟩ y

theorem parity_primitive (hv : Parity (-1) V) (hd : Parity 1 D)
    (h : ∀ j, coeff U j = P.primitive (G.freq j) (coeff V j) (coeff D j)) :
    Parity 1 U := by
  constructor
  · intro j t y
    by_cases hj : j = 0
    · subst j
      simp only [neg_zero,h,Moving.primitive,G.freq_zero,↓reduceIte]
      exact (zero_parity hd t y).1
    have h₀ := freq_ne G hj
    rw [h,h,Moving.primitive,ite_eq_right (freq_ne G (neg_ne_zero.mpr hj)),Moving.primitive,
      ite_eq_right h₀,smul_apply,smul_apply,value_smul,value_smul,
      Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hv.1,G.freq_neg,LateGraph.symbol_neg,
      map_mul,map_inv₀]

  · intro j t y
    by_cases hj : j = 0
    · subst j
      simp only [neg_zero,h,Moving.primitive,G.freq_zero,↓reduceIte,one_mul]
      exact (zero_parity hd t y).2
    have hm : LateGraph.symbol (G.freq (-j)) = -LateGraph.symbol (G.freq j) := by
      rw [G.freq_neg,LateGraph.symbol,LateGraph.symbol,Complex.ofReal_neg,mul_neg]
    rw [h,h,Moving.primitive,ite_eq_right (freq_ne G (neg_ne_zero.mpr hj)),Moving.primitive,
      ite_eq_right (freq_ne G hj),smul_apply,smul_apply,value_smul,value_smul,
      Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hv.2,hm,inv_neg]
    ring

theorem tracked_primitive {u d v : ∀ x, (Q x).Paths G K E m}
    (ha : ∀ x, a ≤ (Q x).a) (hs : Continuous fun x => (Q x).a)
    (hv : Tracked (Icc a 0) v) (hd : Tracked (Icc a 0) d)
    (hz : ∀ x j, j ∉ band G K → coeff (u x) j = 0)
    (h : ∀ x j, coeff (u x) j =
      (Q x).primitive (G.freq j) (coeff (v x) j) (coeff (d x) j)) :
    Tracked (Icc a 0) u := by
  refine tracked_finite (band_finite _ _) hz fun j => ?_
  simp_rw [h,Moving.primitive]
  by_cases hj : G.freq j = 0
  · simp only [ite_eq_left hj]
    exact integral_continuous ha hs (hd.coefficient j)
  simp only [ite_eq_right hj]
  exact (continuous_const (y := (LateGraph.symbol (G.freq j))⁻¹)).smul (hv.coefficient j)

end GsqgSingular.LateIteration
