/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateMoving

@[expose] public section

/-!
# Reflection of capped graph coefficients and their analytic traces
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped MeasureTheory
open LateGraph (Moving)
open scoped ComplexConjugate

namespace Late

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {G : Grid} {K : ℝ≥0∞} {W : Weights Y} {m : ℕ} {ε : ℝ} {c : ℂ}
    {u v : Space G K W (domain ε) m}

/-- Central reflection, with sign −1 for a graph and +1 for a potential. -/
def Signed (c : ℂ) (u : Space G K W (domain ε) m) : Prop :=
  ∀ s y j, atom u s (flip y) (-j) = c * atom u s y j

theorem Signed.eval_eq (h : Signed c u) (s : Y) (y : domain ε) (x : ℝ) :
    eval G K W m (-x) s (flip y) u = c * eval G K W m x s y u := by
  rw [← (eval_hasSum u s (flip y) (-x)).tsum_eq,← (eval_hasSum u s y x).tsum_eq,
    ← (Equiv.neg ℤ).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun j => by rw [Equiv.neg_apply,phase_flip,h s y,mul_left_comm]

theorem signed_of_eval (h : ∀ s y x, eval G K W m (-x) s (flip y) u =
    c * eval G K W m x s y u) : Signed c u := by
  intro s y j
  rw [eval_inverse,eval_inverse]
  have he : Neg.neg ⁻¹' G.cell = G.cell := by
    ext x
    simp only [mem_preimage,Grid.cell,mem_Icc,← abs_le,abs_neg]
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    measurableEmbedding_neg (fun x => phase G (- -j) x * eval G K W m x s (flip y) u) G.cell
  rw [he] at hn
  simp only [phase_flip,h] at hn
  rw [← hn]
  simp_rw [mul_left_comm (phase G (-j) _) c]
  rw [integral_const_mul,mul_left_comm]


theorem Signed.add (hu : Signed c u) (hv : Signed c v) : Signed c (u+v) := by
  apply signed_of_eval
  intro s y x
  rw [map_add,map_add,hu.eval_eq,hv.eval_eq,mul_add]

theorem Signed.sub (hu : Signed c u) (hv : Signed c v) : Signed c (u-v) := by
  apply signed_of_eval
  intro s y x
  rw [map_sub,map_sub,hu.eval_eq,hv.eval_eq,mul_sub]

theorem Signed.smul (hu : Signed c u) (z : ℂ) : Signed c (z • u) := by
  apply signed_of_eval
  intro s y x
  rw [map_smul,map_smul,hu.eval_eq,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem signed_zero : Signed c (0 : Space G K W (domain ε) m) := by
  apply signed_of_eval
  intro s y x
  rw [map_zero,map_zero,mul_zero]

theorem Signed.project (hu : Signed c u) (A : Set ℤ) (ha : ∀ j, -j ∈ A ↔ j ∈ A) :
    Signed c ((Capped.project G K W A).map (domain ε) m u) := by
  intro s y j
  by_cases hj : j ∈ A
  · simp only [atom,project_coeff,Set.indicator_of_mem hj,Set.indicator_of_mem ((ha j).mpr hj)]
    exact hu s y j
  · simp only [atom,project_coeff,Set.indicator_of_notMem hj,
      Set.indicator_of_notMem (mt (ha j).mp hj),zero_apply,map_zero,mul_zero]


theorem MovingEstimates.even {X : Type*} [TopologicalSpace X] {P : Moving}
    {α C H T l D : ℝ} {a : X → Path} {τ : X → P.Time → Icc 0 T} {L U : X → P.Time → ℝ}
    {g : X → Graph P.W ε C H l m → Graph P.W ε C H l m}
    (h : MovingEstimates P ε α C H l D m a τ L U g) (z : X)
    {u : Graph P.W ε C H l m} (hu : ‖plain P.W ε C H l m u‖ ≤ 1/32)
    (ho : Signed (-1) u) : Signed 1 (g z u) := by
  intro s y j
  rw [one_mul]
  exact h.2.2.2.2.1 z u hu s y (fun j => (ho s y j).trans (neg_one_mul _)) j

end Late
end GsqgSingular.YoungStrip

