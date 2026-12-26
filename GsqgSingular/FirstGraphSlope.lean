/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphPair
public import GsqgSingular.FirstGraphTangent

@[expose] public section

/-!
# A convergent tangent bound with the shifted gain

All constants are explicit. In particular no factor from the
small energy weight is paid on insertion into the leading pair.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

open Capped (convolutionMajor fiberSum)

variable (p : Scale) {G : Grid} {ε : ℝ} {M n : ℕ}
    {D : Family ε M} (R : D.TorusResponse p.W G.measure)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : Jet (domain ε) M →L[ℝ] H)
    {C d : ℝ}
    (hc : 0 ≤ C) (hι : Dominated ι C)
    (hτ : ∀ x, GraphKernel.tau D.q (value 0 x) = Real.sqrt 2 * ‖ι x‖)
    {w : p.Layer G ε M} {v : p.Layer G ε (2*M+1)}
    (hε : 0 < ε) (hε' : ε ≤ 1/10) (h : p.higher w v)
    (z : p.Layer G ε M) (i : Fin (n+2))

theorem bill_zero (G : Grid) : p.bill ι (0 : p.Layer G ε M) = 0 := by
  have hh (i : ℤ) := p.line_zero ι (0 : p.Layer G ε M) i
    (p.mode_zero (G := G) (E := domain ε) (M := M) i)
  simp only [bill,hh,tsum_zero]

include hc hι in
theorem continuous_bill (G : Grid) :
    Continuous (fun u : p.Layer G ε M => p.bill ι u) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨p.sourceCost M C,p.sourceCost_nonneg M hc⟩)
    ?_).continuous
  intro u v
  rw [Real.dist_eq,dist_eq_norm]
  change |p.bill ι u - p.bill ι v| ≤ p.sourceCost M C * ‖u-v‖
  have h₁ := p.bill_sub_le ι hc hι u v
  have h₂ := p.bill_sub_le ι hc hι v u
  rw [norm_sub_rev] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

def arity (M : ℕ) (n : ℕ) := ((n:ℝ)+2) * ((n:ℝ)+1)^M * (1/2)^n

def seriesCost (M : ℕ) : ℝ := ∑' n, arity M n

theorem seriesCost_nonneg (M : ℕ) : 0 ≤ seriesCost M :=
  tsum_nonneg fun _ => by unfold arity; positivity

theorem arity_sum (M : ℕ) : HasSum (arity M) (seriesCost M) := by
  have h (m : ℕ) := Series.summable_majorant m 1 zero_le_one
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  have hs : Summable (arity M) := by
    refine ((h (M+1)).add (h M)).congr fun n => ?_
    change 1 * ((n:ℝ)+1)^(M+1) * (1/2)^n + 1 * ((n:ℝ)+1)^M * (1/2)^n = arity M n
    unfold arity
    rw [pow_succ]
    ring
  exact hs.hasSum

theorem slope_sum (M : ℕ) (A X : ℝ) :
    HasSum (fun n : ℕ => ((n:ℝ)+2) * (A * ((n:ℝ)+1)^M * (1/2)^n * X))
      (seriesCost M * A * X) := by
  refine (((arity_sum M).mul_right A).mul_right X).congr_fun fun n => ?_
  unfold arity
  ring

def slope (D : Family ε M) (v a : p.Layer G ε (2*M+1)) :=
  seriesCost M * (p.pairSlope D v a + p.tailSlope D v)

theorem slope_nonneg (D : Family ε M) (v a : p.Layer G ε (2*M+1)) :
    0 ≤ p.slope D v a :=
  mul_nonneg (seriesCost_nonneg _) (add_nonneg (p.pairSlope_nonneg _ _ _) (p.tailSlope_nonneg _ _))

include hc hι hτ hε hε' h in
theorem tangent_bill {a : p.Layer G ε (2*M+1)} {b : p.Layer G ε M}
    (ha : p.Harmonic a) (hb : p.higher b a)
    (hw : 8 * ‖w‖ < 1) (hv : 8 * p.highNorm v ≤ 1/2)
    (z : p.Layer G ε M) :
    p.bill ι (p.tangent R w z) ≤ p.slope D v a * p.mass ι z := by
  exact tangent_bound R.plane.p (p.bill_zero ι G) (p.bill_add ι hc hι)
    (p.continuous_bill ι hc hι G) R.plane.nonlinear.one
    (R.plane.nonlinear.bounds.in_radius hw)
    (slope_sum M (p.pairSlope D v a + p.tailSlope D v) (p.mass ι z)) fun n i => p.insertion_bill R ι hc hι hτ hε hε' h z ha hb hv i

end GsqgSingular.FirstGraph.Scale
