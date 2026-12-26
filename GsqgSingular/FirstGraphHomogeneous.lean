/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphFiber

@[expose] public section

/-!
# The cost of one differentiated homogeneous term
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

theorem slotCost_arity (D : Family ε M) (n : ℕ) :
    slotCost D n ≤ slotCost D 0 * ((n:ℝ)+1)^M * 8^n := by
  have he : Capped.Strong.kernelCost D.toKernelData (n+2) =
      Capped.Strong.kernelCost D.toKernelData (0+2) * 8^n := by
    rw [Capped.Strong.kernelCost,Capped.Strong.kernelCost,Nat.zero_add,pow_add]
    ring
  unfold slotCost
  rw [he,Nat.cast_zero,zero_add]
  have hh : ((n:ℝ)+3)^M ≤ (3*((n:ℝ)+1))^M :=
    pow_le_pow_left₀ (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) n]) _
  refine (mul_le_mul_of_nonneg_right hh (mul_nonneg
    (Capped.Strong.kernelCost_nonneg _ _) (by positivity))).trans_eq ?_
  rw [mul_pow]
  ring

def highNorm (v : p.Layer G ε (2*M+1)) := p.highFactor M * ‖v‖

theorem highNorm_nonneg (v : p.Layer G ε (2*M+1)) : 0 ≤ p.highNorm v :=
  mul_nonneg (p.highFactor_pos _).le (norm_nonneg _)

def priceFactor (M : ℕ) := p.L^78 * ((M:ℝ)+2)

theorem priceFactor_nonneg (M : ℕ) : 0 ≤ p.priceFactor M :=
  mul_nonneg (pow_nonneg p.pos.le _) (by positivity)

theorem charge_le (hd : 1/p.L ≤ d) : 1/p.L^37 ≤ d :=
  (one_div_le_one_div_of_le p.pos
    (by simpa using pow_le_pow_right₀ p.one_le (by decide : 1 ≤ 37))).trans hd

include hc hι hτ hε hε' h in
theorem line_bucket (hd : 1/p.L ≤ d) (hg : p.Gain G n (p.highPrice v) d) (j : ℤ) :
    p.line ι (p.term R w z i) j ≤ p.priceFactor M * d * p.bucket ι D v z i j := by
  have hL := p.pos
  have hd₀ : 0 ≤ d := (by positivity : 0 ≤ 1/p.L).trans hd
  have hb := p.bucket_nonneg ι D v z i j
  have he := p.energy_bucket R ι hc hι hτ hε hε' h z i hd₀ hg j
  have hj := Finset.sum_le_sum (s := Finset.range (M+1)) fun r hr =>
    p.jet_bucket R ι hc hι hε hε' h z i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hj
  push_cast at hj
  rw [line,price,a,mul_zero,add_zero,mul_left_comm,priceFactor]
  unfold aj
  rw [← Finset.mul_sum,mul_left_comm (1 / p.L^37)]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hj (by positivity)).trans
      (mul_le_mul_of_nonneg_right (p.charge_le hd) (by positivity))) (by positivity))).trans_eq ?_
  ring

def unitSlope (D : Family ε M) := p.priceFactor M * slotCost D 0

theorem unitSlope_nonneg (D : Family ε M) : 0 ≤ p.unitSlope D :=
  mul_nonneg (p.priceFactor_nonneg _) (slotCost_nonneg _ _)

include hc hι hτ hε hε' h in
theorem term_bill (hd : 1/p.L ≤ d) (hg : p.Gain G n (p.highPrice v) d) :
    p.bill ι (p.term R w z i) ≤
      p.unitSlope D * d * ((n:ℝ)+1)^M * (8^n * p.highNorm v^(n+1)) * p.mass ι z := by
  have hL := p.pos
  have hd₀ : 0 ≤ d := (by positivity : 0 ≤ 1/p.L).trans hd
  have ht := hasSum_le (p.line_bucket R ι hc hι hτ hε hε' h z i hd hg)
    (p.price_bounds ι hc hι (p.term R w z i)).1.hasSum
    ((p.bucket_sum ι hc hι D v z i).mul_left (p.priceFactor M * d))
  refine ht.trans ?_
  have hm := p.mass_nonneg ι z
  have hc' := p.highNorm_nonneg v
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (slotCost_arity D n)
    (mul_nonneg hm (pow_nonneg hc' _))) (mul_nonneg (p.priceFactor_nonneg _) hd₀)).trans_eq ?_
  unfold unitSlope highNorm
  ring

theorem plain_ge : 1/p.L ≤ p.L^4 :=
  (one_div_le_one_div_of_le zero_lt_one p.one_le).trans
    (one_div_one.trans_le (one_le_pow₀ p.one_le))

end GsqgSingular.FirstGraph.Scale
