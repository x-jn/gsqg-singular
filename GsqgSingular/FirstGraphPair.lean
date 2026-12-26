/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphHomogeneous

@[expose] public section

/-!
# Isolating the two shifted terms of the leading harmonic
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

theorem second_input (u z : p.Layer G ε M) (i j : Fin 2) (hj : j ≠ i) :
    p.insert u z i = Function.update (fun _ => z) j u := by
  funext l
  unfold insert
  by_cases he : l = i
  · subst l
    rw [Function.update_self,Function.update_of_ne (Ne.symm hj)]
  have hl : l = j := by omega
  subst l
  rw [Function.update_self,Function.update_of_ne hj]

theorem pair_add (x y z : p.Layer G ε M) (i : Fin 2) :
    p.term R (x+y) z i = p.term R x z i + p.term R y z i := by
  obtain ⟨j,hj⟩ := exists_ne i
  rw [term,term,term,p.second_input _ _ _ j hj,p.second_input _ _ _ j hj,
    p.second_input _ _ _ j hj,ContinuousMultilinearMap.map_update_add]

def Harmonic (a : p.Layer G ε M) : Prop := ∀ j, |G.freq j| ≠ 1 → p.raw a j = 0

theorem harmonic_gain {a : p.Layer G ε (2*M+1)} (ha : p.Harmonic a) :
    p.Gain G 0 (p.highPrice a) (1/p.L) :=
  p.gain_pair G fun j hj => p.highPrice_zero a j (ha j hj)

variable {a : p.Layer G ε (2*M+1)} {b : p.Layer G ε M}
    (ha : p.Harmonic a) (hb : p.higher b a)

def pairSlope (D : Family ε M) (v a : p.Layer G ε (2*M+1)) :=
  p.unitSlope D * (1/p.L) * p.highNorm a +
    p.unitSlope D * p.L^4 * p.highNorm (v-a)

def tailSlope (D : Family ε M) (v : p.Layer G ε (2*M+1)) :=
  p.unitSlope D * p.L^4 * (16 * p.highNorm v^2)

theorem pairSlope_nonneg (D : Family ε M) (v a : p.Layer G ε (2*M+1)) :
    0 ≤ p.pairSlope D v a := by
  have hU := p.unitSlope_nonneg D
  have hL := p.pos
  have hA := p.highNorm_nonneg a
  have hV := p.highNorm_nonneg (v-a)
  unfold pairSlope
  positivity

theorem tailSlope_nonneg (D : Family ε M) (v : p.Layer G ε (2*M+1)) :
    0 ≤ p.tailSlope D v := by
  have hU := p.unitSlope_nonneg D
  unfold tailSlope
  positivity

include hc hι hτ hε hε' h ha hb in
theorem pair_bill (i : Fin 2) :
    p.bill ι (p.term R w z i) ≤ p.pairSlope D v a * p.mass ι z := by
  have h₁ := p.term_bill R ι hc hι hτ hε hε' hb z i le_rfl (p.harmonic_gain ha)
  have h₂ := p.term_bill R ι hc hι hτ hε hε' (p.higher_sub h hb) z i p.plain_ge
    (p.gain_plain G 0 (p.highPrice (v-a)))
  have hf : p.term R w z i = p.term R b z i + p.term R (w-b) z i := by
    simpa only [show b + (w-b) = w by rw [add_comm,sub_add_cancel]] using p.pair_add R b (w-b) z i
  rw [hf]
  refine (p.bill_add ι hc hι _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  simp only [pairSlope,Nat.cast_zero,zero_add,one_pow,pow_zero,pow_one,
    one_mul,mul_one,add_mul]

theorem geometric_tail {x : ℝ} (hx : 0 ≤ x) (hs : 8*x ≤ 1/2) (n : ℕ) :
    8^(n+1) * x^(n+1+1) ≤ (16*x^2) * (1/2)^(n+1) := by
  calc
    _ = 8*x^2 * (8*x)^n := by rw [mul_pow,pow_succ (8 : ℝ) n,pow_succ x (n+1),pow_succ x n]; ring
    _ ≤ 8*x^2 * (1/2)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

include hc hι hτ hε hε' h in
theorem tail_bill (hv : 8 * p.highNorm v ≤ 1/2) (n : ℕ) (i : Fin (n+1+2)) :
    p.bill ι (p.term R w z i) ≤ p.tailSlope D v *
      ((↑(n+1 : ℕ) : ℝ)+1)^M * (1/2)^(n+1) * p.mass ι z := by
  refine (p.term_bill R ι hc hι hτ hε hε' h z i p.plain_ge
    (p.gain_plain G _ _)).trans ?_
  have hU := p.unitSlope_nonneg D
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (geometric_tail (p.highNorm_nonneg v) hv n) (by positivity)) (p.mass_nonneg ι z)).trans_eq ?_
  unfold tailSlope
  ring

include hc hι hτ hε hε' h ha hb in
theorem insertion_bill (hv : 8 * p.highNorm v ≤ 1/2) (i : Fin (n+2)) :
    p.bill ι (p.term R w z i) ≤ (p.pairSlope D v a + p.tailSlope D v) *
      ((n:ℝ)+1)^M * (1/2)^n * p.mass ι z := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_pow,pow_zero,mul_one]
    exact (p.pair_bill R ι hc hι hτ hε hε' h z ha hb i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (p.tailSlope_nonneg D v))
        (p.mass_nonneg ι z))
  | succ n =>
    refine (p.tail_bill R ι hc hι hτ hε hε' h z hv n i).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (p.pairSlope_nonneg D v a))
        (by positivity)) (by positivity)) (p.mass_nonneg ι z)

end GsqgSingular.FirstGraph.Scale
