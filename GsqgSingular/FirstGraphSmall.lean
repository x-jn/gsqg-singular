/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphMargins
public import GsqgSingular.FirstGraphSlope
public import GsqgSingular.FirstGraphSelect

@[expose] public section

/-!
# Concrete sufficient conditions for a correction

Only the leading harmonic needs the shifted gain. All other terms
pay the full possible loss on resonant inputs.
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

def kernelUnit (D : Family ε M) := ((M:ℝ)+2) * slotCost D 0

theorem kernelUnit_nonneg (D : Family ε M) : 0 ≤ kernelUnit D :=
  mul_nonneg (by positivity) (slotCost_nonneg _ _)

theorem small_slope {a : p.Layer G ε (2*M+1)} {X Y Z κ : ℝ}
    (D : Family ε M) (hκ : 0 ≤ κ)
    (hx : p.highNorm a ≤ X * p.L^(-78:ℝ))
    (hy : p.highNorm (v-a) ≤ Y * p.L^2 * (p.L^(-78:ℝ))^2) (hy₀ : 0 ≤ Y)
    (hz : p.highNorm v ≤ Z * p.L^(-78:ℝ))
    (hL : 8 * (κ * (seriesCost M * (kernelUnit D * (X + Y + 16*Z^2)))) ≤ p.L) :
    κ * p.slope D v a ≤ 1/8 := by
  have hu : p.unitSlope D = p.L^78 * kernelUnit D := by
    rw [unitSlope,priceFactor,kernelUnit,mul_assoc]
  rw [slope,pairSlope,tailSlope,hu]
  have hb := slot_margin p.one_le (kernelUnit_nonneg D) hx hy hy₀ hz (p.highNorm_nonneg v)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (seriesCost_nonneg M)) hκ).trans ?_
  rw [← mul_assoc (seriesCost M) _ (1/p.L),← mul_assoc κ _ (1/p.L),← div_eq_mul_one_div,
    div_le_div_iff₀ p.pos (by norm_num)]
  linarith only [hL]

theorem small_step {κ b e₀ : ℝ} {a : p.Layer G ε (2*M+1)}
    {Y : ℝ} (hY : 1 ≤ Y) (hb : 0 ≤ b) (hs : p.L^159 * Y^2 * b ≤ 1/128)
    (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hκ' : κ ≤ p.L)
    (hl : p.lowerCost M ≤ Y) (hu : p.sourceCost M C ≤ p.L^157)
    (hQ : expansionCost D (1/32) ≤ p.L) (hP : periodicCost D (1/32) ≤ b^2)
    (he : e₀ ≤ b^2) (hd : κ * p.slope D v a ≤ 1/8) :
    κ * (p.slope D v a + p.remainderCost D C (1/32) b e₀) ≤ 1/4 :=
  reserve_step p.one_le hY hb hs hκ' hu hκ (p.sourceCost_nonneg _ hC) hl
    (p.lowerCost_pos M).le he hP hQ hd

theorem low_cost {lo : ℝ} (hlo : 0 < lo) (hh : lo ≤ p.l) (M : ℕ) :
    p.highFactor M ≤ ((M:ℝ)+1) * (1+lo⁻¹)^M := by
  have hl := p.freq
  unfold highFactor
  gcongr

theorem source_margin {lo : ℝ} (hlo : 0 < lo) (hh : lo ≤ p.l) (hC : 0 ≤ C) (M : ℕ)
    (hr : p.r = 1/p.L^78)
    (hL : (C + ((M:ℝ)+1)) * (1+lo⁻¹)^M ≤ p.L) :
    p.sourceCost M C ≤ p.L^157 := by
  have hl := p.freq
  have hl' := p.pos
  rw [sourceCost,upperCost,unitCost,hr,one_div,div_inv_eq_mul]
  calc
    _ = p.L^156 * ((C + ((M:ℝ)+1)) * (1+p.l⁻¹)^M) := by ring
    _ ≤ p.L^156 * p.L := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ hL
      gcongr
    _ = _ := by ring

end GsqgSingular.FirstGraph.Scale
