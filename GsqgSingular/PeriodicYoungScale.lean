/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungReal

@[expose] public section

/-!
# Exact length-normalized Fourier coefficient on the rescaled torus
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology Pointwise
namespace GsqgSingular.PeriodicYoung

variable {α δ L y : ℝ} {f : Field}

def scaledTrace (α δ : ℝ) (f : Field) (n : ℤ) (y x : ℝ) :=
  Riesz.wave (δ*n) x * (potential α δ f (x,y):ℂ)

theorem scaledTrace_eq (α δ y : ℝ) (f : Field) (n : ℤ) (x : ℝ) :
    scaledTrace α δ f n y x =
      (δ^2)⁻¹ • (Riesz.wave n (δ*x) * (raw α f (δ*x,δ*y):ℂ)) := by
  simp only [scaledTrace,potential,Riesz.wave,Prod.smul_mk,smul_eq_mul,Complex.real_smul,
    Complex.ofReal_mul]
  ring_nf

theorem horizontal_cell (hδ : 0 < δ) (hL : δ * L = 2*π) :
    δ • Riesz.segment L = Icc (-π) π := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hδ.ne',Riesz.segment,mem_Icc,mem_Icc,← abs_le,
    ← abs_le,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hδ,inv_mul_le_iff₀ hδ,
    ← mul_div_assoc,hL]
  ring_nf

theorem coefficient (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hL : δ*L = 2*π) (hi : IntegrableOn f (source δ)) (hy : 1/2 ≤ |y|)
    (hy' : |y| ≤ 3/2) (n : ℤ)
    (hs : ∀ᵐ q ∂volume.restrict cell, f q ≠ 0 → |q.2| ≤ δ/8) :
    IntegrableOn (scaledTrace α δ f n y) (Riesz.segment L) ∧
      mode α δ f n y = L⁻¹ • ∫ x in Riesz.segment L, scaledTrace α δ f n y x := by
  let F (x : ℝ) := Riesz.wave n x * (raw α f (x,δ*y):ℂ)
  have hi' : IntegrableOn F (Icc (-π) π) := horizontal_integrable ha hb hδ hd hi hy hy' n hs
  have he : (Riesz.segment L).indicator (scaledTrace α δ f n y) =
      fun x => (δ^2)⁻¹ • (Icc (-π) π).indicator F (δ*x) := by
    funext x
    have ht : δ*x ∈ Icc (-π) π ↔ x ∈ Riesz.segment L := by
      rw [← horizontal_cell hδ hL,← smul_eq_mul,mem_smul_set_iff_inv_smul_mem₀ hδ.ne',
        inv_smul_smul₀ hδ.ne']
    by_cases hx : x ∈ Riesz.segment L
    · rw [indicator_of_mem hx,indicator_of_mem (ht.mpr hx),scaledTrace_eq]
    rw [indicator_of_notMem hx,indicator_of_notMem (mt ht.mp hx),smul_zero]
  have hj := ((integrable_indicator_iff measurableSet_Icc).mpr hi').comp_mul_left' hδ.ne'
  constructor
  · rw [← integrable_indicator_iff measurableSet_Icc,he]
    exact hj.smul ((δ^2)⁻¹:ℝ)
  have hconst : L⁻¹ * δ⁻¹ = (2*π)⁻¹ := by rw [← hL,mul_inv_rev]
  rw [mode_eq ha hb hδ hd hi hy hy' n hs]
  conv_rhs => rw [← integral_indicator measurableSet_Icc,he]
  rw [integral_smul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hδ),
    integral_indicator measurableSet_Icc,smul_comm L⁻¹,smul_smul L⁻¹ δ⁻¹,hconst]

end GsqgSingular.PeriodicYoung
