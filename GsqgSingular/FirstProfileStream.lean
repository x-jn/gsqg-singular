/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileFourier
public import GsqgSingular.GraphLevelScale

@[expose] public section

/-!
# Physical streams before the persistence argument

The Fourier representation of the self potential is justified as
soon as the scalar Fourier series converges absolutely. Its C¹
regularity can therefore be read off from the graph potential.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel Synthesis
open scoped Real ContDiff

variable {α L a δ : ℝ} {G f w : Field}

theorem inversion_sum (hf : Continuous f) (hp : Periodic f)
    (hs : Summable fun k => ‖fourier f k‖) (x : Point) :
    HasSum (fun k => fourier f k * basis k x) (f x : ℂ) := by
  have hsum : Summable fun k => fourier f k * basis k x :=
    hs.of_norm_bounded (fun k => by rw [norm_mul,basis_norm,mul_one])
  have he : series (fourier f) x = (f x : ℂ) := by
    rw [← realSeries_eq (fourier_symmetric _),inversion hf hp hs]
  exact he ▸ (show HasSum (fun k => fourier f k * basis k x) (series (fourier f) x)
    from hsum.hasSum)

theorem synthesize (hG : TorusKernel α G) (hf : Continuous f) (hp : Periodic f)
    (hb : Summable fun k => ‖fourier f k‖) (x : Point) :
    (∫ q in cell, G q * f (x-q)) = Synthesis.potential α f x := by
  let F (k : Mode) (q : Point) := (G q : ℂ) * (fourier f k * basis k (x-q))
  have hI : IntegrableOn (fun q => (G q : ℂ)) cell :=
    (hG.locally.integrableOn_isCompact isCompact_Icc).ofReal
  have hi (k : Mode) : Integrable (F k) (volume.restrict cell) :=
    hI.mul_continuousOn (continuous_const.mul
      ((basis_smooth k).continuous.comp (continuous_const.sub continuous_id))).continuousOn
      isCompact_Icc
  have hs : Summable (fun k => ∫ q in cell, ‖F k q‖) := by
    simp only [F,norm_mul,basis_norm,mul_one,integral_mul_const]
    exact hb.mul_left _
  have ht (q : Point) : (∑' k, F k q) = ((G q * f (x-q) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    exact ((inversion_sum hf hp hb (x-q)).mul_left (G q : ℂ)).tsum_eq
  have hterm (k : Mode) :
      (∫ q in cell, F k q) = (symbol α k : ℂ) * fourier f k * basis k x := by
    have he : F k = fun q => ((G q : ℂ) * Shift.phase k q) * (fourier f k * basis k x) := by
      funext q
      unfold F
      rw [PV.basis_sub]
      ring
    rw [he,integral_mul_const,hG.multiplier]
    ring
  have hsym : Symmetric (fun k => (symbol α k : ℂ) * fourier f k) := by
    intro k
    simp only [map_mul,Complex.conj_ofReal,fourier_symmetric f k,Constant.symbol_neg]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Synthesis.potential,realSeries_eq hsym]
  simp_rw [← ht,← integral_tsum_of_summable_integral_norm hi hs,hterm]
  rfl

theorem physical_potential (hG : TorusKernel α G)
    (hδ : 0 < δ) (hL : 0 < L) (hs : δ * L = 2*π)
    (hw : ∀ x, Function.Periodic (fun y => w (x,y)) L) (hc : Continuous w)
    (hf : Continuous (physical a δ w))
    (hp : Periodic (physical a δ w)) (hb : Summable fun k => ‖fourier (physical a δ w) k‖) (x : Point)
    (hi : IntegrableOn (cellIntegrand (scaledKernel a δ G) w (δ⁻¹ • x)) (periodCell L)) :
    Synthesis.potential α (physical a δ w) x =
      δ^2 * cellPotential L (scaledKernel a δ G) w (δ⁻¹ • x) := by
  let F : Field := fun q => G q * physical a δ w (x-q)
  have he (q : Point) : F (δ • q) =
      scaledKernel a δ G q.1 q.2 * w (δ⁻¹ • x - q) := by
    unfold F physical scaledKernel
    rw [smul_sub,inv_smul_smul₀ hδ.ne']
    ring
  have hm : IsCompact (periodCell L) := isCompact_Icc.prod isCompact_Icc
  have hj : IntegrableOn (fun q : Point => scaledKernel a δ G q.1 q.2 * w (δ⁻¹ • x - q))
      (periodCell L) :=
    ((hG.scaled_locally a hδ).integrableOn_isCompact hm).mul_continuousOn
      (hc.comp (continuous_const.sub continuous_id)).continuousOn hm
  let _ : Measure.IsAddHaarMeasure (volume : Measure Point) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hd := Measure.setIntegral_comp_smul_of_pos volume F (periodCell L) hδ
  have hr : Module.finrank ℝ Point = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  simp_rw [he,periodCell_scale hδ hs,hr,smul_eq_mul] at hd
  rw [← synthesize hG hf hp hb,cell_displacement hL (hG.scaled_vertical a hs) hw _ hi hj,hd,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hδ.ne'),one_mul]

theorem potential_law (hu : α ≤ 2)
    (hs : Summable fun k => ‖fourier f k‖) (k : Mode) :
    fourier (Synthesis.potential α f) k = (symbol α k : ℂ) * fourier f k := by
  have hsym : Symmetric (fun k => (symbol α k : ℂ) * fourier f k) := by
    intro k
    simp only [map_mul,Complex.conj_ofReal,fourier_symmetric f k,Constant.symbol_neg]
  refine coefficient hsym (hs.of_nonneg_of_le (fun _ => norm_nonneg _) ?_) k
  intro p
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (symbol_bound _ hu _)

theorem gradient_continuous (hf : ContDiff ℝ 1 f) : Continuous (rotatedGradient f) := by
  have h := hf.continuous_fderiv one_ne_zero
  exact ((h.clm_apply continuous_const).neg).prodMk (h.clm_apply continuous_const)

theorem gradient_periodic (hp : Periodic f) : Periodic (rotatedGradient f) := by
  intro x k
  rw [rotatedGradient,rotatedGradient,Quotient.periodic_fderiv hp]

theorem active_law (hu : α ≤ 2) (hf : ContDiff ℝ 1 (Synthesis.potential α f))
    (hs : Summable fun k => ‖fourier f k‖) :
    VelocityLaw α f (rotatedGradient (Synthesis.potential α f)) := by
  have hp : Periodic (Synthesis.potential α f) := realSeries_periodic _
  intro k
  constructor
  · change fourier (fun x => -fderiv ℝ (Synthesis.potential α f) x (0,1)) k = _
    rw [Interaction.fourier_neg,FourierDeriv.fourier_snd hf hp,potential_law hu hs]
    ring
  · change fourier (fun x => fderiv ℝ (Synthesis.potential α f) x (1,0)) k = _
    rw [FourierDeriv.fourier_fst hf hp,potential_law hu hs]
    ring

theorem exterior_law (hf : ContDiff ℝ 1 f) (hp : Periodic f) :
    VelocityLaw 2 f (rotatedGradient f) := by
  intro k
  constructor
  · change fourier (fun x => -fderiv ℝ f x (0,1)) k = _
    rw [Interaction.fourier_neg,FourierDeriv.fourier_snd hf hp]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [symbol,ite_eq_right hk,show (-1:ℝ) + 2 / 2 = 0 by norm_num,Real.rpow_zero,Complex.ofReal_one]
      ring
  · change fourier (fun x => fderiv ℝ f x (1,0)) k = _
    rw [FourierDeriv.fourier_fst hf hp]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [symbol,ite_eq_right hk,show (-1:ℝ) + 2 / 2 = 0 by norm_num,Real.rpow_zero,Complex.ofReal_one]
      ring

end GsqgSingular.FirstProfile
