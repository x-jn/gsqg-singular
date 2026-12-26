/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszHorizontal

@[expose] public section

/-!
# The remaining Fourier variable on nonzero horizontal blocks

The vertical transform for k ≠ 0 is absolutely convergent. This gives the
original torus symbol at every nonzero horizontal integer frequency. No
integrability assertion about the full planar Green function is needed.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace GsqgSingular.Riesz

variable {α q k u A : ℝ}

private def verticalMix (q k η u v : ℝ) : ℂ :=
  wave η v * ((Band.heat q |v| u * Band.damp |k| u : ℝ):ℂ)

private def verticalScale (q k u : ℝ) : ℝ := u ^ (q/2-1) * Band.damp |k| u

private theorem vertical_eq (q k η u v : ℝ) :
    verticalMix q k η u v =
      (verticalScale q k u : ℂ) * (wave η v * (exp (-u*v^2) : ℂ)) := by
  rw [verticalMix,verticalScale,Band.heat,sq_abs,show -(v^2*u) = -u*v^2 by ring]
  push_cast
  ring

private theorem vertical_gaussian (q k η : ℝ) (hu : 0 < u) :
    verticalScale q k u * √(π/u) * Band.damp |η| u =
      √π * reciprocal ((1-q)/2) (k^2+η^2) u := by
  rw [verticalScale,reciprocal,Band.damp,Band.damp,sq_abs,sq_abs,
    show -((k^2+η^2)/(4*u)) = -(k^2/(4*u)) + -(η^2/(4*u)) by ring,exp_add,
    sqrt_div pi_pos.le,sqrt_eq_rpow u,show -((1-q)/2)-1 = q/2-1-(1/2:ℝ) by ring,
    rpow_sub hu (q/2-1) (1/2)]
  ring

private theorem vertical_mix_integral (q k η : ℝ) (hu : 0 < u) :
    (∫ v : ℝ, verticalMix q k η u v) = ((√π * reciprocal ((1-q)/2) (k^2+η^2) u : ℝ):ℂ) := by
  simp_rw [vertical_eq q k η u]
  rw [integral_const_mul,gaussian_wave hu,← Complex.ofReal_mul,← mul_assoc,
    vertical_gaussian q k η hu]

private theorem vertical_mix_norm (q k η : ℝ) (hu : 0 < u) :
    (∫ v : ℝ, ‖verticalMix q k η u v‖) = √π * reciprocal ((1-q)/2) (k^2) u := by
  have hsc : 0 < verticalScale q k u :=
    mul_pos (rpow_pos_of_pos hu _) (Band.damp_pos _ _)
  simp only [vertical_eq,norm_mul,wave_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg hsc.le,Real.norm_of_nonneg (exp_pos _).le]
  rw [integral_const_mul,integral_gaussian]
  simpa using vertical_gaussian q k 0 hu

private theorem vertical_mix_integrable (hq : q ∈ Ioo (0:ℝ) 1) (hk : k ≠ 0) (η : ℝ) :
    Integrable (Function.uncurry (verticalMix q k η))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)) := by
  have hm : Measurable (Function.uncurry (verticalMix q k η)) := by
    unfold Function.uncurry verticalMix wave Band.heat Band.damp
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    exact ((gaussian_wave_integrable hu η).const_mul (verticalScale q k u:ℂ)).congr
      (Eventually.of_forall fun v => (vertical_eq q k η u v).symm)
  · have h := reciprocal_integrable (half_pos (sub_pos.mpr hq.2)) (sq_pos_of_ne_zero hk)
    refine (h.const_mul (√π)).congr ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (vertical_mix_norm q k η hu).symm

private theorem vertical_slice (hq : q ∈ Ioo (0:ℝ) 1) (k η : ℝ) {v : ℝ} (hv : v ≠ 0) :
    wave η v * (Band.G q |k| |v|:ℂ) =
      (Band.pref q : ℂ) * ∫ u in Ioi 0, verticalMix q k η u v := by
  rw [Band.G_integral hq _ (abs_pos.mpr hv),Complex.ofReal_mul,← integral_complex_ofReal]
  unfold verticalMix
  rw [integral_const_mul]
  ring

private theorem vertical_normalization (hq : q ∈ Ioo (0:ℝ) 1) (hA : 0 < A) :
    Band.pref q * (√π * (Gamma ((1-q)/2) * (A/4) ^ (-((1-q)/2)))) =
      A ^ (-((1-q)/2)) := by
  have hg := Gamma_pos_of_pos (half_pos (sub_pos.mpr hq.2))
  have hpow : (4:ℝ)^((1-q)/2) = (2:ℝ)^(1-q) := by
    rw [show (4:ℝ)=(2:ℝ)^(2:ℝ) by rw [rpow_two]; norm_num,
      ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),show (2:ℝ)*((1-q)/2) = 1-q by ring]
  have hsub : (A/4) ^ (-((1-q)/2)) = A ^ (-((1-q)/2)) * (2:ℝ)^(1-q) := by
    rw [div_rpow hA.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 4),div_inv_eq_mul,hpow]
  have he : (2:ℝ)^q * 2^(1-q) = 2 := by
    rw [← rpow_add (by norm_num : (0:ℝ)<2),show q + (1-q) = 1 by ring,rpow_one]
  rw [hsub,Band.pref]
  have hp := sqrt_pos_of_pos pi_pos
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  linarith only [congrArg (fun x => x * √π * Gamma ((1-q)/2) * A ^ (-((1-q)/2))) he]

/-- Absolute vertical convergence is asserted only at nonzero horizontal
frequency. The values prescribed on the diagonal have no influence. -/
theorem vertical_integrable (ha : 1 < α) (hb : α < 2) (hk : k ≠ 0) (η : ℝ) :
    Integrable (fun v : ℝ => wave η v * (Band.G (α-1) |k| |v|:ℂ)) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h := (vertical_mix_integrable hq hk η).integral_prod_right
  refine (h.const_mul (Band.pref (α-1):ℂ)).congr ?_
  filter_upwards [volume.ae_ne (0:ℝ)] with v hv
  exact (vertical_slice hq k η hv).symm

/-- The vertical transform is the fractional inverse of the shifted
one-dimensional Laplacian. -/
theorem vertical (ha : 1 < α) (hb : α < 2) (hk : k ≠ 0) (η : ℝ) :
    (∫ v : ℝ, wave η v * (Band.G (α-1) |k| |v|:ℂ)) =
      (((k^2+η^2)^(-1+α/2) : ℝ):ℂ) := by
  let q := α-1
  have hq : q ∈ Ioo (0:ℝ) 1 := ⟨by unfold q; linarith,by unfold q; linarith⟩
  have hA := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk) (sq_nonneg η)
  have hi : (∫ u in Ioi 0, ∫ v : ℝ, verticalMix q k η u v) =
      ∫ u in Ioi 0, ((√π * reciprocal ((1-q)/2) (k^2+η^2) u : ℝ):ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hu => vertical_mix_integral q k η hu
  calc
    _ = ∫ v : ℝ, (Band.pref q:ℂ) * ∫ u in Ioi 0, verticalMix q k η u v := by
      refine integral_congr_ae ?_
      filter_upwards [volume.ae_ne (0:ℝ)] with v hv
      exact vertical_slice hq k η hv
    _ = _ := by
      rw [integral_const_mul,← integral_integral_swap (vertical_mix_integrable hq hk η),hi,
        integral_complex_ofReal,integral_const_mul,
        reciprocal_mellin (half_pos (sub_pos.mpr hq.2)) hA,← Complex.ofReal_mul,
        vertical_normalization hq hA,show -((1-q)/2) = -1+α/2 by unfold q; ring]

theorem mode_symbol (ha : 1 < α) (hb : α < 2) {p : Mode} (hp : p.1 ≠ 0) :
    (∫ v : ℝ, wave p.2 v * (Band.G (α-1) |(p.1:ℝ)| |v|:ℂ)) = (symbol α p:ℂ) := by
  have hp' : p ≠ 0 := fun e => hp (congrArg Prod.fst e)
  rw [symbol,ite_eq_right hp']
  exact vertical ha hb (Int.cast_ne_zero.mpr hp) _

end GsqgSingular.Riesz
