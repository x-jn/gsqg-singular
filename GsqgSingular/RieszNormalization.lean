/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernel
public import GsqgSingular.RieszGaussian

@[expose] public section

/-!
# Exact normalization of the compensated plane kernel

The first horizontal sine moment is absolutely integrable. Its Gaussian
expansion gives a positive Gamma expression, while the Fourier identity
for the same moment gives α times the scalar defect integral. Comparing
them identifies the coefficient without a convention-dependent transform.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace GsqgSingular.Riesz

variable {α u : ℝ}

private def sineDensity (α : ℝ) (z : ℂ) (u : ℝ) : ℝ :=
  mellin (α/2 + 1) (‖z‖^2) u * (z.re * sin z.re)

private theorem radial_eq (α : ℝ) (z : ℂ) :
    (‖z‖^2) ^ (-(α/2 + 1)) = PV.radial α z := by
  rw [← rpow_two,← rpow_mul (norm_nonneg z),show (2:ℝ) * (-(α/2+1)) = -2-α by ring]
  rfl

private theorem sine_slice (ha : 1 < α) {z : ℂ} (hz : z ≠ 0) :
    (∫ u in Ioi 0, sineDensity α z u) =
      Gamma (α/2+1) * PV.sineMoment α (PV.vec (1,0)) (1,0) z := by
  have hs : 0 < α/2 + 1 := by linarith
  unfold sineDensity
  rw [integral_mul_const,mellin_integral hs (sq_pos_of_pos (norm_pos_iff.mpr hz)),radial_eq]
  simp [PV.sineMoment,PV.vec,PV.pair,mul_assoc]

private theorem sine_slice_norm (ha : 1 < α) {z : ℂ} (hz : z ≠ 0) :
    (∫ u in Ioi 0, ‖sineDensity α z u‖) =
      Gamma (α/2+1) * ‖PV.sineMoment α (PV.vec (1,0)) (1,0) z‖ := by
  have hs : 0 < α/2 + 1 := by linarith
  calc
    _ = ∫ u in Ioi 0, mellin (α/2+1) (‖z‖^2) u * ‖z.re * sin z.re‖ := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro u hu
      dsimp only
      rw [sineDensity,norm_mul,Real.norm_of_nonneg (mellin_pos _ _ hu).le]
    _ = _ := by
      rw [integral_mul_const,mellin_integral hs (sq_pos_of_pos (norm_pos_iff.mpr hz)),radial_eq]
      simp only [PV.sineMoment,PV.vec,PV.pair,Int.cast_one,Int.cast_zero,one_mul,zero_mul,
        add_zero,norm_mul,Real.norm_of_nonneg (PV.radial_nonneg _ _)]
      ring

private theorem sine_product_integrable (ha : 1 < α) (hb : α < 2) :
    Integrable (Function.uncurry (sineDensity α))
      ((volume : Measure ℂ).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hs : 0 < α/2 + 1 := by linarith
  have hm : Measurable (Function.uncurry (sineDensity α)) := by
    unfold Function.uncurry sineDensity mellin
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [volume.ae_ne (0:ℂ)] with z hz
    exact (mellin_integrable hs (sq_pos_of_pos (norm_pos_iff.mpr hz))).mul_const (z.re * sin z.re)
  · have h := (PV.integral_deriv ha hb (PV.vec (1,0)) (1,0)).1
    refine (h.norm.const_mul (Gamma (α/2+1))).congr ?_
    filter_upwards [volume.ae_ne (0:ℂ)] with z hz
    exact (sine_slice_norm ha hz).symm

private theorem sine_plane (α : ℝ) (hu : 0 < u) :
    (∫ z : ℂ, sineDensity α z u) =
      π/2 * (u ^ (-(1-α/2)-1) * exp (-(1/(4*u)))) := by
  have he : (fun z : ℂ => sineDensity α z u) =
      fun z => u ^ (α/2) * (exp (-(‖z‖^2 * u)) * z.re * sin z.re) := by
    funext z
    rw [sineDensity,mellin,add_sub_cancel_right]
    ring
  rw [he,integral_const_mul,planar_sine hu,show -(1-α/2)-1 = α/2-2 by ring,rpow_sub hu,rpow_two]
  ring

/-- The exact normalizing integral computed at the unit horizontal mode. -/
theorem normal_mellin (ha : 1 < α) (hb : α < 2) :
    Gamma (α/2+1) * (α * PV.normal α) = π/2 * (4 ^ (1-α/2) * Gamma (1-α/2)) := by
  have h : (∫ z : ℂ, PV.sineMoment α (PV.vec (1,0)) (1,0) z) = α * PV.normal α := by
    simpa [PV.projected,symbol] using PV.sineMoment_integral ha hb (1,0) (1,0)
  have hs : 0 < 1 - α/2 := by linarith
  rw [← h,← integral_const_mul,← reciprocal_integral hs,← integral_const_mul]
  calc
    _ = ∫ z : ℂ, ∫ u in Ioi 0, sineDensity α z u := by
      refine integral_congr_ae ?_
      filter_upwards [volume.ae_ne (0:ℂ)] with z hz
      exact (sine_slice ha hz).symm
    _ = ∫ u in Ioi 0, ∫ z : ℂ, sineDensity α z u :=
      integral_integral_swap (sine_product_integrable ha hb)
    _ = _ := setIntegral_congr_fun measurableSet_Ioi fun _ hu => sine_plane α hu

/-- The coefficient in the genuine periodic velocity formula is the
rotated-gradient coefficient of the planar Green kernel. -/
theorem coefficient_eq (ha : 1 < α) (hb : α < 2) :
    PV.coefficient α = -α * GraphKernel.greenConstant α := by
  have hα := zero_lt_one.trans ha
  have hγ := Gamma_pos_of_pos (half_pos hα)
  have hβ := Gamma_pos_of_pos (show 0 < 1 - α/2 by linarith)
  have hn := PV.normal_pos ha hb
  have hp : 0 < (2:ℝ) ^ (α-2) := by positivity
  have h4 : (4:ℝ) ^ (1-α/2) = ((2:ℝ) ^ (α-2))⁻¹ := by
    rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by rw [rpow_two]; norm_num,← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      show (2:ℝ) * (1-α/2) = -(α-2) by ring,rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have h := normal_mellin ha hb
  rw [Gamma_add_one (half_pos hα).ne',h4] at h
  rw [PV.coefficient,GraphKernel.greenConstant,neg_mul,neg_inj]
  field_simp at h ⊢
  linarith only [h]

theorem periodic_velocity (ha : 1 < α) (hb : α < 2) {f : Field} (hf : SmoothPeriodic f)
    {u : Point → Point} (hc : Continuous u) (hp : Periodic u) (hl : VelocityLaw α f u)
    (x : Point) :
    u x = (-α * GraphKernel.greenConstant α) • ∫ z : Point, PV.compensated α f x z := by
  rw [← coefficient_eq ha hb]
  exact PV.velocity_eq_integral ha hb hf hc hp hl x

/-- The real kernel in the graph variables, with the Green normalization. -/
def G (α x v : ℝ) : ℝ := GraphKernel.potential α (GraphKernel.greenConstant α) x v

theorem G_eq (α x v : ℝ) :
    G α x v = 2 ^ (α - 2) * Gamma (α / 2) / (π * Gamma (1 - α / 2)) *
      (x^2 + v^2) ^ (-α/2) := rfl

private theorem partial_x (α : ℝ) {x v : ℝ} (h : (x,v) ≠ (0,0)) :
    HasDerivAt (fun r => G α r v)
      ((-α * GraphKernel.greenConstant α) * PV.radius (x,v) ^ (-2-α) * x) x := by
  have hr := GraphKernel.radius_pos h
  have hsq : 0 < x^2 + v^2 := (GraphKernel.radius_sq x v) ▸ sq_pos_of_pos hr
  have hd := ((((hasDerivAt_id' x).fun_pow 2).add_const (v^2)).rpow_const
    (p:=-α/2) (Or.inl hsq.ne')).const_mul (GraphKernel.greenConstant α)
  have he : (x^2 + v^2) ^ (-α/2-1) = PV.radius (x,v) ^ (-2-α) := by
    rw [← GraphKernel.radius_sq,← rpow_two,← rpow_mul hr.le,show (2:ℝ) * (-α/2-1) = -2-α by ring]
  unfold G GraphKernel.potential
  convert hd using 1
  rw [he]
  ring

/-- Away from the origin the actual odd kernel is J∇G. -/
theorem rotated_gradient (ha : 1 < α) (hb : α < 2) {x v : ℝ} (h : (x,v) ≠ (0,0)) :
    PV.coefficient α • PV.kernel α (x,v) =
      (-deriv (fun y => G α x y) v, deriv (fun r => G α r v) x) := by
  have h' : (v,x) ≠ (0,0) := fun e => h (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
  have he : (fun y => G α x y) = fun y => G α y x := by
    funext y; rw [G_eq,G_eq,add_comm (x^2)]
  have hr : PV.radius (v,x) = PV.radius (x,v) := by simp [PV.radius,PV.sqLen,add_comm]
  rw [coefficient_eq ha hb,he,(partial_x α h').deriv,(partial_x α h).deriv,hr,PV.kernel]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

end GsqgSingular.Riesz
