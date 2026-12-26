/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszNormalization

@[expose] public section

/-!
# The horizontal Fourier transform of the genuine Green kernel

At nonzero vertical separation the transform is an absolutely convergent
Lebesgue integral, including at zero horizontal frequency. The proof
integrates the absolute Gaussian mixture before exchanging the integrals.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace GsqgSingular.Riesz

variable {α u v : ℝ}

/-- Heat weight in the variable u = 1/(4t). -/
def planePref (α : ℝ) : ℝ := 2 ^ (α-2) / (π * Gamma (1-α/2))

theorem planePref_eq (α : ℝ) :
    planePref α * √π = Band.pref (α-1) := by
  rw [planePref,Band.pref,show (1-(α-1))/2 = 1-α/2 by ring,
    show α-1 = (α-2)+1 by ring, rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  have hπ : (√π)^2 = π := sq_sqrt pi_pos.le
  by_cases hz : Gamma (1-α/2) = 0
  · simp [hz]
  have hp := sqrt_pos_of_pos pi_pos
  rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
  linarith only [congrArg (fun y => 2 * (2:ℝ)^(α-2) * Gamma (1-α/2) * y) hπ]

theorem G_mellin (ha : 1 < α) {x : ℝ} (h : (x,v) ≠ (0,0)) :
    G α x v = planePref α * ∫ u in Ioi 0, mellin (α/2) (x^2+v^2) u := by
  have hA : 0 < x^2 + v^2 := by
    rw [← GraphKernel.radius_sq]
    exact sq_pos_of_pos (GraphKernel.radius_pos h)
  rw [G_eq,planePref,mellin_integral (half_pos (zero_lt_one.trans ha)) hA,neg_div]
  ring

private def mix (α k v u x : ℝ) : ℂ :=
  wave k x * (mellin (α/2) (x^2+v^2) u : ℂ)

private theorem mix_eq (α k v u x : ℝ) :
    mix α k v u x = (mellin (α/2) (v^2) u : ℂ) *
      (wave k x * (exp (-u*x^2) : ℂ)) := by
  rw [mix,mellin,mellin,show -((x^2+v^2)*u) = -(v^2*u) + -u*x^2 by ring,exp_add]
  push_cast
  ring

private theorem pref_heat (α v : ℝ) (hu : 0 < u) :
    mellin (α/2) (v^2) u * √(π/u) = √π * Band.heat (α-1) |v| u := by
  rw [mellin,Band.heat,sq_abs,sqrt_div pi_pos.le,sqrt_eq_rpow u,
    show (α-1)/2-1 = α/2-1-(1/2:ℝ) by ring,rpow_sub hu (α/2-1) (1/2)]
  ring

private theorem mix_integral (α k v : ℝ) (hu : 0 < u) :
    (∫ x : ℝ, mix α k v u x) =
      ((√π * (Band.heat (α-1) |v| u * Band.damp |k| u) : ℝ) : ℂ) := by
  simp_rw [mix_eq α k v u]
  rw [integral_const_mul, gaussian_wave hu, ← Complex.ofReal_mul,← mul_assoc,
    pref_heat α v hu,mul_assoc]

private theorem mix_norm_integral (α k v : ℝ) (hu : 0 < u) :
    (∫ x : ℝ, ‖mix α k v u x‖) = √π * Band.heat (α-1) |v| u := by
  simp only [mix_eq,norm_mul,wave_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (mellin_pos _ _ hu).le,Real.norm_of_nonneg (exp_pos _).le]
  rw [integral_const_mul,integral_gaussian,pref_heat α v hu]

private theorem mix_integrable (ha : 1 < α) (hb : α < 2) (k : ℝ) (hv : v ≠ 0) :
    Integrable (Function.uncurry (mix α k v))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hm : Measurable (Function.uncurry (mix α k v)) := by
    unfold Function.uncurry mix wave mellin
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    exact ((gaussian_wave_integrable hu k).const_mul (mellin (α/2) (v^2) u:ℂ)).congr
      (Eventually.of_forall fun x => (mix_eq α k v u x).symm)
  · refine ((Band.heat_integrable hq (abs_pos.mpr hv)).const_mul (√π)).congr ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (mix_norm_integral α k v hu).symm

private theorem G_wave (ha : 1 < α) (k : ℝ) (hv : v ≠ 0) (x : ℝ) :
    wave k x * (G α x v:ℂ) =
      (planePref α:ℂ) * ∫ u in Ioi 0, mix α k v u x := by
  have h : (x,v) ≠ (0,0) := fun e => hv (congrArg Prod.snd e)
  rw [G_mellin ha h,Complex.ofReal_mul,← integral_complex_ofReal]
  unfold mix
  rw [integral_const_mul]
  ring

/-- The twisted horizontal integral is absolutely convergent for any real
frequency, including zero. -/
theorem horizontal_integrable (ha : 1 < α) (hb : α < 2) (k : ℝ) (hv : v ≠ 0) :
    Integrable (fun x : ℝ => wave k x * (G α x v:ℂ)) :=
  ((mix_integrable ha hb k hv).integral_prod_right.const_mul (planePref α:ℂ)).congr
    (Eventually.of_forall fun x => (G_wave ha k hv x).symm)

theorem section_integrable (ha : 1 < α) (hb : α < 2) (hv : v ≠ 0) :
    Integrable (fun x : ℝ => G α x v) := by
  have h := (horizontal_integrable ha hb 0 hv).norm
  have hm : Measurable (fun x => G α x v) := by
    unfold G GraphKernel.potential
    fun_prop
  refine Integrable.mono' h hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [norm_mul,wave_norm,one_mul,Complex.norm_real]

/-- Identification with the exact frozen strip kernel. -/
theorem horizontal (ha : 1 < α) (hb : α < 2) (k : ℝ) (hv : v ≠ 0) :
    (∫ x : ℝ, wave k x * (G α x v:ℂ)) = (Band.G (α-1) |k| |v| : ℂ) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  simp_rw [G_wave ha k hv]
  rw [integral_const_mul,← integral_integral_swap (mix_integrable ha hb k hv),
    Band.G_integral hq |k| (abs_pos.mpr hv)]
  have hi : (∫ u in Ioi 0, ∫ x : ℝ, mix α k v u x) =
      ∫ u in Ioi 0, ((√π * (Band.heat (α-1) |v| u * Band.damp |k| u) : ℝ):ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hu => mix_integral α k v hu
  rw [hi,integral_complex_ofReal,integral_const_mul,← Complex.ofReal_mul,← mul_assoc,planePref_eq]

/-- The Fourier character, graph potential and frozen kernel in the same
statement, with the sign of the character displayed explicitly. -/
theorem horizontal_potential (ha : 1 < α) (hb : α < 2) (k : ℝ) (hv : v ≠ 0) :
    (∫ x : ℝ, Complex.exp (-Complex.I * k * x) *
      (GraphKernel.potential α (GraphKernel.greenConstant α) x v:ℂ)) =
        (Band.G (α-1) |k| |v| : ℂ) := horizontal ha hb k hv

theorem horizontal_zero (ha : 1 < α) (hb : α < 2) (hv : v ≠ 0) :
    (∫ x : ℝ, G α x v) = Band.d (α-1) / |v| ^ (α-1) := by
  have hv' := abs_pos.mpr hv
  have h := horizontal ha hb 0 hv
  apply Complex.ofReal_injective
  simpa only [wave,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul,
    integral_complex_ofReal,abs_zero,Band.G,ite_eq_right hv'.ne',Band.L_zero,sub_zero,
    Band.base_eq hv'] using h

end GsqgSingular.Riesz
