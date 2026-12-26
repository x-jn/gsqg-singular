/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelStrip
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Dependence on the horizontal scale

Write t for the ratio of the new scale to the old scale. After the
substitution r ↦ r/t the phases no longer depend on t. Homogeneity
reduces the derivative of the resulting kernel to two adjacent vertical
derivatives. The factorial of the Taylor coefficient absorbs the order.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphKernel

variable {α c r v t D : ℝ} {χ : ℝ → ℝ}

/-- A compact cutoff needs just one bounded logarithmic derivative. -/
structure LogCutoff (χ : ℝ → ℝ) (D : ℝ) : Prop where
  differentiable : Differentiable ℝ χ
  bound : ∀ r, |χ r| ≤ 1
  nonneg : 0 ≤ D
  log_bound : ∀ r, |r * deriv χ r| ≤ D

theorem LogCutoff.full : LogCutoff (fun _ => 1) 0 :=
  ⟨differentiable_const _, by simp, le_rfl, by simp⟩

theorem LogCutoff.rescale (h : LogCutoff χ D) (d : ℝ) :
    LogCutoff (fun r => χ (r/d)) D := by
  refine ⟨fun _ => (h.differentiable _).comp _ (differentiableAt_id.div_const _),
    fun _ => h.bound _, h.nonneg, ?_⟩
  intro r
  have hd := (h.differentiable (r/d)).hasDerivAt.comp r ((hasDerivAt_id' r).div_const d)
  change HasDerivAt (fun r => χ (r/d)) _ r at hd
  rw [hd.deriv]
  convert h.log_bound (r/d) using 2
  ring

/-- Every horizontal section off the axis is smooth, at every order. -/
theorem potential_contDiff (α c : ℝ) (m : ℕ) (hr : r ≠ 0) :
    ContDiff ℝ m (potential α c r) :=
  contDiff_nat_iff_iteratedDeriv.mpr
    ⟨fun j _ => continuous_iff_continuousAt.mpr fun v =>
       (potential_iterated_differentiable α c j (off_axis hr v)).continuousAt,
      fun j _ v => potential_iterated_differentiable α c j (off_axis hr v)⟩

theorem potential_dilation (α c r v : ℝ) (ht : 0 < t) :
    potential α c (r/t) v = t^α * potential α c r (t*v) := by
  have hr : PV.radius (r/t,v) = PV.radius (r,t*v)/t := by
    have hn := PV.radius_nonneg (r/t,v)
    have hp := PV.radius_nonneg (r,t*v)
    apply (sq_eq_sq₀ hn (div_nonneg hp ht.le)).mp
    rw [div_pow, radius_sq, radius_sq]
    field_simp
  rw [potential, potential, rpow_radius, rpow_radius, hr,
    Real.div_rpow (PV.radius_nonneg _) ht.le, Real.rpow_neg ht.le, div_inv_eq_mul]
  ring

theorem derivative_dilation (α c : ℝ) (m : ℕ) (hr : r ≠ 0) (ht : 0 < t) (v : ℝ) :
    iteratedDeriv m (potential α c (r/t)) v =
      t^(α+(m:ℝ)) * iteratedDeriv m (potential α c r) (t*v) := by
  have he : potential α c (r/t) = fun x => t^α * potential α c r (t*x) :=
    funext fun x => potential_dilation _ _ _ _ ht
  rw [he, iteratedDeriv_const_mul_field _ (fun x => potential α c r (t*x)),
    iteratedDeriv_comp_const_mul (potential_contDiff α c m hr),
    Real.rpow_add ht, Real.rpow_natCast]
  ring

def scaled (m : ℕ) (α c : ℝ) (χ : ℝ → ℝ) (r v t : ℝ) :=
  t^(α+(m:ℝ)-1) * χ (r/t) * iteratedDeriv m (potential α c r) (t*v)

/-- The extra factor 1/t is the Jacobian. -/
theorem scaled_eq (m : ℕ) (α c : ℝ) (χ : ℝ → ℝ) (v : ℝ) (hr : r ≠ 0) (ht : 0 < t) :
    scaled m α c χ r v t =
      t⁻¹ * (χ (r/t) * iteratedDeriv m (potential α c (r/t)) v) := by
  rw [scaled, derivative_dilation α c m hr ht, Real.rpow_sub ht, Real.rpow_one]
  ring

def scaleDerivative (m : ℕ) (α c : ℝ) (χ : ℝ → ℝ) (r v t : ℝ) :=
  t^(α+(m:ℝ)-2) *
    (((α+(m:ℝ)-1) * χ (r/t) - (r/t)*deriv χ (r/t)) *
      iteratedDeriv m (potential α c r) (t*v) +
      χ (r/t) * ((t*v) * iteratedDeriv (m+1) (potential α c r) (t*v)))

theorem scaled_hasDerivAt (m : ℕ) (α c v : ℝ) (hχ : LogCutoff χ D)
    (hr : r ≠ 0) (ht : 0 < t) :
    HasDerivAt (scaled m α c χ r v) (scaleDerivative m α c χ r v t) t := by
  have h₁ := (hasDerivAt_id' t).rpow_const (p := α+(m:ℝ)-1) (Or.inl ht.ne')
  have h₂ := (hχ.differentiable (r/t)).hasDerivAt.comp t
    ((hasDerivAt_const t r).div (hasDerivAt_id' t) ht.ne')
  have h₃ := (potential_iterated_differentiable α c m (off_axis hr (t*v))).hasDerivAt.comp t
    ((hasDerivAt_id' t).mul_const v)
  convert! (h₁.mul h₂).mul h₃ using 1
  simp only [scaleDerivative, Pi.mul_apply, Function.comp_apply, iteratedDeriv_succ,
    show α+(m:ℝ)-1-1 = α+(m:ℝ)-2 by ring]
  have he : t^(α+(m:ℝ)-1) = t^(α+(m:ℝ)-2) * t := by
    rw [← Real.rpow_add_one ht.ne', show α+(m:ℝ)-2+1 = α+(m:ℝ)-1 by ring]
  rw [he]
  field_simp
  ring

/-- Changing the vertical separation by a factor between one half and
two costs at most 4·2^m in the singular radial majorant. -/
theorem radial_dilation (m : ℕ) (ha : 1 < α) (hb : α < 2) (hr : r ≠ 0) (v : ℝ)
    (hl : 1/2 ≤ t) :
    PV.radius (r,t*v) ^ (-α-(m:ℝ)) ≤
      4 * 2^m * PV.radius (r,v) ^ (-α-(m:ℝ)) := by
  have h₀ := radius_pos (off_axis hr v)
  have h₁ : PV.radius (r,v)/2 ≤ PV.radius (r,t*v) := by
    apply (sq_le_sq₀ (by positivity) (PV.radius_nonneg _)).mp
    rw [div_pow, radius_sq, radius_sq, mul_pow]
    have ht : (1/2:ℝ)^2 ≤ t^2 := pow_le_pow_left₀ (by norm_num) hl _
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg v), sq_nonneg r]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₁
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : -α-(m:ℝ) ≤ 0)).trans ?_
  rw [Real.div_rpow h₀.le (by norm_num), show -α-(m:ℝ) = -(α+(m:ℝ)) by ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast, mul_comm]
  have h₂ : (2:ℝ)^α ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hb.le).trans_eq (by norm_num)
  gcongr

theorem scale_power (m : ℕ) (ha : 1 < α) (hb : α < 2)
    (hl : 1/2 ≤ t) (hu : t ≤ 2) :
    t^(α+(m:ℝ)-2) ≤ 2 * 2^m := by
  have ht : 0 < t := by linarith
  have h₀ : t^(α-2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hl (sub_nonpos.mpr hb.le)).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by linarith : (-1:ℝ) ≤ α-2)).trans_eq (by norm_num)
  rw [show α+(m:ℝ)-2 = α-2+(m:ℝ) by ring, Real.rpow_add ht, Real.rpow_natCast]
  exact mul_le_mul h₀ (pow_le_pow_left₀ ht.le hu _) (by positivity) (by norm_num)

theorem adjacent_bounds (m : ℕ) (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hr : r ≠ 0) (v : ℝ) :
    let G := 4*c*4^m*PV.radius (r,v)^(-α-(m:ℝ))
    |iteratedDeriv m (potential α c r) v| ≤ (m.factorial : ℝ)*G ∧
    |v * iteratedDeriv (m+1) (potential α c r) v| ≤ 4*((m+1).factorial : ℝ)*G := by
  intro G
  have hp := radius_pos (off_axis hr v)
  constructor
  · exact (vertical_bound m (zero_lt_one.trans ha) hb hc (off_axis hr v)).trans_eq
      (by unfold G; ring)
  · rw [abs_mul]
    refine (mul_le_mul (abs_second_le_radius r v)
      (vertical_bound (m+1) (zero_lt_one.trans ha) hb hc (off_axis hr v))
      (abs_nonneg _) hp.le).trans_eq ?_
    unfold G
    rw [Nat.cast_add, Nat.cast_one, show -α-((m:ℝ)+1) = -α-(m:ℝ)-1 by ring,
      Real.rpow_sub hp, Real.rpow_one, pow_succ]
    field_simp

theorem scale_inner_bound (m : ℕ) (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : LogCutoff χ D) (hr : r ≠ 0) (v u : ℝ) :
    |((α+(m:ℝ)-1) * χ u - u*deriv χ u) * iteratedDeriv m (potential α c r) v +
      χ u * (v * iteratedDeriv (m+1) (potential α c r) v)| ≤
      (5+D)*((m+1).factorial : ℝ)*(4*c*4^m*PV.radius (r,v)^(-α-(m:ℝ))) := by
  let G := 4*c*4^m*PV.radius (r,v)^(-α-(m:ℝ))
  have hp := radius_pos (off_axis hr v)
  have hG : 0 ≤ G := by unfold G; positivity
  have hD := hχ.nonneg
  have hcoef : |(α+(m:ℝ)-1) * χ u - u*deriv χ u| ≤ (m:ℝ)+1+D := by
    refine (abs_sub ..).trans (add_le_add ?_ (hχ.log_bound u))
    rw [abs_mul, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 ≤ α+(m:ℝ)-1)]
    exact (mul_le_of_le_one_right (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (hχ.bound u)).trans (by linarith)
  obtain ⟨h₁,h₂⟩ := adjacent_bounds m ha hb hc hr v
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul (χ u)]
  refine (add_le_add (mul_le_mul hcoef h₁ (abs_nonneg _) (by positivity))
    (mul_le_mul (hχ.bound u) h₂ (abs_nonneg _) zero_le_one)).trans ?_
  have hfac : ((m+1).factorial : ℝ) = ((m:ℝ)+1)*m.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  change ((m:ℝ)+1+D) * (m.factorial*G) + 1*(4*((m+1).factorial : ℝ)*G) ≤
    (5+D)*((m+1).factorial : ℝ)*G
  rw [hfac]
  linarith only [show 0 ≤ D*(m:ℝ)*(m.factorial:ℝ)*G by positivity]

theorem scaleDerivative_bound (m : ℕ) (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : LogCutoff χ D) (hr : r ≠ 0) (v : ℝ) (ht : t ∈ Icc (1/2:ℝ) 2) :
    |scaleDerivative m α c χ r v t| ≤
      32*c*(5+D)*16^m*((m+1).factorial : ℝ)*PV.radius (r,v)^(-α-(m:ℝ)) := by
  have ht' : 0 < t := by linarith [ht.1]
  have hD := hχ.nonneg
  rw [scaleDerivative, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht'.le _)]
  refine (mul_le_mul (scale_power m ha hb ht.1 ht.2)
    (scale_inner_bound m ha hb hc hχ hr (t*v) (r/t)) (abs_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (radial_dilation m ha hb hr v ht.1)
      (by positivity : 0 ≤ 4*c*4^m))
    (by positivity : 0 ≤ (5+D)*((m+1).factorial : ℝ)))
    (by positivity : 0 ≤ (2:ℝ)*2^m)).trans_eq ?_
  rw [show (16:ℝ)^m = 2^m*4^m*2^m by rw [← mul_pow, ← mul_pow]; norm_num]
  ring

/-- Bound the difference of the differentiated kernels including the
Jacobian. The ratio t is precisely ω'/ω. -/
theorem scaled_difference (m : ℕ) (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : LogCutoff χ D) (hr : r ≠ 0) (v : ℝ) (ht : t ∈ Icc (1/2:ℝ) 2) :
    |t⁻¹ * (χ (r/t) * iteratedDeriv m (potential α c (r/t)) v) -
      χ r * iteratedDeriv m (potential α c r) v| ≤
      32*c*(5+D)*16^m*((m+1).factorial : ℝ)*PV.radius (r,v)^(-α-(m:ℝ))*|t-1| := by
  have hd (s : ℝ) (hs : s ∈ Icc (1/2:ℝ) 2) :
      HasDerivWithinAt (scaled m α c χ r v) (scaleDerivative m α c χ r v s)
        (Icc (1/2:ℝ) 2) s :=
    (scaled_hasDerivAt m α c v hχ hr (by linarith [hs.1])).hasDerivWithinAt
  have hh := (convex_Icc (1/2:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun s hs => by rw [Real.norm_eq_abs]; exact scaleDerivative_bound m ha hb hc hχ hr v hs)
    (by norm_num : (1:ℝ) ∈ Icc (1/2:ℝ) 2) ht
  simpa only [Real.norm_eq_abs, scaled_eq m α c χ v hr (show 0 < t by linarith [ht.1]),
    scaled_eq m α c χ v hr zero_lt_one, inv_one, one_mul, div_one] using hh

theorem scale_coefficient_bound (m : ℕ) (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : LogCutoff χ D) (q : ℝ → ℂ) (y : ℝ) (ht : t ∈ Icc (1/2:ℝ) 2)
    {z : Point} (hr : z.1 ≠ 0) :
    ‖t⁻¹ • coefficient m α c χ q y (z.1/t,z.2) - coefficient m α c χ q y z‖ *
      PV.radius z ^ m ≤
      ‖q (y-z.2)‖ * (32*c*(5+D)*16^m*|t-1| * majorant α z) := by
  have ht' : 0 < t := by linarith [ht.1]
  have hz : z ≠ 0 := off_axis hr z.2
  have hz' : (z.1/t,z.2) ≠ (0:Point) := off_axis (div_ne_zero hr ht'.ne') _
  have hp : 0 < PV.radius z := radius_pos (off_axis hr z.2)
  have h := scaled_difference m ha hb hc hχ hr z.2 ht
  rw [Real.rpow_sub hp, Real.rpow_natCast] at h
  let Δ := t⁻¹ * (χ (z.1/t) * iteratedDeriv m (potential α c (z.1/t)) z.2) -
    χ z.1 * iteratedDeriv m (potential α c z.1) z.2
  have he : t⁻¹ • coefficient m α c χ q y (z.1/t,z.2) - coefficient m α c χ q y z =
      -(q (y-z.2) * (Δ:ℂ)) / ((m+1).factorial:ℂ) := by
    rw [coefficient, coefficient, ite_eq_right hz', ite_eq_right hz, Complex.real_smul]
    unfold Δ
    push_cast
    ring
  rw [he, norm_div, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (norm_nonneg (q (y-z.2)))) (by positivity))
    (pow_nonneg hp.le _)).trans_eq ?_
  unfold majorant
  field_simp

end GsqgSingular.GraphKernel
