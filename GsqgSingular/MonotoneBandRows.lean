/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandOrder
public import GsqgSingular.BandShear
public import GsqgSingular.BandDifference

@[expose] public section

/-!
# The constant row of the odd block and the reflected interaction

The estimates hold on the entire strip for the chosen integral
representative. At the operator level all pointwise statements are
understood almost everywhere.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B y : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem shear_uniform (s : Scales q R ε) (p : Profile ε ν) :
    ∃ M : ℝ, 0 < M ∧ ∀ y ∈ I ε, ∀ B : ℝ, 0 ≤ B →
      gap q R + 3/4 * B ≤ U ν q y + B*y ∧ U ν q y + B*y ≤ M + 5/4 * B := by
  obtain ⟨M,hM⟩ := row_bound s p
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro y hy B hB
  obtain ⟨hi,he⟩ := shear_strip s p hy
  have hu : U ν q y ≤ M := by
    rw [he]
    refine (integral_mono_ae hi (hM y hy).1 ?_).trans (hM y hy).2
    filter_upwards [p.strip] with z hz
    exact sub_le_self _ (base_nonneg s.exponent (by linarith [(s.point hy).1,(s.point hz).1]))
  exact ⟨by linarith only [shear_gap s p hy,mul_le_mul_of_nonneg_left (s.point hy).1 hB],
    by linarith only [hu,le_max_left M 1,mul_le_mul_of_nonneg_left (s.point hy).2 hB]⟩

def gammaRow (q k B : ℝ) (w : ℝ × ℝ) := B * w.1 + (L q k (a w) - L q k (r w))

def bandGamma (ν : Measure ℝ) (q k B y : ℝ) := ∫ z, gammaRow q k B (y,z) ∂ν

theorem gammaRow_bounds (s : Scales q R ε) (hk : k ∈ Icc 0 R) (hB : 0 ≤ B)
    {w : ℝ × ℝ} (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    Klo q R k B ≤ gammaRow q k B w ∧
    gammaRow q k B w ≤ min (Khi q k B) (5/4 * B + L q R 0) := by
  obtain ⟨_,ha,hr,hr'⟩ := s.geom hw
  have hl := odd_lower s.exponent s.Rpos le_rfl hk.1 hk.2 (a_nonneg w) ha hr
  have hu := odd_upper s.exponent le_rfl hk.1 (a_nonneg w) (by linarith : a w ≤ r w) hr'
  simp only [oddDiff,L_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hl hu
  have h₁ := mul_le_mul_of_nonneg_left (s.point hw.1).1 hB
  have h₂ := mul_le_mul_of_nonneg_left (s.point hw.1).2 hB
  unfold gammaRow Klo Khi
  refine ⟨by linarith only [h₁,hl],le_min (by linarith only [h₂,hu]) ?_⟩
  linarith only [h₂,L_anti s.exponent k le_rfl (a_nonneg w),
    L_nonneg s.exponent k (r w),L_mono s.exponent hk.1 hk.2 0]

theorem gammaRow_integrable (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) (hy : y ∈ I ε) :
    Integrable (fun z => gammaRow q k B (y,z)) ν := by
  have hm : Continuous (fun z => gammaRow q k B (y,z)) := by
    unfold gammaRow a r
    have := L_continuous s.exponent k
    fun_prop
  refine (integrable_const (Khi q k B)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [p.strip] with z hz
  have h := gammaRow_bounds s hk hB (w := (y,z)) ⟨hy,hz⟩
  have hp : 0 ≤ Klo q R k B := by
    have := oddLow_pos s.exponent s.Rpos
    unfold Klo
    positivity
  rw [Real.norm_of_nonneg (hp.trans h.1)]
  exact h.2.trans (min_le_left _ _)

theorem bandGamma_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) (hy : y ∈ I ε) :
    Klo q R k B ≤ bandGamma ν q k B y ∧
    bandGamma ν q k B y ≤ min (Khi q k B) (5/4 * B + L q R 0) := by
  have hi := gammaRow_integrable s p hk hB hy
  have hl := integral_mono_ae (integrable_const (Klo q R k B)) hi
    (p.strip.mono fun z hz => (gammaRow_bounds s hk hB (w := (y,z)) ⟨hy,hz⟩).1)
  have hu := integral_mono_ae hi (integrable_const (min (Khi q k B) (5/4 * B + L q R 0)))
    (p.strip.mono fun z hz => (gammaRow_bounds s hk hB (w := (y,z)) ⟨hy,hz⟩).2)
  simpa only [bandGamma,integral_const,probReal_univ,one_smul] using And.intro hl hu

theorem liftK_e_ae (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) (j : ℝ) :
    ⇑(liftK s p k B j (e ν)) =ᵐ[ν] fun y => bandGamma ν q k B y + j := by
  filter_upwards [liftK_rows s p k B j (e ν),p.strip,e_ae ν] with y hy hs he
  have hc : bandGamma ν q k B y + j = ∫ z, gammaRow q k B (y,z) + j ∂ν := by
    rw [integral_add (gammaRow_integrable s p hk hB hs) (integrable_const _),integral_const,
      probReal_univ,one_smul]
    rfl
  rw [hy.2,hc]
  refine integral_congr_ae ?_
  have hn : ∀ᵐ z ∂ν, y ≠ z := by
    rw [ae_iff]
    change ν {z : ℝ | ¬ y ≠ z} = 0
    rw [show {z : ℝ | ¬ y ≠ z} = {y} by ext z; simp [eq_comm]]
    exact p.null_singleton _
  filter_upwards [hn,p.strip,e_ae ν] with z hne hz he'
  have ha : a (y,z) ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hr : r (y,z) ≠ 0 := (zero_lt_one.trans_le (s.geom (w := (y,z)) ⟨hs,hz⟩).2.2.1).ne'
  simp only [liftedRow,row,kernel,weight,gammaRow,G,ite_eq_right ha,ite_eq_right hr,he,he']
  ring

theorem mean_abs_le_norm (x : Space ν) : (∫ y, |x y| ∂ν) ≤ ‖x‖ := by
  have h : (∫ y, |x y| ∂ν) = mean ν (|x| : Space ν) := integral_congr_ae (Lp.coeFn_abs x).symm
  have he : ‖e ν‖ = 1 := by
    have hx : ‖e ν‖ ^ 2 = 1 := by
      rw [← mass_space,mass]
      simp only [integral_congr_ae (f := fun y => e ν y ^ 2) (g := fun _ => (1:ℝ))
        ((e_ae ν).mono fun y hy => by simp [hy]),integral_const,probReal_univ,one_smul]
    nlinarith [norm_nonneg (e ν)]
  rw [h,mean_space]
  simpa only [he,one_mul,norm_abs_eq_norm] using real_inner_le_norm (e ν) |x|

/-- Half of the difference of the odd and even blocks. -/
def reflectedOp (s : Scales q R ε) (p : Profile ε ν) (k : ℝ) :=
  (1/2:ℝ) • (formOp s p k 0 0 - formOp s p k 0 2)

theorem reflectedOp_eq (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :
    formOp s p k B 0 - formOp s p k B 2 = (2:ℝ) • reflectedOp s p k := by
  rw [formOp_shear s p k B 0,formOp_shear s p k B 2,add_sub_add_right_eq_sub,reflectedOp,smul_smul]
  norm_num

theorem reflectedOp_ae (s : Scales q R ε) (p : Profile ε ν) (k : ℝ) (x : Space ν) :
    ⇑(reflectedOp s p k x) =ᵐ[ν] fun y => ∫ z, G q k (y+z) * x z ∂ν := by
  let A := formOp s p k 0 0 x
  let D := formOp s p k 0 2 x
  change ⇑((1/2:ℝ) • (A-D)) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (A-D),Lp.coeFn_sub A D,
    formOp_ae s p k 0 0 x,formOp_ae s p k 0 2 x,
    (action_rows s p (Lp.memLp x) k 0 0).prod_right_ae,
    (action_rows s p (Lp.memLp x) k 0 2).prod_right_ae] with y h₁ h₂ h₃ h₄ hi hj
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,Pi.sub_apply]
  unfold A D
  rw [h₃,h₄,action,action,← integral_sub hi hj,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [row,kernel,r]
  ring

theorem reflectedOp_bound (s : Scales q R ε) (p : Profile ε ν) (k : ℝ) (x : Space ν) :
    ∀ᵐ y ∂ν, |reflectedOp s p k x y| ≤ d q * ‖x‖ := by
  filter_upwards [p.strip,reflectedOp_ae s p k x] with y hy he
  have hi := ((Lp.memLp x).integrable (by norm_num)).abs.const_mul (d q)
  rw [he,← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le hi ?_) ?_
  · filter_upwards [p.strip] with z hz
    have hr : 1 ≤ y+z := (s.geom (w := (y,z)) ⟨hy,hz⟩).2.2.1
    have hp := zero_lt_one.trans_le hr
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (G_nonneg s.exponent k hp)]
    exact mul_le_mul_of_nonneg_right ((G_le_base s.exponent k hp).trans
      (base_upper s.exponent hr)) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mean_abs_le_norm x) (d_pos s.exponent).le

theorem reflectedOp_norm (s : Scales q R ε) (p : Profile ε ν) (k : ℝ) :
    ‖reflectedOp s p k‖ ≤ d q := by
  refine ContinuousLinearMap.opNorm_le_bound _ (d_pos s.exponent).le fun x => ?_
  have h := integral_mono_ae (Lp.memLp (reflectedOp s p k x)).integrable_sq
    (integrable_const ((d q * ‖x‖) ^ 2)) (by
      filter_upwards [reflectedOp_bound s p k x] with y hy
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hy 2))
  rw [← mass, mass_space,integral_const,probReal_univ,one_smul] at h
  exact le_of_sq_le_sq h (mul_nonneg (d_pos s.exponent).le (norm_nonneg _))

end GsqgSingular.Band
