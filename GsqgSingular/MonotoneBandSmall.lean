/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandRows
public import GsqgSingular.MonotoneBandNormalization

@[expose] public section

/-!
# Bounds before truncating the coupled equations

Use the mean-one normalization. Write x for the even vector, y for
the odd response and z = t y, where t is the squared phase speed.
The two gaps control the variance of z and hence its mean. None of
these estimates require pointwise boundedness of either vector.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B t : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {x y : Space ν}

theorem e_inner_self (ν : Measure ℝ) [IsProbabilityMeasure ν] : ⟪e ν,e ν⟫_ℝ = 1 := by
  rw [← mean_space,mean,integral_congr_ae (e_ae ν),integral_const,probReal_univ,one_smul]

theorem e_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν] : 0 ≤ e ν :=
  (Lp.coeFn_nonneg _).mp ((e_ae ν).mono fun _ he => zero_le_one.trans he.symm.le)

theorem Scales.fourteen (s : Scales q R ε) : 14 * d q ≤ gap q R := by
  linarith only [s.tall,L_nonneg s.exponent R 0]

theorem shear_active (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) : B ∈ Icc 0 (4 * d q) := by
  apply shear_range s p
  exact ⟨hB,le_of_not_gt fun h => (hk.trans_le hc).ne' (kc_zero s p h.le)⟩

theorem gamma_gap_bound (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : B ∈ Icc 0 (4 * d q)) {u : ℝ} (hu : u ∈ I ε) :
    bandGamma ν q k B u ≤ gap q R / 2 := by
  have h := (bandGamma_bounds s p hk hB.1 hu).2.trans (min_le_right _ _)
  linarith only [h,hB.2,s.tall,d_pos s.exponent,L_nonneg s.exponent R 0]

theorem K_constant_gap (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : B ∈ Icc 0 (4 * d q)) :
    K ν q k B (e ν) ≤ gap q R / 2 := by
  have h : formOp s p k B 0 (e ν) ≤ (gap q R / 2) • e ν := by
    rw [← liftK_zero]
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [liftK_e_ae s p hk hB.1 0,p.strip,Lp.coeFn_smul (gap q R/2) (e ν),
      e_ae ν] with u hu hs ha he
    rw [hu,add_zero,ha,Pi.smul_apply,smul_eq_mul,he,mul_one]
    exact gamma_gap_bound s p hk hB hs
  have hi := inner_mono_space (e_nonneg ν) h
  rw [formOp_self,real_inner_smul_right,e_inner_self,mul_one] at hi
  exact hi

theorem Level.small_energy (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) :
    0 ≤ ⟪x,t • y⟫_ℝ ∧ ⟪x,t • y⟫_ℝ ≤ 2 * d q := by
  have h := D_gap s p (Lp.memLp x) ⟨hk.le,hr⟩ hB
  rw [hl.diag s p,Band.variance,mean_space,hl.mean_one,mass_space,one_pow] at h
  have h₁ := (hl.variance s p hk hr hB).1
  have h₂ : 2 * d q ≤ gap q R := by linarith only [s.gap_large,d_pos s.exponent]
  rw [real_inner_smul_right]
  exact ⟨mul_nonneg hl.nonneg (hl.response.positive s p hk hB hl.nonzero).le,
    by linarith only [h,mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h₁),
      mul_nonneg hB (sq_nonneg ‖x‖)]⟩

theorem Level.small_rate (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : B ∈ Icc 0 (4 * d q)) :
    t ≤ gap q R * d q := by
  have hp := hl.response.positive s p hk hB.1 hl.nonzero
  have hc : 1 ≤ gap q R / 2 * ⟪x,y⟫_ℝ := by
    obtain ⟨T,hs,hT⟩ := form_bilinear s p k B 0
    have h := K_nonneg s p (Lp.memLp (e ν - (⟪x,y⟫_ℝ)⁻¹ • y)) hk.le hB.1
    rw [K,← hT,Hilbert.sub_sq _ hs,← weak_eq hs hT y,← weak_eq hs hT y,
      hl.response _,hl.response _,real_inner_comm (e ν) x,hl.mean_one,hT] at h
    field_simp at h
    have h₁ := K_constant_gap s p ⟨hk.le,hr⟩ hB
    unfold K at h₁
    linarith only [h,mul_le_mul_of_nonneg_right h₁ hp.le]
  have he := (hl.small_energy s p hk hr hB.1).2
  rw [real_inner_smul_right] at he
  linarith only [mul_le_mul_of_nonneg_left hc hl.nonneg,mul_le_mul_of_nonneg_left he s.gap_pos.le]

theorem Level.odd_equation (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) : formOp s p k B 0 y = x :=
  ext_inner_right ℝ fun w => by rw [formOp_inner,hl.response w]

theorem Level.even_equation (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) : formOp s p k B 2 x = -(t • y) :=
  ext_inner_right ℝ fun w => by
    rw [formOp_inner,hl.eqn,inner_neg_left,real_inner_smul_left,neg_mul]

theorem centered_norm (x : Space ν) :
    ‖x - ⟪e ν,x⟫_ℝ • e ν‖ ^ 2 = variance ν x := by
  have he : ‖e ν‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq,e_inner_self]
  rw [variance,mean_space,mass_space,norm_sub_sq_real,real_inner_smul_right,
    real_inner_comm (e ν) x,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he]
  ring

theorem Level.small_variance (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : B ∈ Icc 0 (4 * d q)) :
    Band.variance ν (t • y : Space ν) ≤ 2 * d q ^ 2 := by
  have h := K_gap s p (Lp.memLp (t • y)) ⟨hk.le,hr⟩ hB.1
  rw [K,← formOp_self s p,map_smul,hl.odd_equation s p,real_inner_smul_right,
    real_inner_comm x (t • y)] at h
  apply le_of_mul_le_mul_left _ s.gap_pos
  linarith only [h,mul_nonneg (Klo_pos s hk hB.1).le (mass_nonneg ν (t • y : Space ν)),
    mul_le_mul_of_nonneg_left (hl.small_energy s p hk hr hB.1).2 hl.nonneg,
    mul_le_mul_of_nonneg_right (hl.small_rate s p hk hr hB) (d_pos s.exponent).le]

theorem Level.small_mean (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : B ∈ Icc 0 (4 * d q)) :
    |⟪e ν,t • y⟫_ℝ| ≤ 4 * d q := by
  let z := t • y
  let w := z - ⟪e ν,z⟫_ℝ • e ν
  have hx : ‖x - e ν‖ ≤ 1 := by
    have h := centered_norm x
    rw [Band.variance,mass_space,mean_space,hl.mean_one,one_smul] at h
    nlinarith only [h,(hl.variance s p hk hr hB.1).2.1]
  have hw : ‖w‖ ≤ 2 * d q := by
    apply le_of_sq_le_sq _ (by have := d_pos s.exponent; positivity)
    unfold w z
    rw [centered_norm]
    linarith only [hl.small_variance s p hk hr hB,sq_nonneg (d q)]
  have hc := (abs_real_inner_le_norm (x - e ν) w).trans
    (mul_le_mul hx hw (norm_nonneg _) zero_le_one)
  have he : ⟪x - e ν,w⟫_ℝ = ⟪x,z⟫_ℝ - ⟪e ν,z⟫_ℝ := by
    unfold w
    have ha : ⟪x-e ν,⟪e ν,z⟫_ℝ • e ν⟫_ℝ = 0 := by
      rw [real_inner_smul_right,inner_sub_left,real_inner_comm (e ν) x,hl.mean_one,
        e_inner_self,sub_self,mul_zero]
    rw [inner_sub_right,ha,sub_zero,inner_sub_left]
  rw [he,one_mul,abs_le] at hc
  have ht := hl.small_energy s p hk hr hB.1
  change 0 ≤ ⟪x,z⟫_ℝ ∧ ⟪x,z⟫_ℝ ≤ 2 * d q at ht
  change |⟪e ν,z⟫_ℝ| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hc.1,hc.2,ht.1,ht.2]

end GsqgSingular.Band
