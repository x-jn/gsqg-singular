/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszNull
public import GsqgSingular.MonotoneBandRayleigh
public import GsqgSingular.BandTaylor
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# A two-sided quadratic estimate at the line threshold

This extends the series estimate in `BandTaylor` to the stable side.
The unit vector is fixed at the unperturbed threshold. The first
coefficient agrees with the derivative of the variational bottom.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Profile Space kc m D formCoeff)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε b k : ℝ}

private theorem signed_tail {a : ℕ → ℝ} {u v h : ℝ} (ha : ∀ n, 0 ≤ a n) (hz : a 0 = 0)
    (hh : |h| ≤ 1) (hu : HasSum (fun n => h^n * a n) u) (hv : HasSum a v) :
    |u - h*a 1| ≤ h^2*v := by
  have h₁ := hu.sub (hasSum_ite_eq (1:ℕ) (h*a 1))
  have he (n : ℕ) : |h^n * a n - (if n = 1 then h*a 1 else 0)| ≤ h^2*a n := by
    by_cases hn : n = 0
    · simp [hn,hz]
    by_cases hn' : n = 1
    · simp only [hn',ite_true,pow_one,sub_self,abs_zero]
      exact mul_nonneg (sq_nonneg _) (ha _)
    rw [ite_eq_right hn',sub_zero,abs_mul,abs_pow,abs_of_nonneg (ha _),← sq_abs h]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (abs_nonneg _) hh (by omega : 2 ≤ n)) (ha n)
  exact abs_le.mpr ⟨hasSum_le (fun n => (abs_le.mp (he n)).1) (hv.mul_left (h^2)).neg h₁,
    hasSum_le (fun n => (abs_le.mp (he n)).2) h₁ (hv.mul_left (h^2))⟩

private theorem signed_scalar {A C u : ℝ} (hb : 0 < b) (hk : k ∈ Icc 0 (5*b/4))
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (he : |u - ((b^2-k^2)/b^2)*A| ≤ ((b^2-k^2)/b^2)^2*C) :
    |u - (2*A/b)*(b-k)| ≤ ((A+9*C)/b^2)*(b-k)^2 := by
  have hm : (b+k)^2 ≤ (3*b)^2 := pow_le_pow_left₀ (add_nonneg hb.le hk.1)
    (by linarith only [hk.2,hb]) _
  have hsq : ((b^2-k^2)/b^2)^2 ≤ 9/b^2*(b-k)^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (b-k))]
  have ha := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right hsq hC))
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := ha
  field_simp at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,mul_nonneg hA (sq_nonneg (b-k))]

def lineSlope (ν : Measure ℝ) [IsProbabilityMeasure ν] (q b : ℝ) (x : Space ν) :=
  2*formCoeff ν q b 2 1 x / b

def lineRemainder (ν : Measure ℝ) [IsProbabilityMeasure ν] (q b : ℝ) (x : Space ν) :=
  (formCoeff ν q b 2 1 x + 9*(D ν q b 0 x - D ν q 0 0 x))/b^2

theorem line_taylor (s : Scales q R ε) (p : Profile ε ν) (hb : 0 < b)
    (hk : k ∈ Icc 0 (5*b/4)) (x : Space ν) :
    |D ν q b 0 x - D ν q k 0 x - lineSlope ν q b x * (b-k)| ≤
      lineRemainder ν q b x * (b-k)^2 := by
  let a (n : ℕ) := formCoeff ν q b 2 n x
  let h := (b^2-k^2)/b^2
  have hη : (2:ℝ) ∈ Icc 0 2 := by norm_num
  have ha (n : ℕ) : 0 ≤ a n := by
    refine mul_nonneg (Band.pref_pos s.exponent).le
      (setIntegral_nonneg measurableSet_Ioi fun u hu =>
        mul_nonneg (Band.heatCoeff_nonneg _ _ _ hu)
          (Band.gaussForm_nonneg s p (Lp.memLp x) hu hη))
  have h₀ : a 0 = 0 := by simp [a,formCoeff,Band.heatCoeff]
  have hh : |h| ≤ 1 := by
    refine abs_le.mpr ⟨(le_div_iff₀ (sq_pos_of_pos hb)).mpr ?_,
      (div_le_one (sq_pos_of_pos hb)).mpr (sub_le_self _ (sq_nonneg _))⟩
    linarith only [pow_le_pow_left₀ hk.1 hk.2 2,sq_nonneg b]
  have h₁ : √(1-h)*b = k := by
    have he : 1-h = (k/b)^2 := by unfold h; field_simp; ring
    rw [he,sqrt_sq (div_nonneg hk.1 hb.le),div_mul_cancel₀ _ hb.ne']
  have hu := Band.formCoeff_hasSum s p (Lp.memLp x) hη b 0 hh
  rw [h₁] at hu
  have hv := Band.formCoeff_hasSum s p (Lp.memLp x) hη b 0 (show |(1:ℝ)| ≤ 1 by norm_num)
  simp only [one_pow,one_mul,sub_self,sqrt_zero,zero_mul] at hv
  exact signed_scalar hb hk (ha 1)
    (sub_nonneg.mpr (Band.form_mono_frequency s p (Lp.memLp x) hη le_rfl hb.le 0))
    (signed_tail ha h₀ hh hu hv)

private theorem derivative_of_quadratic {f : ℝ → ℝ} {a C : ℝ} (hb : 0 < b)
    (h : ∀ k ∈ Icc 0 (5*b/4), |f b - f k - a*(b-k)| ≤ C*(b-k)^2) :
    HasDerivAt f a b := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun k => C*|b-k|) (𝓝[≠] b) (𝓝 0) := by
    have hc : Continuous (fun k => C*|b-k|) := by fun_prop
    simpa only [sub_self,abs_zero,mul_zero] using
      (hc.continuousWithinAt (x:=b) (s:={b}ᶜ)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hb (show b < 5*b/4 by linarith))] with k hk hk'
  have hn := sub_ne_zero.mpr (show b ≠ k from Ne.symm hk)
  have he : _root_.slope f b k - a = (f b - f k - a*(b-k))/(b-k) := by
    rw [slope_def_field]
    have hn' := sub_ne_zero.mpr (show k ≠ b from hk)
    field_simp
    ring
  rw [Real.norm_eq_abs,he,abs_div,div_le_iff₀ (abs_pos.mpr hn),mul_assoc,← sq,sq_abs]
  exact h k hk'

theorem lineSlope_derivative (s : Scales q R ε) (p : Profile ε ν)
    (hb : 0 < b) (v : Space ν) :
    HasDerivAt (fun k => D ν q k 0 v) (lineSlope ν q b v) b :=
  derivative_of_quadratic hb (fun _ hk => line_taylor s p hb hk v)

theorem OriginVector.slope {v : Space ν} (h : OriginVector ν q (kc ν q 0) v)
    (s : Scales q R ε) (p : Profile ε ν) :
    0 < lineSlope ν q (kc ν q 0) v ∧
    HasDerivAt (fun k => m ν q k 0) (lineSlope ν q (kc ν q 0) v) (kc ν q 0) := by
  have hb := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have hR := Band.kc_lt s p (le_refl 0)
  have hm : Band.mass ν v = 1 := by rw [Band.mass_space,h.1,one_pow]
  have hf := Band.firstCoeff_pos s p (Lp.memLp v) hb (by rw [hm]; norm_num)
  refine ⟨div_pos (mul_pos (by norm_num) hf) hb,?_⟩
  have hd := lineSlope_derivative s p hb v
  have hh := (Band.m_frequency_hasDerivWithinAt s p ⟨hb,hR.le⟩
    ⟨le_rfl,mul_nonneg (by norm_num) (Band.d_pos s.exponent).le⟩).hasDerivAt
      (Icc_mem_nhds hb hR)
  have hmin : IsLocalMin (fun k => D ν q k 0 v - m ν q k 0) (kc ν q 0) := by
    filter_upwards [Ioi_mem_nhds hb] with k hk
    have ht := Band.m_test s p (mem_Ioi.mp hk).le (le_refl 0) (Lp.memLp v)
    rw [hm,mul_one] at ht
    change D ν q (kc ν q 0) 0 v - m ν q (kc ν q 0) 0 ≤ _
    rw [h.D_zero s p,Band.kc_root s p ⟨le_rfl,(Band.Bstar_pos s p).le⟩,sub_zero]
    exact sub_nonneg.mpr ht
  rw [sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hd.sub hh))]
  exact hh

end GsqgSingular.Riesz
