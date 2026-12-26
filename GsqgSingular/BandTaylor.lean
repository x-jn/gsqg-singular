/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandSeries
public import GsqgSingular.MonotoneBandStrict

@[expose] public section

/-!
# Quadratic remainder for the even form

Use the nonnegative series in h = 1 - k²/c². Its convergence at
h = 1 bounds all terms of order at least two in a single estimate.
-/

noncomputable section
open Set MeasureTheory Real
namespace GsqgSingular.Band

variable {q R ε k c h B : ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}

private theorem tail_bound {a : ℕ → ℝ} {u v : ℝ} (ha : ∀ n, 0 ≤ a n) (hz : a 0 = 0)
    (hh : h ∈ Icc (0:ℝ) 1) (hu : HasSum (fun n => h ^ n * a n) u) (hv : HasSum a v) :
    0 ≤ u - h * a 1 ∧ u - h * a 1 ≤ h ^ 2 * v := by
  have h₁ := hu.sub (hasSum_ite_eq (1:ℕ) (h * a 1))
  constructor
  · refine hasSum_le ?_ hasSum_zero h₁
    intro n
    by_cases hn : n = 1
    · simp [hn]
    · simp only [ite_eq_right hn, sub_zero]
      exact mul_nonneg (pow_nonneg hh.1 _) (ha n)
  refine hasSum_le ?_ h₁ (hv.mul_left (h ^ 2))
  intro n
  by_cases hn : n = 0
  · simp [hn,hz]
  by_cases hn' : n = 1
  · simp only [hn',ite_true,pow_one,sub_self]
    exact mul_nonneg (sq_nonneg _) (ha _)
  simp only [ite_eq_right hn', sub_zero]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hh.1 hh.2 (by omega : 2 ≤ n)) (ha n)

private theorem taylor_scalar {A C u : ℝ} (hc : 0 < c) (hk : k ∈ Icc (0:ℝ) c)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (he : 0 ≤ u - ((c ^ 2 - k ^ 2) / c ^ 2) * A ∧
      u - ((c ^ 2 - k ^ 2) / c ^ 2) * A ≤ ((c ^ 2 - k ^ 2) / c ^ 2) ^ 2 * C) :
    |u - (2*A/c) * (c-k)| ≤ ((A + 4*C) / c ^ 2) * (c-k) ^ 2 := by
  have h₁ : 0 ≤ (c ^ 2 - k ^ 2) / c ^ 2 :=
    div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hk.1 hk.2 2)) (sq_nonneg _)
  have h₂ : (c ^ 2 - k ^ 2) / c ^ 2 ≤ 2*(c-k)/c := by
    field_simp
    linarith only [sq_nonneg (c-k)]
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ h₂ 2) hC
  have h₄ := he.2.trans h₃
  have h₅ := he.1
  rw [abs_le]
  field_simp at h₄ h₅ ⊢
  constructor <;> linarith only [h₄,h₅,
    mul_nonneg hA (sq_nonneg (c-k)),mul_nonneg hC (sq_nonneg (c-k))]

variable [IsProbabilityMeasure ν]

theorem firstCoeff_pos (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hc : 0 < c) (hm : 0 < mass ν f) : 0 < formCoeff ν q c 2 1 f := by
  have hη : (2:ℝ) ∈ Icc 0 2 := by norm_num
  have h (u : ℝ) (hu : 0 < u) : 0 < heatCoeff q c 1 u * gaussForm ν u 2 f := by
    refine mul_pos ?_ (gaussForm_pos s p hf hu hη hm)
    have hh := heat_pos (q := q) (v := 0) hu
    have hd := damp_pos c u
    simp only [heatCoeff,one_ne_zero,ite_false,Nat.factorial_one,Nat.cast_one,pow_one]
    positivity
  refine mul_pos (pref_pos s.exponent) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (h u hu).le)
    (formCoeff_integrable s p hf hη c 1),
    inter_eq_right.mpr (show Ioi (0:ℝ) ⊆ Function.support
      (fun u => heatCoeff q c 1 u * gaussForm ν u 2 f) from
      fun u hu => (h u hu).ne'),volume_Ioi]
  exact ENNReal.zero_lt_top

theorem D_taylor (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hc : 0 < c) (B : ℝ) (hk : k ∈ Icc (0:ℝ) c) :
    |D ν q c B f - D ν q k B f - (2 * formCoeff ν q c 2 1 f / c) * (c-k)| ≤
      (formCoeff ν q c 2 1 f + 4 * (D ν q c B f - D ν q 0 B f)) / c ^ 2 * (c-k) ^ 2 := by
  let a (n : ℕ) := formCoeff ν q c 2 n f
  let h := (c ^ 2 - k ^ 2) / c ^ 2
  have hη : (2:ℝ) ∈ Icc 0 2 := by norm_num
  have ha (n : ℕ) : 0 ≤ a n := by
    refine mul_nonneg (pref_pos s.exponent).le (setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (heatCoeff_nonneg _ _ _ hu) (gaussForm_nonneg s p hf hu hη))
  have h₀ : a 0 = 0 := by simp [a,formCoeff,heatCoeff]
  have hh : h ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hk.1 hk.2 2)) (sq_nonneg _),
      (div_le_one (sq_pos_of_pos hc)).mpr (sub_le_self _ (sq_nonneg _))⟩
  have h₁ : √(1-h) * c = k := by
    have he : 1-h = (k/c) ^ 2 := by unfold h; field_simp; ring
    rw [he,sqrt_sq (div_nonneg hk.1 hc.le),div_mul_cancel₀ _ hc.ne']
  have hu := formCoeff_hasSum s p hf hη c B (show |h| ≤ 1 by rw [abs_of_nonneg hh.1]; exact hh.2)
  rw [h₁] at hu
  have hv := formCoeff_hasSum s p hf hη c B (show |(1:ℝ)| ≤ 1 by norm_num)
  simp only [one_pow,one_mul,sub_self,sqrt_zero,zero_mul] at hv
  exact taylor_scalar hc hk (ha 1) (sub_nonneg.mpr (form_mono_frequency s p hf hη le_rfl hc.le B))
    (tail_bound ha h₀ hh hu hv)

end GsqgSingular.Band
