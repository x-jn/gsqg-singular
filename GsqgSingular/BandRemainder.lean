/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandWave
public import GsqgSingular.MonotoneBandNorm

@[expose] public section

/-!
# A variational second-order remainder at the cutoff

Fix the mean-one null vector v of the critical block. At an interior
frequency k, testing the shifted form on v has error O((k_c-k)²).
Coercivity on the mean-zero difference of eigenvectors gives this
without assuming differentiable eigenvectors.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k c B t δ : ℝ} {x y v w z : Space ν}

theorem Level.remainder (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (hv : ⟪e ν,v⟫_ℝ = 1)
    (hw : Response ν q k B v w) :
    d q * ‖v-x‖ ^ 2 ≤ D ν q k B v + t * ⟪v,w⟫_ℝ ∧
    D ν q k B v + t * ⟪v,w⟫_ℝ =
      weak ν q k B 2 v (v-x) + t * ⟪w,v-x⟫_ℝ := by
  have h₁ : mean ν (v-x : Space ν) = 0 := by
    rw [mean_space,inner_sub_right,hv,hl.mean_one,sub_self]
  have h₂ := D_mean_zero s p (Lp.memLp (v-x)) hk.le hB h₁
  rw [mass_space] at h₂
  have h₃ := K_nonneg s p (Lp.memLp (w-y)) hk.le hB
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
  obtain ⟨T,hs',hT⟩ := form_bilinear s p k B 0
  have h₄ := weak_symm q k B 0 w y
  rw [hw,hl.response w,real_inner_comm y v,real_inner_comm w x] at h₄
  have h₅ := hl.eqn
  simp_rw [weak_eq hs hA] at h₅
  constructor
  · rw [D, ← hA, show v-x = v - (1:ℝ) • x by rw [one_smul],
      Hilbert.sub_sq _ hs,h₅,h₅,hA,real_inner_comm x y] at h₂
    rw [K,← hT,show w-y = w - (1:ℝ) • y by rw [one_smul],
      Hilbert.sub_sq _ hs', ← weak_eq hs' hT w, ← weak_eq hs' hT y,
      ← weak_eq hs' hT y,hw,hl.response w,hl.response y,real_inner_comm w x] at h₃
    unfold D
    rw [show (1:ℝ) • x = x by rw [one_smul]] at h₂
    linarith only [h₂,congrArg (t * ·) h₄,mul_nonneg hl.nonneg h₃,mul_nonneg hB (sq_nonneg ‖v-x‖)]
  rw [weak_eq hs hA,map_sub,hA,hs v x,h₅,inner_sub_right,real_inner_comm v w,D]
  linarith only [congrArg (t * ·) h₄]

def edgeTest (q R δ B : ℝ) :=
  4 * L q 1 0 * (q * δ ^ (q-1)) +
  edgeUpper q R δ B * √(2 / floorK q R δ ^ 2)

theorem level_residual (s : Scales q R ε) (p : Profile ε ν) (hδ : 0 < δ)
    (hk : δ ≤ k) (hB : 0 ≤ B) (hb : k ≤ kc ν q B)
    (he : Level ν q (kc ν q B) B 0 v z) (hw : Response ν q k B v w) :
    |D ν q k B v + tauSq ν q k B * ⟪v,w⟫_ℝ| ≤
      (edgeTest q R δ B ^ 2 / d q) * (kc ν q B - k) ^ 2 := by
  let c := kc ν q B
  have hk' := hδ.trans_le hk
  have hc : 0 < c := hk'.trans_le hb
  have hR : c ≤ R := (kc_lt s p hB).le
  obtain ⟨x,y,hl⟩ := (tauSq_closed s p hk' hB hb).2.2.2
  obtain ⟨h₁,h₂⟩ := hl.remainder s p hk' hB he.mean_one hw
  have h₃ := (he.variance s p hc hR hB).2.1
  have h₄ := hw.sq_bound s p hδ hk (hb.trans hR) hB h₃
  have h₅ : ‖w‖ ≤ √(2 / floorK q R δ ^ 2) := by
    simpa only [sqrt_sq (norm_nonneg w)] using sqrt_le_sqrt h₄
  have h₆ : ‖v‖ ≤ 2 := by nlinarith only [h₃]
  have h₇ := weak_change_bound s p (show (2:ℝ) ∈ Icc 0 2 by norm_num) hc.le hk'.le B B v (v-x)
  rw [he.eqn,neg_zero,zero_mul,sub_zero,Real.norm_eq_abs,sub_self,abs_zero,mul_zero,add_zero,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hk'.le hb s.exponent.1.le))] at h₇
  have h₈ := (frequency_power s hδ hk hb hR).2
  have h₉ := (tauSq_distance s p hδ hk hB hb).2
  have hL := L_nonneg s.exponent 1 0
  have hΔ := sub_nonneg.mpr hb
  have hq := s.exponent.1
  have h₁₀ : weak ν q k B 2 v (v-x) ≤
      4 * L q 1 0 * (q * δ ^ (q-1)) * (c-k) * ‖v-x‖ := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left h₈
      (by positivity : 0 ≤ 2 * L q 1 0)) h₆ (norm_nonneg _) (by positivity)
    exact (le_abs_self _).trans (h₇.trans (by
      linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (v-x))]))
  have h₁₁ := mul_le_mul_of_nonneg_left (real_inner_le_norm w (v-x)) hl.nonneg
  have h₁₂ := mul_le_mul h₉ h₅ (norm_nonneg _) (hl.nonneg.trans h₉)
  have h₁₃ : D ν q k B v + tauSq ν q k B * ⟪v,w⟫_ℝ ≤
      edgeTest q R δ B * (c-k) * ‖v-x‖ := by
    unfold edgeTest
    linarith only [h₂,h₁₀,h₁₁,mul_le_mul_of_nonneg_right h₁₂ (norm_nonneg (v-x))]
  have hd := d_pos s.exponent
  rw [abs_of_nonneg ((mul_nonneg hd.le (sq_nonneg _)).trans h₁),div_mul_eq_mul_div,
    le_div_iff₀ hd]
  have hsq := sq_nonneg (edgeTest q R δ B * (c-k) - d q * ‖v-x‖)
  linarith only [hsq,mul_le_mul_of_nonneg_left h₁ hd.le,mul_le_mul_of_nonneg_left h₁₃ hd.le]

end GsqgSingular.Band
