/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandDifference
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Uniform variation of the phase rate away from zero frequency

The comparisons use the actual inverse kernel equations at two
frequencies. No derivative of an eigenvector is needed.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} {q R ε k h δ B t u : ℝ} {x y z w : Space ν}

def floorK (q R δ : ℝ) := oddLow q R * δ ^ 2
def variation (q R δ : ℝ) := oddHigh q * (2 / floorK q R δ ^ 2)
def ceiling (q R B : ℝ) := 4 * d q * Khi q R B
def derivativeLow (q R : ℝ) := slope q R * (q * R ^ (q-1))
def edgeWindow (q R δ : ℝ) := derivativeLow q R / (4 * R * variation q R δ)

theorem floorK_pos (s : Scales q R ε) (hδ : 0 < δ) : 0 < floorK q R δ :=
  mul_pos (oddLow_pos s.exponent s.Rpos) (sq_pos_of_pos hδ)

theorem variation_pos (s : Scales q R ε) (hδ : 0 < δ) : 0 < variation q R δ := by
  have := floorK_pos s hδ
  exact mul_pos (oddHigh_pos s) (by positivity)

theorem Khi_pos (s : Scales q R ε) (hk : 0 < k) (hB : 0 ≤ B) : 0 < Khi q k B := by
  have := oddHigh_pos s
  unfold Khi
  positivity

theorem Khi_mono (s : Scales q R ε) (hk : 0 ≤ k) (hkh : k ≤ h) (B : ℝ) :
    Khi q k B ≤ Khi q h B :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hkh 2)
    (oddHigh_pos s).le)

theorem derivativeLow_pos (s : Scales q R ε) : 0 < derivativeLow q R :=
  mul_pos (slope_pos s.exponent R) (mul_pos s.exponent.1 (rpow_pos_of_pos s.Rpos _))

theorem edgeWindow_pos (s : Scales q R ε) (hδ : 0 < δ) : 0 < edgeWindow q R δ :=
  div_pos (derivativeLow_pos s) (mul_pos (mul_pos (by norm_num) s.Rpos) (variation_pos s hδ))

theorem frequency_power (s : Scales q R ε) (hδ : 0 < δ)
    (hk : δ ≤ k) (hkh : k ≤ h) (hR : h ≤ R) :
    q * R ^ (q-1) * (h-k) ≤ h ^ q - k ^ q ∧
    h ^ q - k ^ q ≤ q * δ ^ (q-1) * (h-k) := by
  obtain rfl | hkh := hkh.eq_or_lt
  · simp
  have hf : Continuous (fun x : ℝ => x ^ q) :=
    continuous_id.rpow_const (fun _ => Or.inr s.exponent.1.le)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ q)
    (fun x => q * x ^ (q-1)) hkh hf.continuousOn (fun x hx =>
      hasDerivAt_rpow_const (Or.inl ((hδ.trans_le hk).trans hx.1).ne'))
  have hn := sub_nonpos.mpr s.exponent.2.le
  have h₁ := rpow_le_rpow_of_nonpos ((hδ.trans_le hk).trans hc.1) (hc.2.le.trans hR) hn
  have h₂ := rpow_le_rpow_of_nonpos hδ (hk.trans hc.1.le) hn
  rw [← (eq_div_iff (sub_pos.mpr hkh).ne').mp he]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ s.exponent.1.le)
    (sub_nonneg.mpr hkh.le),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ s.exponent.1.le)
    (sub_nonneg.mpr hkh.le)⟩

variable [IsProbabilityMeasure ν]

theorem Response.ceiling (hy : Response ν q k B x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B)
    (hx : ⟪e ν,x⟫_ℝ = 1) : 1 ≤ Khi q R B * ⟪x,y⟫_ℝ := by
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  exact (hy.lower s p hk hB hx).trans (mul_le_mul_of_nonneg_right (Khi_mono s hk.le hr B)
    (hy.positive s p hk hB hn).le)

theorem Response.sq_bound (hy : Response ν q k B x y) (s : Scales q R ε)
    (p : Profile ε ν) (hδ : 0 < δ) (hk : δ ≤ k) (hr : k ≤ R)
    (hB : 0 ≤ B) (hx : ‖x‖ ^ 2 ≤ 2) :
    ‖y‖ ^ 2 ≤ 2 / floorK q R δ ^ 2 := by
  have hp := floorK_pos s hδ
  have h₁ : floorK q R δ ≤ Klo q R k B := le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hk 2) (oddLow_pos s.exponent s.Rpos).le)
    (le_add_of_nonneg_left (by positivity))
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (norm_nonneg y)).trans
    (hy.norm_bound s p ⟨hδ.le.trans hk,hr⟩ hB)
  rw [le_div_iff₀ (by positivity : 0 < floorK q R δ ^ 2), mul_comm, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h₂ 2).trans hx

theorem Response.step_upper (hy : Response ν q k B x y) (hz : Response ν q h B x z)
    (s : Scales q R ε) (p : Profile ε ν) (hδ : 0 < δ) (hk : δ ≤ k)
    (hkh : k ≤ h) (hr : h ≤ R) (hB : 0 ≤ B) (hx : ‖x‖ ^ 2 ≤ 2) :
    |⟪x,y⟫_ℝ - ⟪x,z⟫_ℝ| ≤ variation q R δ * (h ^ 2 - k ^ 2) := by
  have hk' := hδ.le.trans hk
  have h₂ := sub_nonneg.mpr (pow_le_pow_left₀ hk' hkh 2)
  have ho := mul_nonneg (oddHigh_pos s).le h₂
  have hl := mul_nonneg (mul_nonneg (oddLow_pos s.exponent s.Rpos).le h₂) (sq_nonneg ‖z‖)
  have h₃ := hy.diff hz s p hk' hkh hr hB
  have h₄ : variance ν z ≤ ‖z‖ ^ 2 := by rw [variance,mass_space]; exact sub_le_self _ (sq_nonneg _)
  have h₅ := mul_le_mul_of_nonneg_left (h₄.trans (hz.sq_bound s p hδ (hk.trans hkh) hr hB hx)) ho
  have h₆ := mul_le_mul_of_nonneg_left (hy.sq_bound s p hδ hk (hkh.trans hr) hB hx) ho
  rw [abs_le,variation]
  constructor <;> linarith only [h₃.1,h₃.2,h₅,h₆,hl]

theorem tauSq_upper (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hB : 0 ≤ B) (hb : k ≤ kc ν q B) :
    tauSq ν q k B ≤ 4 * d q * Khi q k B := by
  have hg := (tauSq_closed s p hk hB hb).2.2.1
  exact hg.trans (mul_le_mul_of_nonneg_right (by linarith only [m_lower s p hk.le hB,hB])
    (Khi_pos s hk hB).le)

theorem tauSq_ceiling (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hB : 0 ≤ B) (hb : k ≤ kc ν q B) : tauSq ν q k B ≤ ceiling q R B :=
  (tauSq_upper s p hk hB hb).trans (mul_le_mul_of_nonneg_left
    (Khi_mono s hk.le (hb.trans (kc_lt s p hB).le) B)
    (mul_nonneg (by norm_num) (d_pos s.exponent).le))

theorem Level.step (hl : Level ν q k B t x y) (hl' : Level ν q h B u z w)
    (s : Scales q R ε) (p : Profile ε ν) (hδ : 0 < δ) (hk : δ ≤ k)
    (hkh : k ≤ h) (hr : h ≤ R) (hB : 0 ≤ B) :
    (u - t) * ⟪z,w⟫_ℝ ≤
        -slope q R * (h ^ q - k ^ q) + t * variation q R δ * (h ^ 2 - k ^ 2) ∧
    (t - u) * ⟪x,y⟫_ℝ ≤
        4 * L q 1 0 * (h ^ q - k ^ q) + u * variation q R δ * (h ^ 2 - k ^ 2) := by
  have hk' := hδ.trans_le hk
  have hh := hk'.trans_le hkh
  have hkR := hkh.trans hr
  constructor
  · obtain ⟨r,hs⟩ := response_exists s p hk' hkR hB z
    have hv := (hl'.variance s p hh hr hB).2.1
    have hd := (hl'.D_difference s p hh hr hB hk'.le hkh hr).1
    have he := (abs_le.mp (hs.step_upper hl'.response s p hδ hk hkh hr hB hv)).2
    linarith only [hd, hl'.diag s p, hl.test s p hk'.le hB hs,
      mul_le_mul_of_nonneg_left he hl.nonneg]
  · obtain ⟨r,hs⟩ := response_exists s p hh hr hB x
    have hv := (hl.variance s p hk' hkR hB).2.1
    have hd := (hl.D_difference s p hk' hkR hB hk'.le hkh hr).2
    have he := (abs_le.mp (hl.response.step_upper hs s p hδ hk hkh hr hB hv)).1
    linarith only [hd,hl.diag s p,hl'.test s p hh.le hB hs,
      mul_le_mul_of_nonneg_left he hl'.nonneg]

private theorem cancel_response {M z α β : ℝ} (hM : 0 ≤ M) (hz : 1 ≤ M * z)
    (h : α * z ≤ β) (hb : 0 ≤ β) : α ≤ M * β := by
  rcases le_total α 0 with hn | hp
  · exact hn.trans (mul_nonneg hM hb)
  linarith only [mul_le_mul_of_nonneg_left hz hp,mul_le_mul_of_nonneg_left h hM]

def modulus (q R δ B k : ℝ) := Khi q R B *
  (4 * L q 1 0 * k ^ q + ceiling q R B * variation q R δ * k ^ 2)

theorem tauSq_change (s : Scales q R ε) (p : Profile ε ν) (hδ : 0 < δ) (hk : δ ≤ k)
    (hkh : k ≤ h) (hr : h ≤ kc ν q B) (hB : 0 ≤ B) :
    dist (tauSq ν q h B) (tauSq ν q k B) ≤ modulus q R δ B h - modulus q R δ B k := by
  have hk' := hδ.trans_le hk
  have hh := hk'.trans_le hkh
  have hR := hr.trans (kc_lt s p hB).le
  have hδ₁ := sub_nonneg.mpr (rpow_le_rpow hk'.le hkh s.exponent.1.le)
  have hδ₂ := sub_nonneg.mpr (pow_le_pow_left₀ hk'.le hkh 2)
  obtain ⟨x,y,hl⟩ := (tauSq_closed s p hk' hB (hkh.trans hr)).2.2.2
  obtain ⟨z,w,hl'⟩ := (tauSq_closed s p hh hB hr).2.2.2
  obtain ⟨h₁,h₂⟩ := hl.step hl' s p hδ hk hkh hR hB
  have h₃ := Khi_pos s s.Rpos hB
  have h₄ := mul_nonneg (variation_pos s hδ).le hδ₂
  have h₅ := mul_nonneg (L_nonneg s.exponent 1 0) hδ₁
  let U := 4 * L q 1 0 * (h ^ q - k ^ q) + ceiling q R B * variation q R δ * (h ^ 2 - k ^ 2)
  have hu : 0 ≤ U := by
    have := d_pos s.exponent
    have hh' : 0 ≤ ceiling q R B := by unfold ceiling; positivity
    unfold U
    linarith only [h₅,mul_nonneg hh' h₄]
  have heu : modulus q R δ B h - modulus q R δ B k = Khi q R B * U := by
    unfold modulus U
    ring
  rw [Real.dist_eq, abs_le, heu, neg_le, neg_sub]
  constructor
  · refine cancel_response h₃.le
      (hl.response.ceiling s p hk' (hkh.trans hR) hB hl.mean_one) ?_ hu
    unfold U
    linarith only [h₂,mul_le_mul_of_nonneg_right (tauSq_ceiling s p hh hB hr) h₄]
  · refine cancel_response h₃.le (hl'.response.ceiling s p hh hR hB hl'.mean_one) ?_ hu
    unfold U
    linarith only [h₁,h₅,mul_nonneg (slope_pos s.exponent R).le hδ₁,
      mul_le_mul_of_nonneg_right (tauSq_ceiling s p hk' hB (hkh.trans hr)) h₄]

theorem tauSq_continuous (s : Scales q R ε) (p : Profile ε ν)
    (hδ : 0 < δ) (hB : 0 ≤ B) :
    ContinuousOn (fun k => tauSq ν q k B) (Icc δ (kc ν q B)) := by
  have hm : Continuous (modulus q R δ B) := by
    have hq := s.exponent.1.le
    unfold modulus
    fun_prop
  refine Metric.continuousOn_iff.mpr fun x hx η hη => ?_
  obtain ⟨ρ,hρ,hh⟩ := Metric.continuousAt_iff.mp (hm.continuousAt (x := x)) η hη
  refine ⟨ρ,hρ,fun y hy hxy => lt_of_le_of_lt ?_ (hh hxy)⟩
  rcases le_total x y with he | he
  · rw [Real.dist_eq (modulus _ _ _ _ _)]
    exact (tauSq_change s p hδ hx.1 he hy.2 hB).trans (le_abs_self _)
  rw [dist_comm,dist_comm (modulus _ _ _ _ _), Real.dist_eq (modulus _ _ _ _ _)]
  exact (tauSq_change s p hδ hy.1 he hx.2 hB).trans (le_abs_self _)

/-- Small levels cannot recur at a larger frequency. The numerical
window is uniform in nonnegative shear. -/
theorem tauSq_falls (s : Scales q R ε) (p : Profile ε ν) (hδ : 0 < δ)
    (hk : δ ≤ k) (hkh : k < h) (hr : h ≤ kc ν q B) (hB : 0 ≤ B)
    (ht : tauSq ν q k B ≤ edgeWindow q R δ) :
    tauSq ν q h B < tauSq ν q k B := by
  have hk' := hδ.trans_le hk
  have hh := hk'.trans hkh
  have hR := hr.trans (kc_lt s p hB).le
  obtain ⟨x,y,hl⟩ := (tauSq_closed s p hk' hB (hkh.le.trans hr)).2.2.2
  obtain ⟨z,w,hl'⟩ := (tauSq_closed s p hh hB hr).2.2.2
  have h₁ := (hl.step hl' s p hδ hk hkh.le hR hB).1
  have h₂ := mul_le_mul_of_nonneg_left (frequency_power s hδ hk hkh.le hR).1
    (slope_pos s.exponent R).le
  have h₃ : h ^ 2 - k ^ 2 ≤ 2 * R * (h-k) := by
    linarith only [mul_le_mul_of_nonneg_right
      (show h + k ≤ 2 * R by linarith) (sub_nonneg.mpr hkh.le)]
  have hv := variation_pos s hδ
  have hp := s.Rpos
  have h₄ := (le_div_iff₀ (by positivity : 0 < 4 * R * variation q R δ)).mp ht
  have h₅ := mul_pos (derivativeLow_pos s) (sub_pos.mpr hkh)
  have h₆ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hl.nonneg hv.le)
  have h₇ := mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr hkh.le)
  by_contra! hn
  have h₈ := mul_nonneg (sub_nonneg.mpr hn)
    (hl'.response.positive s p hh hB hl'.nonzero).le
  unfold derivativeLow at h₅ h₇
  linarith only [h₁,h₂,h₅,h₆,h₇,h₈]

end GsqgSingular.Band
