/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandTwin
public import GsqgSingular.MonotoneBandNorm

@[expose] public section

/-!
# Variation of the growth rate in the imposed shear

The constants work down to arbitrarily small positive frequencies.
We compare the two inverse forms by the resolvent identity and
do not differentiate the eigenvectors.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} {q R ε k δ b B t u : ℝ} {x y z w : Space ν}

def ratioK (q R : ℝ) := 2 + oddHigh q / oddLow q R
def shearRise (q R : ℝ) := 10 * d q * ratioK q R ^ 2
def shearFall (q R : ℝ) := 5 / 2 * Khi q R (4 * d q)
def shearBound (q R : ℝ) := max (shearRise q R) (shearFall q R)

theorem ratioK_pos (s : Scales q R ε) : 0 < ratioK q R := by
  have := oddHigh_pos s
  have := oddLow_pos s.exponent s.Rpos
  unfold ratioK
  positivity

theorem Khi_le (s : Scales q R ε) (k : ℝ) (hB : 0 ≤ B) :
    Khi q k B ≤ ratioK q R * Klo q R k B := by
  have hp := oddLow_pos s.exponent s.Rpos
  have h₁ : 2 ≤ ratioK q R := le_add_of_nonneg_right (div_nonneg (oddHigh_pos s).le hp.le)
  have h₂ : oddHigh q ≤ ratioK q R * oddLow q R := by
    rw [← div_le_iff₀ hp]
    exact le_add_of_nonneg_left (by norm_num)
  unfold Khi Klo
  linarith only [mul_le_mul_of_nonneg_right h₁ hB,hB,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg k)]

theorem shearRise_pos (s : Scales q R ε) : 0 < shearRise q R :=
  mul_pos (mul_pos (by norm_num) (d_pos s.exponent)) (sq_pos_of_pos (ratioK_pos s))

theorem shearFall_pos (s : Scales q R ε) : 0 < shearFall q R :=
  mul_pos (by norm_num) (Khi_pos s s.Rpos (mul_nonneg (by norm_num) (d_pos s.exponent).le))

theorem shearBound_pos (s : Scales q R ε) : 0 < shearBound q R :=
  (shearRise_pos s).trans_le (le_max_left _ _)

variable [IsProbabilityMeasure ν]

theorem kc_anti (s : Scales q R ε) (p : Profile ε ν)
    (hb : 0 ≤ b) (hbB : b ≤ B) : kc ν q B ≤ kc ν q b := by
  rcases le_total (Bstar ν q) B with h | h
  · rw [kc_zero s p h]
    exact kc_nonneg _ _ _
  obtain he | hh := hbB.eq_or_lt
  · exact he ▸ le_rfl
  exact (kc_strict s p hb hh h).le

theorem Response.shear (hy : Response ν q k b x y) (hz : Response ν q k B x z)
    (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k) (hb : 0 ≤ b) (hbB : b ≤ B) :
    3 / 4 * (B-b) * ‖z‖ ^ 2 ≤ ⟪x,y⟫_ℝ - ⟪x,z⟫_ℝ ∧
    ⟪x,y⟫_ℝ - ⟪x,z⟫_ℝ ≤ 5 / 4 * (B-b) * ‖y‖ * ‖z‖ := by
  have hΔ := sub_nonneg.mpr hbB
  constructor
  · have h := hy.comparison s p hk hb z
    have h₁ := (Y_bounds s p (Lp.memLp z)).1
    rw [mass_space] at h₁
    have h₂ : K ν q k B z - K ν q k b z = (B-b) * Y ν z := by unfold K form; ring
    rw [hz.self s p] at h₂
    linarith only [h,h₂,mul_le_mul_of_nonneg_left h₁ hΔ]
  have h := weak_change_bound s p (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 2) hk hk b B y z
  rw [weak_symm _ _ B _ y z,hz y,hy z,sub_self,abs_zero,mul_zero,zero_add,
    abs_of_nonneg hΔ,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem Response.scaled_norm (hy : Response ν q k B x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) :
    Khi q k B * ‖y‖ ≤ ratioK q R * ‖x‖ := by
  refine (mul_le_mul_of_nonneg_right (Khi_le s k hB) (norm_nonneg y)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hy.norm_bound s p hk hB) (ratioK_pos s).le

theorem Response.mixed_norm (hy : Response ν q k b x y) (hz : Response ν q k B x z)
    (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hx : ⟪e ν,x⟫_ℝ = 1) (hx' : ‖x‖ ^ 2 ≤ 2) :
    Khi q k b * ‖y‖ * ‖z‖ ≤ 2 * ratioK q R ^ 2 * ⟪x,z⟫_ℝ := by
  have h₁ := hy.scaled_norm s p ⟨hk.le,hr⟩ hb
  have h₂ := hz.scaled_norm s p ⟨hk.le,hr⟩ hB
  have h₃ := (ratioK_pos s).le
  have h₄ := (Khi_pos s hk hB).le
  have h₅ := mul_le_mul h₁ h₂ (mul_nonneg h₄ (norm_nonneg z))
    (mul_nonneg h₃ (norm_nonneg x))
  apply le_of_mul_le_mul_left _ (Khi_pos s hk hB)
  linarith only [h₅, mul_le_mul_of_nonneg_left hx' (sq_nonneg (ratioK q R)),
    mul_le_mul_of_nonneg_left (hz.lower s p hk hB hx) (sq_nonneg (ratioK q R))]

theorem tauSq_shear_up (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hb : 0 ≤ b) (hbB : b ≤ B) (hr : k ≤ kc ν q B) :
    tauSq ν q k B - tauSq ν q k b ≤ shearRise q R * (B-b) := by
  have hB := hb.trans hbB
  have hr' := hr.trans (kc_anti s p hb hbB)
  have hR := hr.trans (kc_lt s p hB).le
  obtain ⟨x,y,hl⟩ := (tauSq_closed s p hk hb hr').2.2.2
  obtain ⟨z,w,hl'⟩ := (tauSq_closed s p hk hB hr).2.2.2
  obtain ⟨v,hv⟩ := response_exists s p hk hR hb z
  have hΔ := sub_nonneg.mpr hbB
  have h₁ := hl.test s p hk.le hb hv
  have h₂ := (hv.shear hl'.response s p hk.le hb hbB).2
  have h₃ := hv.mixed_norm hl'.response s p hk hR hb hB hl'.mean_one
    (hl'.variance s p hk hR hB).2.1
  have hd := d_pos s.exponent
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hd.le hΔ)
  have h₅ := mul_le_mul_of_nonneg_right (tauSq_upper s p hk hb hr')
    (by positivity : 0 ≤ 5 / 4 * (B-b) * ‖v‖ * ‖w‖)
  have hy := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (mass_nonneg ν z)).trans
    (Y_bounds s p (Lp.memLp z)).1
  apply le_of_mul_le_mul_right _ (hl'.response.positive s p hk hB hl'.nonzero)
  unfold shearRise
  linarith only [hl'.diag s p,D_shear ν q k b B z,h₁,h₄,h₅,
    mul_nonneg hΔ hy,mul_le_mul_of_nonneg_left h₂ hl.nonneg]

theorem tauSq_shear_down (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hb : 0 ≤ b) (hbB : b ≤ B) (hr : k < kc ν q b) :
    tauSq ν q k b - tauSq ν q k B ≤ shearFall q R * (B-b) := by
  have hB := hb.trans hbB
  have hR := (hr.trans (kc_lt s p hb)).le
  have hΔ := sub_nonneg.mpr hbB
  have hb' : b < Bstar ν q := lt_of_not_ge fun h => by
    rw [kc_zero s p h] at hr
    exact hk.asymm hr
  have he : Khi q k b ≤ Khi q R (4 * d q) := by
    refine (Khi_mono s hk.le hR b).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left
      (shear_range s p ⟨hb,hb'.le⟩).2 (by norm_num)) le_rfl
  obtain ⟨x,y,hl⟩ := (tauSq_closed s p hk hb hr.le).2.2.2
  have hp := hl.response.positive s p hk hb hl.nonzero
  rcases le_total k (kc ν q B) with hg | hg
  · obtain ⟨z,w,hl'⟩ := (tauSq_closed s p hk hB hg).2.2.2
    obtain ⟨v,hv⟩ := response_exists s p hk hR hB x
    have h₁ := hl'.test s p hk.le hB hv
    have h₂ := (hl.response.shear hv s p hk.le hb hbB).1
    have h₃ := (mul_nonneg (by positivity : 0 ≤ 3/4 * (B-b)) (sq_nonneg ‖v‖)).trans h₂
    have h₄ := (Y_bounds s p (Lp.memLp x)).2
    rw [mass_space] at h₄
    have h₅ : Y ν x ≤ 5/2 := by linarith only [h₄,(hl.variance s p hk hR hb).2.1]
    have h₆ := (hl.response.lower s p hk hb hl.mean_one).trans
      (mul_le_mul_of_nonneg_right he hp.le)
    apply le_of_mul_le_mul_right _ hp
    unfold shearFall
    linarith only [hl.diag s p,D_shear ν q k b B x,h₁,mul_nonneg hl'.nonneg h₃,
      mul_le_mul_of_nonneg_left h₅ hΔ,mul_le_mul_of_nonneg_left h₆ hΔ]
  rw [tauSq_stable s p hk hB hg,sub_zero]
  have hm : 0 ≤ m ν q k B := by
    obtain he' | hl' := hg.eq_or_lt
    · subst k
      have hs : B < Bstar ν q := lt_of_not_ge fun h => hk.ne' (kc_zero s p h)
      exact (kc_root s p ⟨hB,hs.le⟩).symm.le
    exact (m_above s p hB hl').le
  have hm' : 2 * -m ν q k b ≤ 5/2 * (B-b) := by
    linarith only [hm,(m_shear s p hk.le hb hbB).2]
  refine (tauSq_band s p hk hb hr).2.2.1.trans ?_
  rw [shearFall,mul_right_comm (5/2:ℝ)]
  exact mul_le_mul hm' he (Khi_pos s hk hb).le (by positivity)

/-- Global Lipschitz estimate in shear for the squared phase rate,
including stabilization and arbitrarily small positive frequencies. -/
theorem tauSq_shear (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hb : 0 ≤ b) (hbB : b ≤ B) :
    |tauSq ν q k B - tauSq ν q k b| ≤ shearBound q R * (B-b) := by
  have hB := hb.trans hbB
  have hΔ := sub_nonneg.mpr hbB
  have hp := mul_nonneg (shearBound_pos s).le hΔ
  obtain h | h := lt_or_ge k (kc ν q b)
  · have hd := (tauSq_shear_down s p hk hb hbB h).trans
      (mul_le_mul_of_nonneg_right (le_max_right (shearRise q R) _) hΔ)
    rw [abs_le,neg_le,neg_sub]
    refine ⟨hd,?_⟩
    obtain hg | hg := le_total k (kc ν q B)
    · exact (tauSq_shear_up s p hk hb hbB hg).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ)
    rw [tauSq_stable s p hk hB hg,zero_sub]
    exact (neg_nonpos.mpr (tauSq_band s p hk hb h).1.le).trans hp
  rw [tauSq_stable s p hk hb h,tauSq_stable s p hk hB ((kc_anti s p hb hbB).trans h),
    sub_zero,abs_zero]
  exact hp

end GsqgSingular.Band
