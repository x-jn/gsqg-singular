/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandSmall

@[expose] public section

/-!
# Simultaneous truncation of the two equations

For the mean-one vector x and z = t y, control the excesses of
|x| over 2 and |z| over 6d in L². The two estimates imply that both
excesses vanish because t is smaller than the square of the gap.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B t c : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {x y z : Space ν}

theorem liftK_clip_estimate (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hr : k ≤ R) (hB : 0 ≤ B) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hx : ∀ᵐ u ∂ν, |liftK s p k B (gap q R) x u| ≤ gap q R * c + z u) :
    gap q R * ‖excess x c‖ ≤ ‖z‖ := by
  have hg : gap q R ≤ gap q R + Klo q R k B :=
    le_add_of_nonneg_right (Klo_pos s hk hB).le
  refine (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans
    (liftK_norm_le s p ⟨hk.le,hr⟩ hB le_rfl le_sup_right
      (liftK_excess_le s p ⟨hk.le,hr⟩ le_rfl hz ?_))
  apply (Lp.coeFn_le _ _).mp
  let T := liftK s p k B (gap q R)
  filter_upwards [hx,Lp.coeFn_abs (T x),Lp.coeFn_add (c • T (e ν)) z,
    Lp.coeFn_smul c (T (e ν)),liftK_e_ae s p ⟨hk.le,hr⟩ hB (gap q R),p.strip]
    with u hu ha hb hs he hw
  change (|T x| : Space ν) u ≤ (c • T (e ν) + z) u
  rw [ha,hb,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul]
  unfold T
  rw [he]
  have hn := (Klo_pos s hk hB).le.trans (bandGamma_bounds s p ⟨hk.le,hr⟩ hB hw).1
  linarith only [hu,mul_nonneg hc hn]

theorem Level.even_lift_ae (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) :
    ∀ᵐ u ∂ν, liftK s p k B (gap q R) x u =
      2 * reflectedOp s p k x u - (t • y : Space ν) u + gap q R := by
  have he : formOp s p k B 0 x = (2:ℝ) • reflectedOp s p k x - t • y := by
    have h := congrArg (fun T : Space ν →L[ℝ] Space ν => T x) (reflectedOp_eq s p k B)
    change formOp s p k B 0 x - formOp s p k B 2 x = (2:ℝ) • reflectedOp s p k x at h
    rw [hl.even_equation s p,sub_neg_eq_add] at h
    exact eq_sub_of_add_eq h
  rw [liftK_apply,hl.mean_one,mul_one,he]
  let v := (2:ℝ) • reflectedOp s p k x
  filter_upwards [Lp.coeFn_add (v - t • y) (gap q R • e ν),Lp.coeFn_sub v (t • y),
    Lp.coeFn_smul (2:ℝ) (reflectedOp s p k x),Lp.coeFn_smul (gap q R) (e ν),e_ae ν]
    with u ha hb hc hd he
  change (v-t • y + gap q R • e ν : Space ν) u = _
  rw [ha,Pi.add_apply,hb,Pi.sub_apply]
  unfold v
  rw [hc,hd,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,he,mul_one]

theorem Level.odd_lift_ae (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) :
    ∀ᵐ u ∂ν, liftK s p k B (gap q R) (t • y) u =
      t * x u + gap q R * ⟪e ν,t • y⟫_ℝ := by
  rw [liftK_apply,map_smul,hl.odd_equation s p]
  let b := gap q R * ⟪e ν,t • y⟫_ℝ
  filter_upwards [Lp.coeFn_add (t • x) (b • e ν),Lp.coeFn_smul t x,
    Lp.coeFn_smul b (e ν),e_ae ν] with u ha hb hc he
  change (t • x + b • e ν : Space ν) u = t * x u + b
  rw [ha,Pi.add_apply,hb,hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,he,mul_one]

theorem Level.reflected_small (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) :
    ∀ᵐ u ∂ν, |2 * reflectedOp s p k x u| ≤ 3 * d q := by
  have hx : ‖x‖ ≤ 3/2 := by nlinarith only [(hl.variance s p hk hr hB).2.1]
  filter_upwards [reflectedOp_bound s p k x] with u hu
  rw [abs_mul,abs_of_pos zero_lt_two]
  linarith only [hu,mul_le_mul_of_nonneg_left hx (d_pos s.exponent).le]

theorem Level.clip_even (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) :
    gap q R * ‖excess x 2‖ ≤ ‖excess (t • y) (6 * d q)‖ := by
  refine liftK_clip_estimate s p hk hr hB zero_le_two le_sup_right ?_
  filter_upwards [hl.even_lift_ae s p,hl.reflected_small s p hk hr hB,
    excess_ae (t • y) (6 * d q)] with u he hu hm
  rw [he,hm]
  have h₁ := le_max_left (|(t • y : Space ν) u| - 6 * d q) 0
  have h₂ := abs_add_le (2 * reflectedOp s p k x u - (t • y : Space ν) u) (gap q R)
  rw [abs_of_pos s.gap_pos] at h₂
  linarith only [h₁,h₂,abs_sub (2 * reflectedOp s p k x u) ((t • y : Space ν) u),hu,
    s.fourteen,d_pos s.exponent]

theorem Level.clip_odd (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : B ∈ Icc 0 (4 * d q)) :
    gap q R * ‖excess (t • y) (6 * d q)‖ ≤ t * ‖excess x 2‖ := by
  have hn : 0 ≤ t • excess x 2 := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [Lp.coeFn_smul t (excess x 2),excess_ae x 2] with u hu hx
    rw [hu,Pi.smul_apply,smul_eq_mul,hx]
    exact mul_nonneg hl.nonneg (le_max_right _ _)
  rw [show t * ‖excess x 2‖ = ‖t • excess x 2‖ from by
    rw [norm_smul,Real.norm_of_nonneg hl.nonneg]]
  refine liftK_clip_estimate s p hk hr hB.1
    (mul_nonneg (by norm_num) (d_pos s.exponent).le) hn ?_
  filter_upwards [hl.odd_lift_ae s p,Lp.coeFn_smul t (excess x 2),excess_ae x 2]
    with u he hu hx
  rw [he,hu,Pi.smul_apply,smul_eq_mul,hx]
  have hh := abs_add_le (t * x u) (gap q R * ⟪e ν,t • y⟫_ℝ)
  rw [abs_mul,abs_mul,abs_of_nonneg hl.nonneg,abs_of_pos s.gap_pos] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (le_max_left (|x u|-2) 0) hl.nonneg,
    mul_le_mul_of_nonneg_left (hl.small_mean s p hk hr hB) s.gap_pos.le,
    hl.small_rate s p hk hr hB]

theorem Level.clip_bounds (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : B ∈ Icc 0 (4 * d q)) :
    ∀ᵐ u ∂ν, |x u| ≤ 2 ∧ |(t • y : Space ν) u| ≤ 6 * d q := by
  have hx := hl.clip_even s p hk hr hB.1
  have hy := hl.clip_odd s p hk hr hB
  have ht : t < gap q R * gap q R :=
    (hl.small_rate s p hk hr hB).trans_lt (mul_lt_mul_of_pos_left
      (by linarith only [s.fourteen,d_pos s.exponent]) s.gap_pos)
  have hn : ‖excess x 2‖ = 0 := by
    refine ((norm_nonneg _).eq_or_lt.resolve_right ?_).symm
    intro h
    have hh := (mul_le_mul_of_nonneg_left hx s.gap_pos.le).trans hy
    rw [← mul_assoc] at hh
    exact (mul_lt_mul_of_pos_right ht h).not_ge hh
  rw [hn,mul_zero] at hy
  have hm := le_antisymm (nonpos_of_mul_nonpos_right hy s.gap_pos) (norm_nonneg _)
  exact (excess_bound hn).and (excess_bound hm)

end GsqgSingular.Band
