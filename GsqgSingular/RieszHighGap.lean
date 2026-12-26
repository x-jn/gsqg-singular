/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPencilSign
public import GsqgSingular.BandHigh
public import GsqgSingular.MonotoneBandFlux

@[expose] public section

/-!
# Uniform positivity of every higher harmonic on the physical lattice
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales Profile density d kc harmonicGap)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε k δ L c η : ℝ} {n : ℤ} {φ : ℝ → ℝ}

def periodicForm (ν : Measure ℝ) [IsProbabilityMeasure ν] (α L k η : ℝ) :=
  corrected ν (α-1) k η (shearError ν α L) (imageKernel α L k η)

def periodicEnergy (ν : Measure ℝ) [IsProbabilityMeasure ν] (α L k : ℝ) (x y : Space ν) :=
  periodicForm ν α L k 2 x x + periodicForm ν α L k 0 y y

def Gap (ν : Measure ℝ) [IsProbabilityMeasure ν] (α L k c : ℝ) : Prop :=
  ∀ x y : Space ν, c*(‖x‖^2+‖y‖^2) ≤ periodicEnergy ν α L k x y

theorem Gap.stable (H : Gap ν α L k c) (hc : 0 < c) :
    ¬ Growing ν (periodicWeak ν α L k) := by
  rintro ⟨a,x,y,_,hx,hm⟩
  have h := (mul_pos hc (add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg ‖y‖))).trans_le (H x y)
  rw [periodicEnergy,periodicForm,periodicForm,hm.1 y,hm.2 x,real_inner_comm y x] at h
  linarith only [h]

theorem periodicForm_diff (s : Scales (α-1) R ε) (p : Profile ε ν)
    (h : Small ν (shearError ν α L) (imageKernel α L k η) c)
    (x : Space ν) :
    |periodicForm ν α L k η x x - Band.form ν (α-1) k 0 η x| ≤ 2*c*‖x‖^2 := by
  obtain ⟨A,_,he,hb⟩ := h.corrected_form s p k η
  rw [periodicForm,← he x x]
  exact hb x

theorem periodicForm_uniform (s : Scales (α-1) R ε) (p : Profile ε ν)
    (hη : η ∈ Icc (0:ℝ) 2) :
    ∃ C > 0, ∀ {L k c : ℝ}, 0 ≤ k → 2*c ≤ 1 →
      Small ν (shearError ν α L) (imageKernel α L k η) c →
      ∀ x : Space ν, |periodicForm ν α L k η x x| ≤ C * ‖x‖^2 := by
  obtain ⟨C,hC,h⟩ := Band.formOp_uniform s p hη
  refine ⟨C+1,by positivity,?_⟩
  intro L k c hk hc he x
  have hh := h k 0 hk
  rw [abs_zero,mul_zero,add_zero] at hh
  have hl : |Band.form ν (α-1) k 0 η x| ≤ C * ‖x‖^2 := by
    rw [← Band.formOp_self s p,← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    have hw := (Band.formOp s p k 0 η).le_of_opNorm_le hh x
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg x)).trans_eq (by ring)
  have ht := periodicForm_diff s p he x
  have ha := abs_sub_le (periodicForm ν α L k η x x) (Band.form ν (α-1) k 0 η x) 0
  rw [sub_zero,sub_zero] at ha
  linarith only [ha,ht,hl,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)]

theorem periodicEnergy_lower (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hn : n ≠ 0)
    (x y : Space (density φ)) :
    Band.block (density φ) (α-1) (δ*n) 0 x y -
      2*imageCost α L*(‖x‖^2+‖y‖^2) ≤ periodicEnergy (density φ) α L (δ*n) x y := by
  have hd := periodicForm_diff s p.profile
    (image_small ha hu hL hδ hper hn s p (by norm_num : |(2:ℝ)-1| ≤ 1)) x
  have hk := periodicForm_diff s p.profile
    (image_small ha hu hL hδ hper hn s p (by norm_num : |(0:ℝ)-1| ≤ 1)) y
  unfold periodicEnergy Band.block Band.K Band.D
  linarith only [(abs_le.mp hd).1,(abs_le.mp hk).1]

theorem periodic_high (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (hc : 2*imageCost α L ≤ d (α-1)) (hk : R ≤ δ*n) :
    Gap (density φ) α L (δ*n) (d (α-1)) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hk; exact (s.Rpos.not_ge hk)
  intro x y
  refine le_trans ?_ (periodicEnergy_lower ha hu s p hL hδ hper hn x y)
  have hd := Band.D_high s p.profile (Lp.memLp x) hk (le_refl 0)
  have hw := Band.form_high s p.profile (Lp.memLp y) hk (le_refl 0) (le_refl 0)
  rw [Band.mass_space] at hd hw
  unfold Band.block Band.K
  linarith only [hd,hw,mul_le_mul_of_nonneg_right hc (add_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)),
    mul_nonneg (Band.d_pos s.exponent).le (sq_nonneg ‖y‖)]

theorem harmonic_gap (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (hc : 2*imageCost α L ≤ harmonicGap (α-1) R/2)
    (hk : 3/4 * kc (density φ) (α-1) 0 ≤ δ*n) {j : ℕ} (hj : 2 ≤ j) :
    Gap (density φ) α L (j*(δ*n)) (harmonicGap (α-1) R/2) := by
  have hb := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  have hn : n ≠ 0 := by rintro rfl; simp at hk; linarith
  have hj' : 0 < j := by omega
  intro x y
  have ht := periodicEnergy_lower ha hu s p hL hδ hper
    (mul_ne_zero (Int.natCast_ne_zero.mpr hj'.ne') hn) x y
  rw [Int.cast_mul,Int.cast_natCast,mul_left_comm δ (j:ℝ)] at ht
  refine le_trans ?_ ht
  have hh := Band.high_harmonics s p.profile hk (le_refl 0) hj (Lp.memLp x) (Lp.memLp y)
  simp only [Band.mass_space,mul_zero,zero_add] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hc (add_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖))]

theorem all_harmonic_gaps (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π → ∀ n : ℤ,
      3/4 * kc (density φ) (α-1) 0 ≤ δ*n → ∀ j : ℕ, 2 ≤ j →
      Gap (density φ) α L (j*(δ*n)) (harmonicGap (α-1) R/2) ∧
        ¬ Growing (density φ) (periodicWeak (density φ) α L (j*(δ*n))) := by
  have hc := half_pos (Band.harmonicGap_pos s)
  have ht := (imageCost_limit ha).const_mul 2
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (10*π),ht.eventually (gt_mem_nhds hc)] with L hL he
  intro δ hδ hper n hk j hj
  have h := harmonic_gap ha hu s p hL hδ hper (le_of_lt he) hk hj
  exact ⟨h,h.stable hc⟩

end GsqgSingular.Riesz
