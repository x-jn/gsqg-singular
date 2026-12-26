/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszFixedBottom
public import GsqgSingular.RieszLatticeBracket

@[expose] public section

/-!
# A single crossing on the continuous frequency interval

Small variance gives an increasing quadratic form on each such vector.
Large variance gives a uniform positive lower bound without any
monotonicity hypothesis on these vectors.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Profile Bump Space density mass variance gap d D derivativeLow)

variable {α ε q R a k h L : ℝ} {φ : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem stable_variance (s : Scales q R ε) (p : Profile ε ν) (hh : h ∈ Icc 0 R)
    {x : Space ν}
    (hv : Band.slope q R * mass ν x ≤ 2*Band.L q 1 0 * variance ν x) :
    5*d q*‖x‖^2 ≤ D ν q h 0 x := by
  have hm := Band.mass_nonneg ν x
  have hl := Band.L_pos s.exponent zero_lt_one 0
  have ht := mul_le_mul_of_nonneg_right (Band.gap_slope s.exponent R) hm
  have h₀ : 7*d q*mass ν x ≤ gap q R * variance ν x := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*Band.L q 1 0 by positivity)
    linarith only [ht,mul_le_mul_of_nonneg_left hv s.gap_pos.le,
      mul_nonneg (mul_nonneg hl.le (Band.L_nonneg s.exponent R 0)) hm,
      mul_nonneg (mul_nonneg hl.le (mul_nonneg (Band.slope_pos s.exponent R).le
        (rpow_nonneg s.Rpos.le q))) hm]
  rw [← Band.mass_space]
  linarith only [h₀,Band.D_gap s p (Lp.memLp x) hh (le_refl 0)]

theorem rising_variance (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hh : k ≤ h) (hr : h ≤ R) {x : Space ν}
    (hv : 2*Band.L q 1 0 * variance ν x ≤ Band.slope q R * mass ν x) :
    derivativeLow q R * (h-k) * ‖x‖^2 ≤ D ν q h 0 x - D ν q k 0 x := by
  have hδ := sub_nonneg.mpr (rpow_le_rpow hk.le hh s.exponent.1.le)
  have ht := (Band.frequency_power s hk le_rfl hh hr).1
  have hi := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (Band.slope_pos s.exponent R).le (Band.mass_nonneg ν x))
  rw [← Band.mass_space,derivativeLow]
  linarith only [hi,mul_le_mul_of_nonneg_left hv hδ,
    (Band.D_diff s p (Lp.memLp x) 0 hk.le hh hr).1]

theorem FixedImages.cross (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hcost : 2*fixedCost α L ≤ d (α-1))
    (hstep : 4*L^(-(α+3)) < derivativeLow (α-1) R)
    (ha' : 0 < a) (hk : a ≤ k) (hh : k < h) (hr : h ≤ R)
    (h₀ : 0 ≤ fixedBottom (density φ) α L k) :
    0 < fixedBottom (density φ) α L h := by
  let ν := density φ
  let q := α-1
  let u := (derivativeLow q R - 4*L^(-(α+3)))*(h-k)
  have hd : 0 < d q := Band.d_pos s.exponent
  have hp : 0 < u := mul_pos (sub_pos.mpr hstep) (sub_pos.mpr hh)
  refine (lt_min hd hp).trans_le (H.lower ha hu s p hL (hk.trans hh.le) fun x => ?_)
  have hk' := ha'.trans_le hk
  rcases le_total (2*Band.L q 1 0 * variance ν x) (Band.slope q R * mass ν x)
    with hv|hv
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
    have hb := (mul_nonneg h₀ (sq_nonneg _)).trans (H.test ha hu s p hL hk x)
    have he := (abs_le.mp (H.extra_step ha hu s p hL hk hh.le hr x)).1
    have hi := rising_variance s p.profile hk' hh.le hr hv
    rw [fixed_diagonal s p.profile] at hb ⊢
    unfold u q
    linarith only [hb,he,hi]
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
  have hr' := stable_variance s p.profile ⟨(hk'.trans hh).le,hr⟩ hv
  have ht := (abs_le.mp (periodicForm_diff s p.profile
    (H.small ha hu s p hL (hk.trans hh.le)) x)).1
  unfold q
  unfold D at hr'
  linarith only [hr',ht,mul_le_mul_of_nonneg_right hcost (sq_nonneg ‖x‖),
    mul_nonneg (Band.d_pos s.exponent).le (sq_nonneg ‖x‖)]

def Edge (ν : Measure ℝ) [IsProbabilityMeasure ν] (α a R L c : ℝ) : Prop :=
  c ∈ Ioo a R ∧ fixedBottom ν α L c = 0 ∧
    ∀ k ∈ Icc a R, (fixedBottom ν α L k < 0 ↔ k < c) ∧
      (0 < fixedBottom ν α L k ↔ c < k)

theorem Edge.unique {c e : ℝ} (hc : Edge ν α a R L c) (he : Edge ν α a R L e) : c = e := by
  rcases lt_trichotomy c e with h|h|h
  · exact False.elim (((he.2.2 c ⟨hc.1.1.le,hc.1.2.le⟩).1.mpr h).ne hc.2.1)
  · exact h
  exact False.elim (((hc.2.2 e ⟨he.1.1.le,he.1.2.le⟩).1.mpr h).ne he.2.1)

theorem FixedImages.edge (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hcost : 2*fixedCost α L ≤ d (α-1))
    (hstep : 4*L^(-(α+3)) < derivativeLow (α-1) R) (ha' : 0 < a) (hR : a < R)
    (hl : fixedBottom (density φ) α L a < 0) (hr : 0 < fixedBottom (density φ) α L R) :
    ∃ c : ℝ, Edge (density φ) α a R L c := by
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc hR.le (H.continuous ha hu s p hL ha')
    ⟨hl.le,hr.le⟩
  have h₁ : a < c := lt_of_le_of_ne hc.1 fun h => hl.ne
    (h ▸ he : fixedBottom (density φ) α L a = 0)
  have h₂ : c < R := lt_of_le_of_ne hc.2 fun h => hr.ne'
    (h ▸ he : fixedBottom (density φ) α L R = 0)
  refine ⟨c,⟨h₁,h₂⟩,he,fun k hk => ?_⟩
  rcases lt_trichotomy k c with ht|rfl|ht
  · have hh : fixedBottom (density φ) α L k < 0 :=
      lt_of_not_ge fun h₀ => (H.cross ha hu s p hL hcost hstep ha' hk.1 ht hc.2 h₀).ne' he
    exact ⟨iff_of_true hh ht,iff_of_false hh.not_gt ht.not_gt⟩
  · simp [he]
  have hh := H.cross ha hu s p hL hcost hstep ha' hc.1 ht hk.2 he.ge
  exact ⟨iff_of_false hh.not_gt ht.not_gt,iff_of_true hh ht⟩

end GsqgSingular.Riesz
