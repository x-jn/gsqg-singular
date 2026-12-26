/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszFixedForm

@[expose] public section

/-!
# The periodic even spectral infimum at continuous frequency
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Space Scales Bump Profile density D m)
open Band.Hilbert (Bilin Symm)

variable {α ε R a k h L u : ℝ} {φ : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def fixedBottom (ν : Measure ℝ) [IsProbabilityMeasure ν] (α L k : ℝ) :=
  sSup {z : ℝ | ∀ x : Space ν, z * ‖x‖^2 ≤ periodicForm ν α L k 2 x x}

theorem fixedBottom_eq {A : Bilin (Space ν)} (he : ∀ x y, A x y = periodicForm ν α L k 2 x y) :
    fixedBottom ν α L k = ray A := by
  simp only [fixedBottom,ray,rayValues,he]

theorem fixedBottom_moving {n : ℕ} (M : MovingBlock ν α u n k) :
    fixedBottom ν α (movingLength n k) k = ray M.A := fixedBottom_eq M.A_eq

theorem FixedImages.test (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hk : a ≤ k) (x : Space (density φ)) :
    fixedBottom (density φ) α L k * ‖x‖^2 ≤ periodicForm (density φ) α L k 2 x x := by
  obtain ⟨A,_,he,_⟩ := (H.small ha hu s p hL hk).corrected_form s p.profile k 2
  rw [fixedBottom_eq (A:=A) he,periodicForm,← he]
  exact ray_test A x

theorem FixedImages.lower (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hk : a ≤ k)
    (h : ∀ x, u * ‖x‖^2 ≤ periodicForm (density φ) α L k 2 x x) :
    u ≤ fixedBottom (density φ) α L k := by
  obtain ⟨A,_,he,_⟩ := (H.small ha hu s p hL hk).corrected_form s p.profile k 2
  rw [fixedBottom_eq (A:=A) he]
  exact le_ray (basis_nonzero _) fun x => (h x).trans_eq (he x x).symm

theorem FixedImages.bottom_diff (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (ha' : 0 < a) (hk : a ≤ k) :
    |fixedBottom (density φ) α L k - m (density φ) (α-1) k 0| ≤ 2*fixedCost α L := by
  obtain ⟨A,_,he,hb⟩ := (H.small ha hu s p hL hk).corrected_form s p.profile k 2
  rw [fixedBottom_eq (A:=A) he,abs_sub_le_iff]
  constructor
  · rw [sub_le_comm]
    refine Band.le_m fun f hf _ => ?_
    have hl := ray_test A (hf.toLp f)
    have hh := (abs_le.mp (hb (hf.toLp f))).2
    rw [Band.form_congr _ _ _ _ hf.coeFn_toLp,← Band.mass_toLp hf] at hh
    rw [← Band.mass_toLp hf] at hl
    unfold D
    linarith only [hl,hh]
  rw [sub_le_comm]
  refine le_ray (basis_nonzero _) fun x => ?_
  have hh := Band.m_test s p.profile (ha'.trans_le hk).le le_rfl (Lp.memLp x)
  rw [Band.mass_space,D] at hh
  linarith only [hh,(abs_le.mp (hb x)).1]

theorem FixedImages.bottom_step (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (ha' : 0 < a) (hk : a ≤ k) (hh : k ≤ h) (hr : h ≤ R) :
    |fixedBottom (density φ) α L h - fixedBottom (density φ) α L k| ≤
      (evenVariation (α-1) a + 4*L^(-(α+3)))*(h-k) := by
  obtain ⟨A,_,he,_⟩ := (H.small ha hu s p hL hk).corrected_form s p.profile k 2
  obtain ⟨B,_,he',_⟩ := (H.small ha hu s p hL (hk.trans hh)).corrected_form s p.profile h 2
  rw [fixedBottom_eq (A:=A) he,fixedBottom_eq (A:=B) he']
  refine ray_abs (basis_nonzero _) fun x => ?_
  have h₁ : A x x = periodicForm (density φ) α L k 2 x x := he x x
  have h₂ : B x x = periodicForm (density φ) α L h 2 x x := he' x x
  rw [h₁,h₂,fixed_diagonal s p.profile,fixed_diagonal s p.profile,add_sub_add_comm,
    add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (even_variation s p.profile ha' hk hh hr x)
    (H.extra_step ha hu s p hL hk hh hr x))

theorem FixedImages.continuous (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (ha' : 0 < a) :
    ContinuousOn (fixedBottom (density φ) α L) (Icc a R) := by
  let C := evenVariation (α-1) a + 4*L^(-(α+3))
  have hC : 0 < C := by
    have := evenVariation_pos s ha'
    have : 0 < L := by linarith [pi_pos]
    unfold C
    positivity
  suffices LipschitzOnWith C.toNNReal (fixedBottom (density φ) α L) (Icc a R) from
    this.continuousOn
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.coe_toNNReal _ hC.le]
  rcases le_total x y with hxy|hyx
  · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact H.bottom_step ha hu s p hL ha' hx.1 hxy hy.2
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  exact H.bottom_step ha hu s p hL ha' hy.1 hyx hx.2

end GsqgSingular.Riesz
