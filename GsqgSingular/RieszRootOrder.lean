/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootStep

@[expose] public section

/-!
# Uniform order of all solutions of the moving frequency equation
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile density Bump d D derivativeLow floorK)
open Band.Hilbert (invForm)

variable {α ε R a k l c η μ τ r : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {φ : ℝ → ℝ} {n : ℕ}

theorem MovingBlock.pencil_delta (M : MovingBlock ν α c n k) (x : Space ν) (t u : ℝ) :
    M.pencil t x x - M.pencil u x x = (t-u)*invForm M.coercive x x := by
  rw [MovingBlock.pencil,MovingBlock.pencil,Band.Hilbert.shift_apply,
    Band.Hilbert.shift_apply,add_sub_add_left_eq_sub,sub_mul]

theorem MovingBlock.rate_test (M : MovingBlock ν α c n k)
    (h : AtRate ν (periodicWeak ν α (movingLength n k) k) μ) :
    ∃ x : Space ν, x ≠ 0 ∧ M.pencil (μ^2) x x = 0 := by
  obtain ⟨x,y,hx,hm,_⟩ := h
  exact ⟨x,fun h => by simp [h] at hx,((M.level _ _ _).mp hm).2 x⟩

theorem moving_rate_order (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hn : 5*R < n) (hsmall : 2*movingPrice α R n < d (α-1))
    (ha' : 0 < a) (hk : k ∈ Icc a R) (hl : l ∈ Icc a R) (hkl : k ≤ l)
    (he : 0 < η) (h : SlowMotion (density φ) α a R η n)
    (M : MovingBlock (density φ) α c n k) (N : MovingBlock (density φ) α c n l)
    (hr : 0 < r) (hi : ∀ x, r*‖x‖^2 ≤ invForm N.coercive x x)
    (ht : η + μ^2*slowPrice (α-1) R c η ≤ derivativeLow (α-1) R/2)
    (hm : AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ)
    (hn' : AtRate (density φ) (periodicWeak (density φ) α (movingLength n l) l) τ) :
    c*(derivativeLow (α-1) R/2)*(l-k) ≤ μ^2-τ^2 ∧
    μ^2-τ^2 ≤ (evenVariation (α-1) a + derivativeLow (α-1) R/2)/r * (l-k) := by
  obtain ⟨x,hx,hx'⟩ := M.rate_test hm
  obtain ⟨y,hy,hy'⟩ := N.rate_test hn'
  have hk' := ha'.trans_le hk.1
  have hl' := ha'.trans_le hl.1
  have hc := N.floor_pos
  have hd := half_pos (Band.derivativeLow_pos s)
  have hgap := sub_pos.mpr hsmall
  have h₁ := M.pencil_nonnegative hgap
    (moving_gap ha hu s p hn ⟨hk',hk.2⟩ M) hm y
  have h₂ := N.pencil_nonnegative hgap
    (moving_gap ha hu s p hn ⟨hl',hl.2⟩ N) hn' x
  have h₃ := h.step s p.profile ha' hk hl hkl he M N (sq_nonneg μ) ht
  have h₄ := small_variance_of_null ha hu s p hn ⟨hl',hl.2⟩ N hsmall y hy (sq_nonneg τ) hy'
  have h₅ := rising_variance s p.profile hk' hkl hl.2 h₄
  have h₆ : derivativeLow (α-1) R/2*(l-k)*‖y‖^2 ≤ (μ^2-τ^2)*invForm N.coercive y y := by
    rw [← N.pencil_delta]
    linarith only [h₁,(abs_le.mp (h₃ y)).1,h₅,hy']
  have ht' : 0 ≤ μ^2-τ^2 := nonneg_of_mul_nonneg_left
    ((mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hkl)) (sq_nonneg _)).trans h₆)
    (Band.Hilbert.coercive_pos (Band.Hilbert.invForm_coercive N.coercive) hy)
  constructor
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hy))
    have hi' := Band.Hilbert.invForm_upper N.coercive hc N.lower y
    linarith only [mul_le_mul_of_nonneg_left h₆ hc.le,mul_le_mul_of_nonneg_left hi' ht']
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have h₇ := (abs_le.mp (even_variation s p.profile ha' hk.1 hkl hl.2 x)).2
  have h₈ := mul_le_mul_of_nonneg_left (hi x) ht'
  rw [← N.pencil_delta] at h₈
  linarith only [h₂,(abs_le.mp (h₃ x)).2,h₇,h₈,hx']

theorem FixedImages.inv_floor (H : FixedImages α a R (movingLength n k))
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε) (p : Bump ε φ)
    [IsProbabilityMeasure (density φ)]
    (hL : 10*π < movingLength n k) (ha' : 0 < a) (hk : k ∈ Icc a R)
    (M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k)
    (hl : ∀ {x y : Space (density φ)}, Band.Response (density φ) (α-1) k 0 x y →
      r*‖x‖^2 ≤ ⟪x,y⟫)
    (hsmall : 2*fixedCost α (movingLength n k)/(floorK (α-1) R a/2)^2 ≤ r/2)
    (x : Space (density φ)) :
    r/2 * ‖x‖^2 ≤ invForm M.coercive x x := by
  obtain ⟨w,hw⟩ := Band.response_exists s p.profile (ha'.trans_le hk.1) hk.2 (le_refl 0) x
  have hi := H.inverse ha hu s p hL ha' hk hk M hw
  rw [sub_self,abs_zero,mul_zero,add_zero] at hi
  linarith only [hl hw,(abs_le.mp hi).1,mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖x‖)]

end GsqgSingular.Riesz
