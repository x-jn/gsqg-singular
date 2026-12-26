/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootMotion

@[expose] public section

/-!
# A transversality estimate for the moving pencil
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile density Bump d D mass variance derivativeLow)
open Band.Hilbert (invForm)

variable {α ε R a k l c η μ t : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {φ : ℝ → ℝ} {n : ℕ}

def slowPrice (q R c η : ℝ) := (oddVariation q R + η)/c^2

theorem slowPrice_pos (s : Scales (α-1) R ε) (hc : 0 < c) (he : 0 < η) :
    0 < slowPrice (α-1) R c η :=
  div_pos (add_pos (oddVariation_pos s) he) (sq_pos_of_pos hc)

theorem SlowMotion.odd_step (h : SlowMotion ν α a R η n)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (ha : 0 < a)
    (hk : k ∈ Icc a R) (hl : l ∈ Icc a R) (hkl : k ≤ l) (he : 0 < η)
    (M : MovingBlock ν α c n k) (N : MovingBlock ν α c n l) (x : Space ν) :
    |invForm N.coercive x x - invForm M.coercive x x| ≤
      slowPrice (α-1) R c η * (l-k) * ‖x‖^2 := by
  have hK := add_pos (oddVariation_pos s) he
  rw [slowPrice,div_mul_eq_mul_div]
  refine inverse_abs N.coercive M.coercive N.K_symm M.K_symm M.floor_pos N.lower M.lower
    (mul_nonneg hK.le (sub_nonneg.mpr hkl)) (fun y => ?_) x
  have hi := h (by norm_num : |(0:ℝ)-1| ≤ 1) hk hl y
  rw [abs_of_nonneg (sub_nonneg.mpr hkl)] at hi
  rw [N.K_eq,M.K_eq,movingForm_diag s p,movingForm_diag s p,add_sub_add_comm]
  have hd := odd_variation s p (ha.trans_le hk.1).le hkl hl.2 y
  unfold Band.K at hd
  exact (abs_add_le _ _).trans ((add_le_add hd hi).trans_eq (by ring))

theorem SlowMotion.step (h : SlowMotion ν α a R η n)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (ha : 0 < a)
    (hk : k ∈ Icc a R) (hl : l ∈ Icc a R) (hkl : k ≤ l) (he : 0 < η)
    (M : MovingBlock ν α c n k) (N : MovingBlock ν α c n l) (ht : 0 ≤ t)
    (ht' : η + t*slowPrice (α-1) R c η ≤ derivativeLow (α-1) R/2)
    (x : Space ν) :
    |N.pencil t x x - M.pencil t x x - (D ν (α-1) l 0 x - D ν (α-1) k 0 x)| ≤
      derivativeLow (α-1) R/2 * (l-k) * ‖x‖^2 := by
  have hi := h (by norm_num : |(2:ℝ)-1| ≤ 1) hk hl x
  rw [abs_of_nonneg (sub_nonneg.mpr hkl)] at hi
  have hj := h.odd_step s p ha hk hl hkl he M N x
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hkl)) (sq_nonneg ‖x‖)
  rw [MovingBlock.pencil,MovingBlock.pencil,Band.Hilbert.shift_apply,
    Band.Hilbert.shift_apply,N.A_eq,M.A_eq,movingForm_diag s p,movingForm_diag s p,D,D]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,
    mul_le_mul_of_nonneg_left (abs_le.mp hj).1 ht,
    mul_le_mul_of_nonneg_left (abs_le.mp hj).2 ht,hm]

theorem small_variance_of_null (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hn : 5*R < n) (hk : k ∈ Ioc 0 R) (M : MovingBlock (density φ) α c n k)
    (hc : 2*movingPrice α R n < d (α-1))
    (x : Space (density φ)) (hx : x ≠ 0) (ht : 0 ≤ t) (he : M.pencil t x x = 0) :
    2*Band.L (α-1) 1 0*variance (density φ) x ≤ Band.slope (α-1) R*mass (density φ) x := by
  by_contra! h
  have hh := stable_variance s p.profile ⟨hk.1.le,hk.2⟩ h.le
  have hi := (M.inv_range ht x).1.trans_eq he
  rw [M.A_eq,movingForm_diag s p.profile] at hi
  have hm := (moving_small ha hu s p hk.1 hk.2 hn (by norm_num : |(2:ℝ)-1| ≤ 1)).extra_diag x
  have h₁ := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have h₂ := mul_lt_mul_of_pos_right hc h₁
  unfold D at hh
  unfold movingExtra at hi
  linarith only [hi,hh,h₂,(abs_le.mp hm).1,mul_pos (Band.d_pos s.exponent) h₁]

end GsqgSingular.Riesz
