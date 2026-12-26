/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMovingVariation

@[expose] public section

/-!
# Corrected shifted energy in a frequency window

The forms below represent the actual image corrections, with their
diagonal terms determined by the periodized kernels. Uniform odd
coercivity is established in movingBlock_exists.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile Bump density floorK)
open Band.Hilbert (Bilin Symm shift invForm invVec)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε a k l t c : ℝ} {n : ℕ} {φ : ℝ → ℝ}

def movingForm (ν : Measure ℝ) [IsProbabilityMeasure ν] (α η : ℝ) (n : ℕ) (k : ℝ) :=
  corrected ν (α-1) k η (shearError ν α (movingLength n k)) (imageKernel α (movingLength n k) k η)

structure MovingBlock (ν : Measure ℝ) [IsProbabilityMeasure ν] (α c : ℝ) (n : ℕ) (k : ℝ) where
  A : Bilin (Space ν)
  K : Bilin (Space ν)
  A_symm : Symm A
  K_symm : Symm K
  A_eq : ∀ x y, A x y = movingForm ν α 2 n k x y
  K_eq : ∀ x y, K x y = movingForm ν α 0 n k x y
  floor_pos : 0 < c
  lower : ∀ x, c*‖x‖^2 ≤ K x x

theorem movingBlock_exists (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hn : 5*R < n)
    (hK : 2*movingPrice α R n ≤ floorK (α-1) R a/2) (hk : k ∈ Icc a R) :
    Nonempty (MovingBlock (density φ) α (floorK (α-1) R a/2) n k) := by
  have hk' := (h₀.trans_le hk.1)
  obtain ⟨A,hA,hA',_⟩ := (moving_small ha hu s p hk' hk.2 hn (by norm_num : |(2:ℝ)-1| ≤ 1)).corrected_form s p.profile k 2
  obtain ⟨K,hK',he,hb⟩ := (moving_small ha hu s p hk' hk.2 hn (by norm_num : |(0:ℝ)-1| ≤ 1)).corrected_form s p.profile k 0
  refine ⟨⟨A,K,hA,hK',hA',he,half_pos (Band.floorK_pos s h₀),fun x => ?_⟩⟩
  have hw := Band.K_coercive s p.profile (Lp.memLp x) ⟨hk'.le,hk.2⟩ (le_refl 0)
  have ht : floorK (α-1) R a ≤ Band.Klo (α-1) R k 0 := by
    unfold floorK Band.Klo
    rw [mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le hk.1 2)
      (Band.oddLow_pos s.exponent s.Rpos).le
  rw [Band.mass_space,Band.K] at hw
  linarith only [hw,(abs_le.mp (hb x)).1,mul_le_mul_of_nonneg_right hK (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right ht (sq_nonneg ‖x‖)]

theorem movingForm_diag (s : Scales (α-1) R ε) (p : Profile ε ν)
    (η : ℝ) (n : ℕ) (k : ℝ) (x : Space ν) :
    movingForm ν α η n k x x = Band.form ν (α-1) k 0 η x + movingExtra ν α η n k x := by
  obtain ⟨A,hs,he⟩ := Band.form_bilinear s p k 0 η
  rw [movingForm,corrected,Band.weak_eq hs he,he,movingExtra]

namespace MovingBlock

variable (M : MovingBlock ν α c n k)

theorem coercive : IsCoercive M.K := by
  refine ⟨c,M.floor_pos,fun x => ?_⟩
  simpa only [sq,mul_assoc] using M.lower x

def pencil (t : ℝ) := shift M.A (invForm M.coercive) t

theorem symm (t : ℝ) : Symm (M.pencil t) :=
  Band.Hilbert.shift_symm M.A_symm (Band.Hilbert.invForm_symm M.K_symm M.coercive) t

theorem level (a : ℝ) (x y : Space ν) :
    periodicWeak ν α (movingLength n k) k a x y ↔
      y = a • invVec M.coercive x ∧ ∀ z, M.pencil (a^2) x z = 0 := by
  change (∀ z, movingForm ν α 0 n k y z = a * ⟪x,z⟫_ℝ) ∧
    (∀ z, movingForm ν α 2 n k x z = -a * ⟪y,z⟫_ℝ) ↔ _
  simp_rw [← M.K_eq,← M.A_eq]
  exact Band.Hilbert.eigen_iff M.coercive

theorem inv_range (ht : 0 ≤ t) (x : Space ν) :
    M.A x x ≤ M.pencil t x x ∧ M.pencil t x x ≤ M.A x x + t/c * ‖x‖^2 := by
  rw [pencil,Band.Hilbert.shift_apply]
  have h₀ := Band.Hilbert.coercive_nonneg (Band.Hilbert.invForm_coercive M.coercive) x
  have h₁ := Band.Hilbert.invForm_upper M.coercive M.floor_pos M.lower x
  refine ⟨le_add_of_nonneg_right (mul_nonneg ht h₀),add_le_add le_rfl ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ M.floor_pos]
  linarith only [mul_le_mul_of_nonneg_left h₁ ht]

end MovingBlock

theorem basis_nonzero (ν : Measure ℝ) [IsProbabilityMeasure ν] : Band.e ν ≠ 0 := by
  have he : ‖Band.e ν‖^2 = 1 := by
    rw [← Band.mass_space]
    refine Eq.trans ?_ (Band.mass_one ν)
    exact integral_congr_ae ((Band.e_ae ν).mono fun _ h => congrArg (· ^ 2) h)
  exact fun h => by simp [h] at he

theorem pencil_range (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hn : 5*R < n) (hk : k ∈ Ioc 0 R)
    (M : MovingBlock (density φ) α c n k) (ht : 0 ≤ t) :
    ray (M.pencil t) ∈ Icc (Band.m (density φ) (α-1) k 0 - 2*movingPrice α R n)
      (Band.m (density φ) (α-1) k 0 + 2*movingPrice α R n + t/c) := by
  have h := moving_small ha hu s p hk.1 hk.2 hn (by norm_num : |(2:ℝ)-1| ≤ 1)
  have he (x : Space (density φ)) :
      |M.A x x - Band.D (density φ) (α-1) k 0 x| ≤ 2*movingPrice α R n*‖x‖^2 := by
    rw [M.A_eq,movingForm_diag s p.profile,Band.D,add_sub_cancel_left]
    exact h.extra_diag x
  constructor
  · apply le_ray (basis_nonzero _)
    intro x
    have hw := Band.m_test s p.profile hk.1.le (le_refl 0) (Lp.memLp x)
    rw [Band.mass_space] at hw
    linarith only [hw,(abs_le.mp (he x)).1,(M.inv_range ht x).1]
  obtain ⟨x,hx,_,hmin⟩ := Band.minimum s p.profile ⟨hk.1.le,hk.2⟩
    (show (0:ℝ) ∈ Icc 0 (4*Band.d (α-1)) from
      ⟨le_rfl,mul_nonneg (by norm_num) (Band.d_pos s.exponent).le⟩)
  have hx' : x ≠ 0 := fun he => by simp [he] at hx
  have hs := (hmin x).mpr (by rw [hx,one_smul])
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hx'))
  linarith only [hs, (abs_le.mp (he x)).2,(M.inv_range ht x).2,ray_test (M.pencil t) x]

end GsqgSingular.Riesz
