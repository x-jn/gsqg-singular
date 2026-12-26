/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMovingRoot
public import GsqgSingular.BandSharp

@[expose] public section

/-!
# Comparison of the periodic and line pencils at the same frequency
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile Bump density floorK d m kc Response)
open Band.Hilbert (Bilin Symm shift invForm invVec)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α q R ε a k t c : ℝ} {n : ℕ} {φ : ℝ → ℝ}

theorem line_response_lower (s : Scales q R ε) (p : Profile ε ν) :
    ∃ r > 0, ∀ k ∈ Icc 0 R, ∀ {x y : Space ν}, Response ν q k 0 x y →
      r*‖x‖^2 ≤ ⟪x,y⟫_ℝ := by
  obtain ⟨B,hB⟩ := Band.form_bound s p 0 0 0
  let C := |B| + Band.oddHigh q * R^2 + 1
  have hh := Band.oddHigh_pos s
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C⁻¹,by positivity,?_⟩
  intro k hk x y h
  have hupper (z : Space ν) : Band.K ν q k 0 z ≤ C * ‖z‖^2 := by
    have hv := (Band.K_diff s p (Lp.memLp z) 0 le_rfl hk.1 hk.2).2
    have he : Band.K ν q 0 0 z ≤ B * Band.mass ν z :=
      (le_abs_self _).trans (hB _ (Lp.memLp z))
    have ht := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.1 hk.2 2) hh.le) (sq_nonneg ‖z‖)
    rw [Band.mass_space] at hv he
    unfold C
    linarith only [hv,he,ht,mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg ‖z‖),
      sq_nonneg ‖z‖]
  have hc := h.comparison s p hk.1 le_rfl (C⁻¹ • x)
  have ht := hupper (C⁻¹ • x)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at hc
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hC.le),
    show C * (C⁻¹*‖x‖)^2 = C⁻¹*‖x‖^2 by field_simp] at ht
  linarith only [hc,ht]

def shiftPrice (c : ℝ) := 2 + 2/c^2

theorem shiftPrice_pos (c : ℝ) : 0 < shiftPrice c := by unfold shiftPrice; positivity

theorem line_compare (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (h₀ : 0 < a) (hn : 5*R < n) (hk : k ∈ Icc a R)
    (M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k) (ht : t ∈ Icc 0 1)
    {x y : Space (density φ)} (hy : Response (density φ) (α-1) k 0 x y) :
    |M.pencil t x x - (Band.D (density φ) (α-1) k 0 x + t*⟪x,y⟫_ℝ)| ≤
      shiftPrice (floorK (α-1) R a/2) * movingPrice α R n * ‖x‖^2 := by
  let c := floorK (α-1) R a/2
  have hc : 0 < c := M.floor_pos
  have hk' := h₀.trans_le hk.1
  have h₀' := moving_small ha hu s p hk' hk.2 hn (by norm_num : |(0:ℝ)-1| ≤ 1)
  have h₂ := moving_small ha hu s p hk' hk.2 hn (by norm_num : |(2:ℝ)-1| ≤ 1)
  obtain ⟨T,hT,hT'⟩ := Band.form_bilinear s p.profile k 0 0
  have hl (z : Space (density φ)) : c * ‖z‖^2 ≤ T z z := by
    have hh := Band.K_coercive s p.profile (Lp.memLp z) ⟨hk'.le,hk.2⟩ (le_refl 0)
    have hb : floorK (α-1) R a ≤ Band.Klo (α-1) R k 0 := by
      unfold floorK Band.Klo
      rw [mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le hk.1 2)
        (Band.oddLow_pos s.exponent s.Rpos).le
    rw [Band.mass_space,Band.K,← hT'] at hh
    have hb' : c ≤ Band.Klo (α-1) R k 0 :=
      (half_le_self (Band.floorK_pos s h₀).le).trans hb
    exact (mul_le_mul_of_nonneg_right hb' (sq_nonneg _)).trans hh
  have hco : IsCoercive T := ⟨c,hc,fun z => by simpa only [mul_assoc,sq] using hl z⟩
  have he : invForm hco x x = ⟪x,y⟫_ℝ := by
    rw [Band.Hilbert.invForm_apply,← Band.Hilbert.invVec_spec hco x y,hT _ _,
      ← Band.weak_eq hT hT',hy]
    exact real_inner_comm _ _
  have hdiff (z : Space (density φ)) :
      |M.K z z - T z z| ≤ 2*movingPrice α R n * ‖z‖^2 := by
    rw [M.K_eq,movingForm_diag s p.profile,hT',add_sub_cancel_left]
    exact h₀'.extra_diag z
  have hw := h₀'.nonneg
  have hcomp := inverse_abs M.coercive hco M.K_symm hT hc M.lower hl
    (by positivity) hdiff x
  rw [he] at hcomp
  have hA : |M.A x x - Band.D (density φ) (α-1) k 0 x| ≤
      2*movingPrice α R n * ‖x‖^2 := by
    rw [M.A_eq,movingForm_diag s p.profile,Band.D,add_sub_cancel_left]
    exact h₂.extra_diag x
  rw [MovingBlock.pencil,Band.Hilbert.shift_apply,add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ht.1]
  refine (add_le_add hA ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hcomp)).trans_eq ?_
  unfold shiftPrice c
  ring

end GsqgSingular.Riesz
