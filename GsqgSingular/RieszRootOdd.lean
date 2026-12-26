/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootSlope
public import GsqgSingular.RieszHarmonic

@[expose] public section

/-!
# Joint displacement estimates for the odd inverse

The comparison is between the actual periodic operator at k and the
plane inverse at b. It includes both the spacing and the frequency error.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump Profile Space density kc K Response floorK)
open Band.Hilbert (Bilin Symm invForm)

variable {α q R ε a k b L : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {φ : ℝ → ℝ} {n : ℕ}

theorem FixedImages.odd (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (hL : 10*π < L) (ha' : 0 < a) (hk : a ≤ k) :
    Small (density φ) (shearError (density φ) α L)
      (imageKernel α L k 0) (fixedCost α L) := by
  let _ := p.probability
  have hs := H.small ha hu s p hL hk
  refine ⟨hs.nonneg,hs.diagonal,imageKernel_measurable ha hu _ _ _,?_,hs.diag_le,?_⟩
  · intro w
    simp only [imageKernel,Band.a,Band.r,Prod.fst_swap,Prod.snd_swap,
      abs_sub_comm w.2 w.1,add_comm w.2 w.1]
  filter_upwards [hs.ker_le] with w hw
  have hh := replica_nonneg ha hu (ha'.trans_le hk) (by linarith [two_le_pi] : 10 < L)
  refine le_trans ?_ hw
  rw [imageKernel,imageKernel,show (2:ℝ)-1=1 by norm_num,one_mul,zero_sub,neg_one_mul,
    Real.norm_eq_abs,Real.norm_eq_abs,← sub_eq_add_neg,
    abs_of_nonneg (add_nonneg (hh _) (hh _))]
  exact abs_sub_le_iff.mpr ⟨by linarith only [hh (Band.r w)],by linarith only [hh (Band.a w)]⟩

theorem odd_change (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hb : b ∈ Icc 0 R) (x : Space ν) :
    |K ν q k 0 x - K ν q b 0 x| ≤ oddVariation q R * |k-b| * ‖x‖^2 := by
  rcases le_total b k with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact odd_variation s p hb.1 ht hk.2 x
  rw [abs_sub_comm,abs_sub_comm k b,abs_of_nonneg (sub_nonneg.mpr ht)]
  exact odd_variation s p hk.1 ht hb.2 x

theorem line_inverse (s : Scales q R ε) (p : Profile ε ν)
    (ha' : 0 < a) (hb : b ∈ Icc a R)
    {T : Bilin (Space ν)} (hT : ∀ x, T x x = Band.form ν q b 0 0 x) :
    ∀ x, floorK q R a/2 * ‖x‖^2 ≤ T x x := by
  intro x
  have hh := Band.K_coercive s p (Lp.memLp x) ⟨(ha'.trans_le hb.1).le,hb.2⟩ (le_refl 0)
  have hl : floorK q R a ≤ Band.Klo q R b 0 := by
    rw [floorK,Band.Klo,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.le hb.1 2)
      (Band.oddLow_pos s.exponent s.Rpos).le
  rw [Band.mass_space,K,← hT] at hh
  exact (mul_le_mul_of_nonneg_right
    ((half_le_self (Band.floorK_pos s ha').le).trans hl) (sq_nonneg _)).trans hh

theorem FixedImages.inverse (H : FixedImages α a R (movingLength n k))
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < movingLength n k) (ha' : 0 < a) (hk : k ∈ Icc a R)
    (hb : b ∈ Icc a R)
    (M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k)
    {v z : Space (density φ)} (hz : Response (density φ) (α-1) b 0 v z) :
    |invForm M.coercive v v - ⟪v,z⟫| ≤
      (2*fixedCost α (movingLength n k) + oddVariation (α-1) R * |k-b|) /
        (floorK (α-1) R a / 2)^2 * ‖v‖^2 := by
  obtain ⟨T,hT,hT'⟩ := Band.form_bilinear s p.profile b 0 0
  have hl := line_inverse s p.profile ha' hb hT'
  have hco := op_coercive (half_pos (Band.floorK_pos s ha')) hl
  have he : invForm hco v v = ⟪v,z⟫ := by
    rw [Band.Hilbert.invForm_apply,← Band.Hilbert.invVec_spec hco v z,hT _ _,
      ← Band.weak_eq hT hT',hz]
    exact real_inner_comm _ _
  have h₀ := H.odd ha hu s p hL ha' hk.1
  have hw := h₀.nonneg
  have hp := oddVariation_pos s
  rw [← he]
  refine inverse_abs M.coercive hco M.K_symm hT M.floor_pos M.lower hl (by positivity)
    (fun x => ?_) v
  rw [hT',add_mul]
  refine (abs_sub_le _ (K (density φ) (α-1) k 0 x) _).trans (add_le_add ?_
    (odd_change s p.profile ⟨(ha'.trans_le hk.1).le,hk.2⟩
      ⟨(ha'.trans_le hb.1).le,hb.2⟩ x))
  rw [M.K_eq]
  exact periodicForm_diff s p.profile h₀ x

end GsqgSingular.Riesz
