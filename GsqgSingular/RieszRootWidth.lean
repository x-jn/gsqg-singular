/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootOdd

@[expose] public section

/-!
# The distance of any positive root to the neutral line frequency
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump Space density kc d gap floorK derivativeLow)

variable {α R ε a k b c L μ : ℝ} {φ : ℝ → ℝ} {n : ℕ}

def rootSize (α L μ : ℝ) := μ^2+L^(-(α+1))
def rootWidth (α R c : ℝ) := (2*fixedPrice α+1/c)/derivativeLow (α-1) R

theorem rootWidth_pos (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε) (hc : 0 < c) :
    0 < rootWidth α R c :=
  div_pos (add_pos (mul_pos (by norm_num) (fixedPrice_pos ha hu))
    (by positivity)) (Band.derivativeLow_pos s)

theorem FixedImages.repair (H : FixedImages α a R (movingLength n k))
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < movingLength n k) (ha' : 0 < a) (hk : k ∈ Icc a R)
    (M : MovingBlock (density φ) α c n k)
    (hc : 2*fixedCost α (movingLength n k) ≤ d (α-1)/2) (x : Space (density φ)) :
    d (α-1)/2 * ‖x‖^2 ≤ M.A x x + gap (α-1) R * ⟪Band.e (density φ),x⟫^2 := by
  have ht := Band.D_gap s p.profile (Lp.memLp x)
    ⟨(ha'.trans_le hk.1).le,hk.2⟩ (le_refl 0)
  rw [Band.variance,Band.mean_space,Band.mass_space,Band.D] at ht
  have h := periodicForm_diff s p.profile (H.small ha hu s p hL hk.1) x
  rw [← M.operators.A_eq] at h
  change |M.A x x - _| ≤ _ at h
  linarith only [ht,(abs_le.mp h).1,
    mul_le_mul_of_nonneg_right s.gap_large (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)]

theorem FixedImages.root_bottom (H : FixedImages α a R (movingLength n k))
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < movingLength n k) (ha' : 0 < a) (hk : k ∈ Icc a R)
    (M : MovingBlock (density φ) α c n k)
    (hc : 2*fixedCost α (movingLength n k) ≤ d (α-1)/2)
    (hat : AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ) :
    fixedBottom (density φ) α (movingLength n k) k ∈ Icc (-(μ^2/c)) 0 := by
  rw [fixedBottom_moving M]
  refine ⟨le_ray (basis_nonzero _) (fun x => ?_),?_⟩
  · have h := M.pencil_nonnegative (half_pos (Band.d_pos s.exponent))
      (H.repair ha hu s p hL ha' hk M hc) hat x
    linarith only [h,(M.inv_range (sq_nonneg μ) x).2]
  obtain ⟨x,y,hx,he,_⟩ := hat
  have hn : x ≠ 0 := fun h => by simp [h] at hx
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hn))
  rw [zero_mul]
  exact ((ray_test M.A x).trans (M.inv_range (sq_nonneg μ) x).1).trans_eq
    (((M.level _ _ _).mp he).2 x)

theorem FixedImages.root_width (H : FixedImages α a R (movingLength n k))
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < movingLength n k) (ha' : 0 < a) (hk : k ∈ Icc a R)
    (M : MovingBlock (density φ) α c n k)
    (hc : 2*fixedCost α (movingLength n k) ≤ d (α-1)/2)
    (hat : AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ) :
    let b := kc (density φ) (α-1) 0
    |k-b| ≤ rootWidth α R c * rootSize α (movingLength n k) μ ∧
      k-b ≤ widthPrice α R * (movingLength n k)^(-(α+1)) := by
  intro b
  have hs := H.root_bottom ha hu s p hL ha' hk M hc hat
  have ht := abs_le.mp (H.bottom_diff ha hu s p hL ha' hk.1)
  have hd := Band.derivativeLow_pos s
  have hp := fixedPrice_pos ha hu
  have hc' := M.floor_pos
  have h₀ : 0 < movingLength n k := by linarith [pi_pos]
  have hl := lt_of_lt_of_le ha' hk.1
  have hh : 0 ≤ (1/c)*(movingLength n k)^(-(α+1)) := by positivity
  have hm : 0 ≤ (1/c)*μ^2 := by positivity
  have ht' : 0 ≤ 2*fixedPrice α*μ^2 := by positivity
  have hi : 0 ≤ widthPrice α R*(movingLength n k)^(-(α+1)) := by
    have := widthPrice_pos ha hu s
    positivity
  unfold fixedCost at ht
  rw [rootWidth,rootSize,div_mul_eq_mul_div,le_div_iff₀ hd]
  rcases le_total k b with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    refine ⟨?_,(sub_nonpos.mpr he).trans hi⟩
    have ht₀ := below_slope s p.profile hl he
    rw [div_eq_mul_inv] at hs
    rw [one_div] at hh hm ⊢
    linarith only [ht.2,hs.1,ht₀,hh,ht']
  rw [abs_of_nonneg (sub_nonneg.mpr he),widthPrice,div_mul_eq_mul_div,le_div_iff₀ hd]
  have ht₀ := above_slope s p.profile hk.2 he
  constructor <;> linarith only [ht.1,hs.2,ht₀,ht',hm,hh]

end GsqgSingular.Riesz
