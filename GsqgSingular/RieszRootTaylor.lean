/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootTest

@[expose] public section

/-!
# Joint expansion in squared growth rate and period

All the inequalities hold for the actual null vector equation. No
uniqueness or smooth selection of its frequency is required.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales Profile density kc d floorK D Response edgeSlope Y)

variable {α R ε a k μ : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {φ : ℝ → ℝ} {n : ℕ}

def rootQuadratic (ν : Measure ℝ) [IsProbabilityMeasure ν] (α a R : ℝ) (v : Space ν) :=
  let c := floorK (α-1) R a/2
  (rootFormPrice α a R c)^2/(d (α-1)/2) + rootInversePrice α R c +
    |lineRemainder ν (α-1) (kc ν (α-1) 0) v| * (rootWidth α R c)^2

theorem rootQuadratic_pos (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (ha' : 0 < a) (v : Space ν) : 0 < rootQuadratic ν α a R v := by
  have hc := half_pos (Band.floorK_pos s ha')
  have h := rootInversePrice_pos ha hu s hc
  have hd := Band.d_pos s.exponent
  unfold rootQuadratic
  dsimp only
  positivity

theorem rootSize_sq {L : ℝ} (ha : 1 < α) (hL : 1 ≤ L) (μ : ℝ) :
    (rootSize α L μ)^2 ≤ 2*(μ^4+L^(-(α+3))) := by
  unfold rootSize
  linarith only [sq_nonneg (μ^2-L^(-(α+1))),squared_small ha hL]

private theorem root_arithmetic {r s a b i j t x y l p q f g c k v w : ℝ}
    (hk : |k-b| ≤ w*l)
    (h₁ : |f+g+t*i| ≤ p*l^2) (h₂ : |t*(i-j)| ≤ q*l^2)
    (h₃ : |g+a*x*v| ≤ 2*(c*y)) (h₄ : |0-f-s*(b-k)| ≤ r*(b-k)^2) :
    |s*(k-b)+t*j-a*v*x| ≤ (p+q+|r| * w^2)*l^2 + 2*c*y := by
  have hw := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs,mul_pow,← neg_sub b k,neg_sq] at hw
  have hh := abs_le.mp (h₄.trans (mul_le_mul (le_abs_self _) hw
    (sq_nonneg _) (abs_nonneg _)))
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

theorem FixedImages.joint (H : FixedImages α a R (movingLength n k))
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < movingLength n k) (ha' : 0 < a) (hk : k ∈ Icc a R)
    (hb : a ≤ kc (density φ) (α-1) 0)
    (M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k)
    (hc : 2*fixedCost α (movingLength n k) ≤ d (α-1)/2)
    (hr : k ≤ 5*kc (density φ) (α-1) 0/4)
    (hat : AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ)
    {v z : Space (density φ)} (hv : OriginVector (density φ) (α-1) (kc (density φ) (α-1) 0) v)
    (hz : Response (density φ) (α-1) (kc (density φ) (α-1) 0) 0 v z) :
    let ν := density φ
    let b := kc ν (α-1) 0
    let L := movingLength n k
    |lineSlope ν (α-1) b v*(k-b) + μ^2*⟪v,z⟫ -
      shearLead ν (α-1)*Y ν v*L^(-(α+1))| ≤
      rootQuadratic ν α a R v*(rootSize α L μ)^2 + 2*(shearTail (α-1)+2)*L^(-(α+3)) := by
  intro ν b L
  have hw := (H.root_width ha hu s p hL ha' hk M hc hat).1
  have h₁ := H.null_test ha hu s p hL ha' hk hb M hc hat hv
  rw [MovingBlock.pencil,Band.Hilbert.shift_apply,show M.A v v =
    periodicForm ν α L k 2 v v from M.A_eq _ _,fixed_diagonal s p.profile] at h₁
  have h₂ := H.inverse_test ha hu s p hL ha' hk hb M hw hv.1 hz
  have h₃ := H.extra_expansion ha hu s p hL hk.1 v
  rw [hv.1,one_pow,mul_one] at h₃
  have h₄ := line_taylor s p.profile (ha'.trans_le hb) ⟨(ha'.trans_le hk.1).le,hr⟩ v
  rw [hv.D_zero s p.profile] at h₄
  exact root_arithmetic hw h₁ h₂ h₃ h₄

def jointBound (ν : Measure ℝ) [IsProbabilityMeasure ν] (α a R : ℝ) (v : Space ν) :=
  2*rootQuadratic ν α a R v + 2*(shearTail (α-1)+2)

theorem jointBound_pos (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (ha' : 0 < a) (v : Space ν) : 0 < jointBound ν α a R v := by
  have := rootQuadratic_pos ha hu s ha' v
  have := shearTail_pos s.exponent
  unfold jointBound
  positivity

theorem joint_expansion (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (ha' : 0 < a) (hb : a ≤ kc (density φ) (α-1) 0)
    {v z : Space (density φ)} (hv : OriginVector (density φ) (α-1) (kc (density φ) (α-1) 0) v)
    (hz : Response (density φ) (α-1) (kc (density φ) (α-1) 0) 0 v z) :
    let ν := density φ
    let b := kc ν (α-1) 0
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Icc a R, ∀ μ : ℝ,
    let L := movingLength n k
    AtRate ν (periodicWeak ν α L k) μ →
    |lineSlope ν (α-1) b v*(k-b) + μ^2*⟪v,z⟫ -
      shearLead ν (α-1)*Y ν v*L^(-(α+1))| ≤
      jointBound ν α a R v*(μ^4+L^(-(α+3))) := by
  intro ν b
  have hb' : 0 < b := ha'.trans_le hb
  have hc := (fixedCost_limit ha).const_mul 2
  have hd := (movingPrice_limit ha R).const_mul 2
  have hw := (tendsto_rpow_neg_atTop (show 0 < α+1 by linarith)).const_mul (widthPrice α R)
  rw [mul_zero] at hc hd hw
  have hi := on_moving_period s.Rpos (((fixed_images ha hu ha' s.Rpos).and
    (hc.eventually (gt_mem_nhds (half_pos (Band.d_pos s.exponent))))).and
      (hw.eventually (gt_mem_nhds (div_pos hb' (by norm_num : (0:ℝ) < 4)))))
  filter_upwards [hi,hd.eventually (gt_mem_nhds (half_pos (Band.floorK_pos s ha'))),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*R))]
    with n h hK hn
  intro k hk μ L hat
  have hk' := ha'.trans_le hk.1
  obtain ⟨⟨H,hsmall⟩,hwidth⟩ := h k ⟨hk',hk.2⟩
  obtain ⟨M⟩ := movingBlock_exists ha hu s p ha' hn (le_of_lt hK) hk
  have hL := (movingLength_facts hk' (by linarith [hk.2] : 5*k < n)).2.2.2.1
  have h₀ := (H.root_width ha hu s p hL ha' hk M hsmall.le hat).2
  have hr : k ≤ 5*b/4 := by linarith only [h₀,hwidth]
  refine (H.joint ha hu s p hL ha' hk hb M hsmall.le hr hat hv hz).trans ?_
  have h₁ := rootQuadratic_pos ha hu s ha' v
  have h₂ := shearTail_pos s.exponent
  have hL' : 1 ≤ L := by unfold L; linarith only [hL,two_le_pi]
  have h₃ := mul_le_mul_of_nonneg_left (rootSize_sq ha hL' μ) h₁.le
  unfold jointBound
  linarith only [h₃,mul_nonneg (show 0 ≤ shearTail (α-1)+2 by positivity)
    (show 0 ≤ μ^4 by positivity)]

end GsqgSingular.Riesz
