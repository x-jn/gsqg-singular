/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszGroundError

@[expose] public section

/-!
# The leading shift of the periodic threshold

The small parameter is L^(-α-1). Its square is at most L^(-α-3)
for α > 1 and L ≥ 1. Testing on the line null vector therefore
gives the same precision as expanding the shear in physical space.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Profile Space kc Bump density d D Y m)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {α R ε b c a L : ℝ} {φ : ℝ → ℝ}

def leadingShift (ν : Measure ℝ) [IsProbabilityMeasure ν] (q b : ℝ) (v : Space ν) :=
  shearLead ν q * Y ν v / deriv (fun k => m ν q k 0) b

def expansionPrice (ν : Measure ℝ) [IsProbabilityMeasure ν] (α a R : ℝ) (v : Space ν) :=
  ((formPrice α a R)^2/(d (α-1)/2) + 2*(shearTail (α-1)+2) +
    |lineRemainder ν (α-1) (kc ν (α-1) 0) v| * (widthPrice α R)^2) /
    lineSlope ν (α-1) (kc ν (α-1) 0) v

theorem OriginVector.leading_pos {v : Space ν} (h : OriginVector ν (α-1) (kc ν (α-1) 0) v)
    (s : Scales (α-1) R ε) (p : Profile ε ν) :
    0 < leadingShift ν (α-1) (kc ν (α-1) 0) v := by
  have hy := (Band.Y_bounds s p (Lp.memLp v)).1
  rw [Band.mass_space,h.1,one_pow,mul_one] at hy
  have hd := h.slope s p
  rw [leadingShift,hd.2.deriv]
  exact div_pos (mul_pos (shearLead_pos s.exponent (by linarith [s.thin]) p)
    ((by norm_num : (0:ℝ) < 3/4).trans_le hy)) hd.1

theorem OriginVector.price_pos {v : Space ν} (h : OriginVector ν (α-1) (kc ν (α-1) 0) v)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (a : ℝ) :
    0 < expansionPrice ν α a R v := by
  have ht := shearTail_pos s.exponent
  have hd := Band.d_pos s.exponent
  refine div_pos ?_ (h.slope s p).1
  positivity

private theorem shift_arithmetic {f u t y l w x z r j i b c : ℝ}
    (hl : 0 < l) (hr : 0 ≤ r) (hw : |b-c| ≤ w*x) (h₂ : x^2 ≤ z)
    (hf : |f+u| ≤ j*z) (hu : |u+t*x*y| ≤ 2*(i*z))
    (hd : |0-f-l*(b-c)| ≤ r*(b-c)^2) :
    |c-(b+t*y/l*x)| ≤ ((j+2*i+r*w^2)/l)*z := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs,mul_pow] at hs
  have hsq := mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))) hr
  have ht := abs_le.mp (hd.trans hsq)
  have h := abs_le.mp hu
  have h' := abs_le.mp hf
  have he : c-(b+t*y/l*x) = (l*(c-b)-t*x*y)/l := by field_simp; ring
  rw [he,abs_div,abs_of_pos hl,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hl,abs_le]
  constructor <;> linarith only [ht.1,ht.2,h.1,h.2,h'.1,h'.2]

theorem Edge.expansion [IsProbabilityMeasure (density φ)]
    (he : Edge (density φ) α a R L c)
    (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (hL : 10*π < L) (ha' : 0 < a)
    (hb : a < kc (density φ) (α-1) 0)
    (hc : 2*fixedCost α L ≤ d (α-1)/2)
    (hr : c ≤ 5*kc (density φ) (α-1) 0/4)
    {v : Space (density φ)}
    (hv : OriginVector (density φ) (α-1) (kc (density φ) (α-1) 0) v) :
    |c-(kc (density φ) (α-1) 0 +
      leadingShift (density φ) (α-1) (kc (density φ) (α-1) 0) v*L^(-(α+1)))| ≤
      expansionPrice (density φ) α a R v * L^(-(α+3)) := by
  have hd := hv.slope s p.profile
  have hw := he.width H ha hu s p hL ha'
  rw [abs_sub_comm] at hw
  have hf := he.ground_error H ha hu s p hL ha' hb hc hv
  rw [fixed_diagonal s p.profile] at hf
  have he' := H.extra_expansion ha hu s p hL he.1.1.le v
  rw [hv.1,one_pow,mul_one] at he'
  have hh := line_taylor s p.profile (ha'.trans hb) ⟨(ha'.trans he.1.1).le,hr⟩ v
  rw [hv.D_zero s p.profile] at hh
  rw [leadingShift,hd.2.deriv,expansionPrice]
  refine shift_arithmetic hd.1 (abs_nonneg _) hw (squared_small ha (by linarith [two_le_pi]))
    hf he' (hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))

theorem period_shift (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (ha' : 0 < a) (hb : a < kc (density φ) (α-1) 0) {v : Space (density φ)}
    (hv : OriginVector (density φ) (α-1) (kc (density φ) (α-1) 0) v) :
    ∀ᶠ L : ℝ in atTop, ∃ c : ℝ, Edge (density φ) α a R L c ∧
    |c-(kc (density φ) (α-1) 0 +
      leadingShift (density φ) (α-1) (kc (density φ) (α-1) 0) v*L^(-(α+1)))| ≤
      expansionPrice (density φ) α a R v * L^(-(α+3)) := by
  have hd := half_pos (Band.d_pos s.exponent)
  have ht := (fixedCost_limit ha).const_mul 2
  have hh := (tendsto_rpow_neg_atTop (show 0 < α+1 by linarith)).const_mul (widthPrice α R)
  rw [mul_zero] at ht hh
  have hq := div_pos (ha'.trans hb) (show (0:ℝ) < 4 by norm_num)
  filter_upwards [fixed_images ha hu ha' s.Rpos,eventually_gt_atTop (10*π),
    fixed_edge ha hu s p ha' hb,ht.eventually (gt_mem_nhds hd),
    hh.eventually (gt_mem_nhds hq)] with L H hL he hc hw
  obtain ⟨c,he⟩ := he
  refine ⟨c,he,he.expansion H ha hu s p hL ha' hb hc.le ?_ hv⟩
  have h := (abs_le.mp (he.width H ha hu s p hL ha')).2.trans_lt hw
  linarith only [h]

end GsqgSingular.Riesz
