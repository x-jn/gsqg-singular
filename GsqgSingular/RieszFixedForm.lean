/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszFixedImages
public import GsqgSingular.RieszShearExpansion
public import GsqgSingular.RieszHighGap
public import GsqgSingular.RieszVariation

@[expose] public section

/-!
# The even periodic form on a compact frequency interval

The leading defect is a negative multiple of the shear form Y. The
noncentral images for the oscillatory block contribute only to the remainder.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Space Scales Bump Profile density Y D)

variable {α ε R a k h L : ℝ} {φ : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def fixedPrice (α : ℝ) := 20 * Cboth α 1 * (2*π)^(α+1) + 2

theorem fixedPrice_pos (ha : 1 < α) (hu : α < 2) : 0 < fixedPrice α := by
  have := Cboth_pos ha hu 1
  unfold fixedPrice
  positivity

def fixedCost (α L : ℝ) := fixedPrice α * L^(-(α+1))

theorem FixedImages.small (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (hL : 10*π < L) (hk : a ≤ k) :
    Small (density φ) (shearError (density φ) α L)
      (imageKernel α L k 2) (fixedCost α L) := by
  let _ := p.probability
  have hL' : 1 ≤ L := by linarith [two_le_pi]
  have hL₀ := zero_lt_one.trans_le hL'
  have hc := Cboth_pos ha hu 1
  refine ⟨by unfold fixedCost fixedPrice; positivity,?_,imageKernel_measurable ha hu _ _ _,?_,?_,?_⟩
  · have ht := (p.shear_smooth s.exponent).continuous.measurable
    exact (Measurable.tsum fun _ => ht.comp (measurable_id.add measurable_const)).sub ht
  · intro w
    simp only [imageKernel,Band.a,Band.r,Prod.fst_swap,Prod.snd_swap,
      abs_sub_comm w.2 w.1,add_comm w.2 w.1]
  · filter_upwards [p.profile.strip] with z hz
    have he := s.point hz
    have hw := shearError_bound ha hu (by linarith [s.thin]) p.profile hL
      (show |z| ≤ 3 from abs_le.mpr ⟨by linarith,by linarith⟩) 0
    rw [iteratedDeriv_zero,show -(α-1)-2 = -(α+1) by ring] at hw
    rw [fixedCost,fixedPrice,add_mul,Real.norm_eq_abs]
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans hw).trans
      (le_add_of_nonneg_right (by positivity))
  · filter_upwards [p.profile.pairs] with w hw
    rw [fixedCost,fixedPrice,add_mul]
    exact (H.kernel s hk hw).trans ((mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hL' (show -(α+3) ≤ -(α+1) by linarith))
      (show (0:ℝ) ≤ 2 by norm_num)).trans (le_add_of_nonneg_left (by positivity)))

def fixedExtra (ν : Measure ℝ) (α L k : ℝ) (x : Space ν) :=
  extra (shearError ν α L) (imageKernel α L k 2) x x

theorem fixed_diagonal (s : Scales (α-1) R ε) (p : Profile ε ν)
    (L k : ℝ) (x : Space ν) :
    periodicForm ν α L k 2 x x = D ν (α-1) k 0 x + fixedExtra ν α L k x := by
  obtain ⟨A,hs,he⟩ := Band.form_bilinear s p k 0 2
  rw [periodicForm,corrected,Band.weak_eq hs he,he,fixedExtra,D]

theorem FixedImages.extra_step (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (hL : 10*π < L)
    (hk : a ≤ k) (hh : k ≤ h) (hr : h ≤ R) (x : Space (density φ)) :
    |fixedExtra (density φ) α L h x - fixedExtra (density φ) α L k x| ≤
      4*L^(-(α+3))*(h-k)*‖x‖^2 := by
  let _ := p.probability
  have hp : 0 < L := by linarith [pi_pos]
  have h₀ := sub_nonneg.mpr hh
  rw [show 4*L^(-(α+3))*(h-k) = 2 * (2*L^(-(α+3))*(h-k)) by ring]
  apply (H.small ha hu s p hL (hk.trans hh)).subtract (H.small ha hu s p hL hk) (by positivity)
  · exact Eventually.of_forall fun _ => by rw [sub_self,norm_zero]; positivity
  exact p.profile.pairs.mono (fun w hw => H.step s hk hh hr hw)

def shearLinear (ν : Measure ℝ) (α L y : ℝ) := -(shearLead ν (α-1)*L^(-(α+1))) * y

theorem shearLinear_small (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Profile ε ν) (hL : 0 < L) :
    Small ν (shearLinear ν α L) 0 (2*shearLead ν (α-1)*L^(-(α+1))) := by
  have hc := shearLead_pos s.exponent (by linarith [s.thin]) p
  refine ⟨by positivity,by unfold shearLinear; fun_prop,measurable_const,fun _ => rfl,?_,?_⟩
  · filter_upwards [p.strip] with z hz
    have h := s.point hz
    have hw : |z| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [shearLinear,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by positivity :
      0 < shearLead ν (α-1)*L^(-(α+1)))]
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)
  exact Eventually.of_forall fun _ => by rw [Pi.zero_apply,norm_zero]; positivity

theorem shearLinear_diag (ν : Measure ℝ) (α L : ℝ) (x : Space ν) :
    extra (shearLinear ν α L) 0 x x = -(shearLead ν (α-1)*L^(-(α+1))) * Y ν x := by
  simp only [extra,vPair,ePair,Pi.zero_apply,zero_mul,integral_zero,sub_zero,shearLinear,Y,
    sq,mul_assoc,integral_const_mul]

theorem FixedImages.extra_expansion (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hk : a ≤ k) (x : Space (density φ)) :
    |fixedExtra (density φ) α L k x +
      shearLead (density φ) (α-1)*L^(-(α+1))*Y (density φ) x| ≤
      2*((shearTail (α-1)+2)*L^(-(α+3)))*‖x‖^2 := by
  have hp : 10 < L := by linarith [two_le_pi]
  have hL' : 0 < L := by linarith
  have ht := shearTail_pos s.exponent
  rw [← sub_neg_eq_add,← neg_mul,← shearLinear_diag]
  apply (H.small ha hu s p hL hk).subtract (shearLinear_small ha hu s p.profile hL') (by positivity)
  · filter_upwards [p.profile.strip] with z hz
    have hw := s.point hz
    rw [shearLinear,neg_mul,sub_neg_eq_add,mul_right_comm (shearLead _ _),Real.norm_eq_abs,add_mul]
    exact (shear_expansion ha hu (by linarith [s.thin]) p.profile hp
      (abs_lt.mpr ⟨by linarith,by linarith⟩)).trans (le_add_of_nonneg_right (by positivity))
  filter_upwards [p.profile.pairs] with w hw
  rw [Pi.zero_apply,sub_zero,add_mul]
  exact (H.kernel s hk hw).trans (le_add_of_nonneg_left (by positivity))

end GsqgSingular.Riesz
