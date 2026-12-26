/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRowGap
public import GsqgSingular.MonotoneBandSupport

@[expose] public section

/-!
# A maximum principle for integral rows after removing the mean
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile Bump density)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε k L η c r C X m t : ℝ} {x : Space ν} {φ : ℝ → ℝ}

def rowOffset (ν : Measure ℝ) (α L t r : ℝ) (z : ℝ) :=
  pair (α-1) z t + shearError ν α L t - r

theorem rowOffset_integrable (s : Scales (α-1) R ε) (p : Profile ε ν) (L t r : ℝ) :
    Integrable (rowOffset ν α L t r) ν :=
  ((U_pair_integrable s.exponent p t).add (integrable_const _)).sub (integrable_const _)

theorem rowOffset_integral (s : Scales (α-1) R ε) (p : Profile ε ν) (L t r : ℝ) :
    (∫ z, rowOffset ν α L t r z ∂ν) = periodicU ν (α-1) L t - r := by
  have h := U_pair_integrable s.exponent p t
  unfold rowOffset
  have hh : Integrable (fun z => pair (α-1) z t + shearError ν α L t) ν :=
    h.add (integrable_const _)
  rw [integral_sub hh (integrable_const r),
    integral_add h (integrable_const (shearError ν α L t))]
  simp only [integral_const,probReal_univ,one_smul,shearError,Band.U,pair]
  ring

theorem periodicT_adjusted
    (h : Integrable (fun z => periodicPair α L k η (t,z) * x z) ν) (c : ℝ) :
    Integrable (fun z => (periodicPair α L k η (t,z)-c) * x z) ν ∧
    periodicT α L k η x t - c * Band.mean ν x =
      ∫ z, (periodicPair α L k η (t,z)-c) * x z ∂ν := by
  have hc := ((Lp.memLp x).integrable (by norm_num)).const_mul c
  simp only [sub_mul]
  exact ⟨h.sub hc,by rw [periodicT,Band.mean,← integral_const_mul,integral_sub h hc]⟩

theorem RowGap.abs_action (h : RowGap ν α L k η c r C)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (hX : 0 ≤ X)
    (hx : ∀ᵐ z ∂ν, |x z| ≤ X)
    (hi : ∀ᵐ t ∂ν, Integrable (fun z => periodicPair α L k η (t,z) * x z) ν) :
    ∀ᵐ t ∂ν, |periodicT α L k η x t - c*Band.mean ν x| ≤
      (periodicU ν (α-1) L t - r)*X := by
  filter_upwards [h,hi] with t ht hit
  rw [(periodicT_adjusted hit c).2,← rowOffset_integral s p,← integral_mul_const,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((rowOffset_integrable s p L t r).mul_const X)
  filter_upwards [ht,hx] with z hz hz'
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.1)]
  refine (mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hz.1)).trans ?_
  exact mul_le_mul_of_nonneg_right (by unfold rowOffset; linarith only [hz.2.1]) hX

theorem RowGap.min_action (h : RowGap ν α L k η c r C)
    (s : Scales (α-1) R ε) (p : Profile ε ν)
    (hx : ∀ᵐ z ∂ν, m ≤ x z)
    (hi : ∀ᵐ t ∂ν, Integrable (fun z => periodicPair α L k η (t,z) * x z) ν) :
    ∀ᵐ t ∂ν, (periodicU ν (α-1) L t - (if 0 ≤ m then C else r))*m ≤
      periodicT α L k η x t - c*Band.mean ν x := by
  filter_upwards [h,hi] with t ht hit
  obtain ⟨hj,he⟩ := periodicT_adjusted hit c
  rw [he,← rowOffset_integral s p,← integral_mul_const]
  apply integral_mono_ae ((rowOffset_integrable s p L t _).mul_const m) hj
  filter_upwards [ht,hx] with z hz hz'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hz.1))
  unfold rowOffset
  split_ifs with hm
  · exact mul_le_mul_of_nonneg_right (by linarith only [hz.2.2]) hm
  · exact mul_le_mul_of_nonpos_right (by linarith only [hz.2.1]) (le_of_not_ge hm)

theorem strip_maximum (s : Scales (α-1) R ε) (p : Bump ε φ)
    {f U : ℝ → ℝ} (hf : Continuous f) (hu : Continuous U)
    {B : ℝ} (ht : t ∈ Band.I ε) (he : |f t| = X)
    (h : ∀ᵐ z ∂density φ, |U z * f z| ≤ (U z-r)*X+B) : r*X ≤ B := by
  have hw := p.le_on_of_ae s.pos (hf:=((hu.mul hf).abs.continuousOn))
    (hg:=((hu.sub continuous_const).mul continuous_const |>.add continuous_const).continuousOn)
    h t ht
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,abs_mul,he] at hw
  have hX : 0 ≤ X := he ▸ abs_nonneg _
  linarith only [hw,mul_le_mul_of_nonneg_right (le_abs_self (U t)) hX]

theorem strip_minimum (s : Scales (α-1) R ε) (p : Bump ε φ)
    {f U : ℝ → ℝ} (hf : Continuous f) (hu : Continuous U)
    {B : ℝ} (ht : t ∈ Band.I ε) (he : f t = m)
    (h : ∀ᵐ z ∂density φ, (U z-r)*m+B ≤ U z*f z) : B ≤ r*m := by
  have hw := p.le_on_of_ae s.pos
    (hf:=((hu.sub continuous_const).mul continuous_const |>.add continuous_const).continuousOn)
    (hg:=(hu.mul hf).continuousOn) h t ht
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,he] at hw
  linarith only [hw]

end GsqgSingular.Riesz
