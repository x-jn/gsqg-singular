/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszEigenReality

@[expose] public section

/-!
# Real spectral points are precisely signed weak growth rates
-/

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace GsqgSingular.Riesz
open Hyperplane (Pair Graph FullGraph graphMap graphEquiv)
open Band (Space Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {α L k R ε g c a : ℝ}
  {H : Operators ν α L k} {X : Graph ν} {z : ℂ}

theorem real_copies (H : Operators ν α L k) (s : Scales (α-1) R ε) (p : Profile ε ν)
    (a : ℝ) (V : Pair (Graph ν)) :
    H.complex s p (graphEquiv s p V) = (a:ℂ) • graphEquiv s p V ↔
      H.generator V.fst = a • V.fst ∧ H.generator V.snd = a • V.snd := by
  rw [coupled_iff,Coupled,Complex.ofReal_re,Complex.ofReal_im,
    zero_smul,zero_smul,sub_zero,add_zero]

theorem Stabilized.real_point (h : Stabilized H g c) (hc : 0 < c)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (ha : a ≠ 0) :
    (a:ℂ) ∈ spectrum ℂ (H.complex s p) ↔
      ∃ X ≠ 0, H.generator X = a • X := by
  rw [h.alternative hc s p (by rwa [Complex.ofReal_re])]
  constructor
  · rintro ⟨f,hf,he⟩
    obtain ⟨V,rfl⟩ := (graphEquiv s p).surjective f
    obtain ⟨h₁,h₂⟩ := (real_copies H s p a V).mp he
    by_cases h : V.fst = 0
    · exact ⟨_,fun hh => hf (by rw [show V = 0 from pair_ext h hh,map_zero]),h₂⟩
    exact ⟨_,h,h₁⟩
  rintro ⟨X,hX,he⟩
  let V := Hyperplane.realCopy X
  refine ⟨graphEquiv s p V,fun hh => ?_,(real_copies H s p a V).mpr ⟨he,?_⟩⟩
  · exact hX (congrArg WithLp.fst ((graphEquiv s p).injective (hh.trans (map_zero _).symm)))
  change H.generator 0 = a • (0:Graph ν)
  rw [map_zero,smul_zero]

theorem Operators.weak_generator (H : Operators ν α L k) (hk : 0 < k)
    (a : ℝ) (X : Graph ν) :
    H.generator X = (k*a) • X ↔ periodicWeak ν α L k a X.fst X.snd := by
  have he : periodicWeak ν α L k a X.fst X.snd ↔
      op H.K X.snd = a • X.fst ∧ op H.A X.fst = (-a) • X.snd := by
    change ((∀ y, periodicForm ν α L k 0 X.snd y = a*⟪X.fst,y⟫) ∧
       ∀ y, periodicForm ν α L k 2 X.fst y = -a*⟪X.snd,y⟫) ↔ _
    simp_rw [← H.K_eq,← H.A_eq,← op_inner,← real_inner_smul_left]
    exact and_congr ⟨ext_inner_right ℝ,fun h _ => by rw [h]⟩
      ⟨ext_inner_right ℝ,fun h _ => by rw [h]⟩
  rw [he,← smul_smul]
  have h (X : Graph ν) :
      H.generator X = k • (WithLp.toLp 2 (op H.K X.snd,-op H.A X.fst) : Graph ν) := rfl
  rw [h,(smul_right_injective _ hk.ne').eq_iff]
  constructor
  · intro hx
    have hh : -op H.A X.fst = a • X.snd := congrArg WithLp.snd hx
    exact ⟨congrArg WithLp.fst hx,by rw [neg_smul,← hh,neg_neg]⟩
  rintro ⟨hx,hy⟩
  refine pair_ext hx ?_
  change -op H.A X.fst = a • X.snd
  rw [hy,neg_smul,neg_neg]

theorem Operators.first_ne (H : Operators ν α L k) (ha : a ≠ 0)
    (hX : X ≠ 0) (he : H.generator X = a • X) : X.fst ≠ 0 := by
  intro hx
  have hh : k • -op H.A X.fst = a • X.snd := congrArg WithLp.snd he
  rw [hx,map_zero,neg_zero,smul_zero] at hh
  exact hX (pair_ext hx ((smul_right_injective _ ha) (hh.symm.trans (smul_zero _).symm)))

theorem Operators.flip_rate (H : Operators ν α L k) (a : ℝ) :
    (∃ X ≠ 0, H.generator X = -a • X) ↔
      ∃ X ≠ 0, H.generator X = a • X := by
  let F (X : Graph ν) : Graph ν := WithLp.toLp 2 (X.fst,-X.snd)
  have hf (X : Graph ν) (hx : X ≠ 0) : F X ≠ 0 := by
    intro h
    have hh : -X.snd = 0 := congrArg WithLp.snd h
    have hh' : X.fst = 0 := congrArg WithLp.fst h
    exact hx (pair_ext hh' (neg_eq_zero.mp hh))
  have he (b : ℝ) (X : Graph ν) (h : H.generator X = b • X) :
      H.generator (F X) = (-b) • F X := by
    have hx : k • op H.K X.snd = b • X.fst := congrArg WithLp.fst h
    have hy : k • -op H.A X.fst = b • X.snd := congrArg WithLp.snd h
    apply pair_ext
    · change k • op H.K (-X.snd) = (-b) • X.fst
      rw [map_neg,smul_neg,hx,neg_smul]
    change k • -op H.A X.fst = (-b) • (-X.snd)
    rw [hy,neg_smul,smul_neg,neg_neg]
  constructor
  · rintro ⟨X,hx,hh⟩
    exact ⟨F X,hf X hx,by simpa only [neg_neg] using he _ X hh⟩
  rintro ⟨X,hx,hh⟩
  exact ⟨F X,hf X hx,he _ X hh⟩

theorem Stabilized.rate_iff (h : Stabilized H g c) (hc : 0 < c)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (hk : 0 < k) (hz : z.re ≠ 0) :
    z ∈ spectrum ℂ (H.complex s p) ↔
      z.im = 0 ∧ ∃ x y, x ≠ 0 ∧ periodicWeak ν α L k (|z.re|/k) x y := by
  have he : z ∈ spectrum ℂ (H.complex s p) ↔
      z.im = 0 ∧ (z.re:ℂ) ∈ spectrum ℂ (H.complex s p) := by
    have hz' (h₀ : z.im = 0) : (z.re : ℂ) = z := by
      apply Complex.ext <;> simp [h₀]
    exact ⟨fun hsp => ⟨h.real hc s p hk hz hsp,by rwa [hz' (h.real hc s p hk hz hsp)]⟩,
      fun ⟨h₀,hsp⟩ => by rwa [hz' h₀] at hsp⟩
  rw [he,h.real_point hc s p hz]
  apply and_congr_right
  intro _
  have hh : (∃ X ≠ 0, H.generator X = z.re • X) ↔
      ∃ X ≠ 0, H.generator X = |z.re| • X := by
    rcases le_total 0 z.re with ht|ht
    · rw [abs_of_nonneg ht]
    rw [abs_of_nonpos ht,H.flip_rate]
  rw [hh]
  have hw : k*(|z.re|/k) = |z.re| := mul_div_cancel₀ _ hk.ne'
  constructor
  · rintro ⟨X,hx,hg⟩
    exact ⟨X.fst,X.snd,H.first_ne (abs_pos.mpr hz).ne' hx hg,
      (H.weak_generator hk _ _).mp (by rwa [hw])⟩
  rintro ⟨x,y,hx,hy⟩
  let X : Graph ν := WithLp.toLp 2 (x,y)
  exact ⟨X,fun h => hx (congrArg WithLp.fst h),by
    rw [← hw]
    exact (H.weak_generator hk _ X).mpr hy⟩

end GsqgSingular.Riesz
