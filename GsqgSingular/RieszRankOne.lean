/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszComplexShift
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

/-!
# A rank-one alternative for the complex graph

The two real copies of a rank-one correction give a single complex line.
A shift of the uncorrected graph can therefore fail to be invertible only
through an eigenvector.
-/

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace GsqgSingular.Riesz
open Hyperplane (Pair Graph FullGraph graphProjection graphMap graphEquiv)
open Band (Space Scales Profile)

section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {S T : F →L[ℂ] F} {b : F}

theorem rank_one_alternative (ht : Function.Bijective T)
    (hd : ∀ x, ∃ c : ℂ, S x = T x + c • b)
    (hs : ∀ x, S x = 0 → x = 0) : Function.Bijective S := by
  refine ⟨fun x y h => sub_eq_zero.mp (hs _ (by rw [map_sub,h,sub_self])),?_⟩
  intro y
  obtain ⟨x,hx⟩ := ht.2 y
  obtain ⟨c,hc⟩ := hd x
  by_cases hb : b = 0
  · exact ⟨x,by rw [hc,hx,hb,smul_zero,add_zero]⟩
  obtain ⟨u,hu⟩ := ht.2 b
  obtain ⟨d,hdu⟩ := hd u
  have hu' : S u = (1+d) • b := by rw [hdu,hu,add_smul,one_smul]
  have hne : 1+d ≠ 0 := by
    intro h
    have h₁ := hs u (by rw [hu',h,zero_smul])
    exact hb (hu.symm.trans (by rw [h₁,map_zero]))
  exact ⟨x-(c/(1+d)) • u,by
    rw [map_sub,map_smul,hc,hx,hu',smul_smul,div_mul_cancel₀ _ hne,add_sub_cancel_right]⟩

def spectralShift (P : F →L[ℂ] F) (z : ℂ) : F →L[ℂ] F :=
  algebraMap ℂ (F →L[ℂ] F) z - P

theorem spectralShift_apply (P : F →L[ℂ] F) (z : ℂ) (x : F) :
    spectralShift P z x = z • x - P x := rfl

variable [CompleteSpace F]

theorem spectrum_shift (P : F →L[ℂ] F) (z : ℂ) :
    z ∈ spectrum ℂ P ↔ ¬ Function.Bijective (spectralShift P z) := by
  exact spectrum.mem_iff.trans (not_congr ContinuousLinearMap.isUnit_iff_bijective)

theorem spectral_alternative {z : ℂ} (ht : Function.Bijective (spectralShift T z))
    (hd : ∀ x, ∃ c : ℂ, T x = S x + c • b) :
    z ∈ spectrum ℂ S ↔ ∃ x ≠ 0, S x = z • x := by
  rw [spectrum_shift]
  constructor
  · intro h
    by_contra! hn
    apply h
    apply rank_one_alternative (b:=b) ht
    · intro x
      obtain ⟨c,hc⟩ := hd x
      exact ⟨c,by rw [spectralShift_apply,spectralShift_apply,hc,← sub_sub,
        sub_add_cancel]⟩
    intro x hx
    rw [spectralShift_apply,sub_eq_zero] at hx
    exact by_contra fun hne => hn x hne hx.symm
  rintro ⟨x,hx,he⟩ h
  exact hx (h.1 (by rw [map_zero,spectralShift_apply,he,sub_self]))

end General

variable {ν : Measure ℝ} {q R ε : ℝ}

def complexGraph (s : Scales q R ε) (p : Profile ε ν) (P : Graph ν →L[ℝ] Graph ν) :
    FullGraph ν →L[ℂ] FullGraph ν :=
  let u : FullGraph ν →ₗ[ℂ] FullGraph ν := {
    toFun := graphProjection s p P
    map_add' := map_add _
    map_smul' := fun c x => Hyperplane.graphProjection_smul s p P c x }
  u.mkContinuous ‖graphProjection s p P‖ (graphProjection s p P).le_opNorm

theorem complexGraph_apply (s : Scales q R ε) (p : Profile ε ν) (P : Graph ν →L[ℝ] Graph ν)
    (X : Pair (Graph ν)) :
    complexGraph s p P (graphEquiv s p X) =
      graphEquiv s p (Hyperplane.block P P X) := Hyperplane.graphProjection_apply _ _ _ _

theorem complexGraph_coordinates (s : Scales q R ε) (p : Profile ε ν)
    (P : Graph ν →L[ℝ] Graph ν) (z : ℂ) (X : Pair (Graph ν)) :
    spectralShift (complexGraph s p P) z (graphEquiv s p X) =
      graphEquiv s p (doubledShift P z X) := by
  rw [spectralShift_apply,complexGraph_apply,doubledShift_apply,map_sub,map_add,map_smul,
    map_smul,Hyperplane.graphEquiv_I,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,← add_smul]
  change z • graphEquiv s p X - graphEquiv s p (Hyperplane.block P P X) =
    ((z.re:ℂ)+(z.im:ℂ)*Complex.I) • graphEquiv s p X - graphEquiv s p (Hyperplane.block P P X)
  rw [Complex.re_add_im]

theorem complexGraph_bijective (s : Scales q R ε) (p : Profile ε ν)
    (P : Graph ν →L[ℝ] Graph ν) (z : ℂ) (h : Function.Bijective (doubledShift P z)) :
    Function.Bijective (spectralShift (complexGraph s p P) z) := by
  constructor
  · intro x y
    obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective x
    obtain ⟨Y,rfl⟩ := (graphEquiv s p).surjective y
    rw [complexGraph_coordinates,complexGraph_coordinates]
    exact fun he => congrArg (graphEquiv s p) (h.1 ((graphEquiv s p).injective he))
  intro y
  obtain ⟨Y,rfl⟩ := (graphEquiv s p).surjective y
  obtain ⟨X,rfl⟩ := h.2 Y
  exact ⟨graphEquiv s p X,complexGraph_coordinates _ _ _ _ _⟩

theorem graphEquiv_multiple (s : Scales q R ε) (p : Profile ε ν) (x : Graph ν) (a b : ℝ) :
    graphEquiv s p (WithLp.toLp 2 (a • x,b • x)) =
      ((a:ℂ)+Complex.I*b) • graphMap s p x := by
  change graphMap s p (a • x) + Complex.I • graphMap s p (b • x) = _
  rw [map_smul,map_smul,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,add_smul]
  rfl

theorem complexGraph_rank (s : Scales q R ε) (p : Profile ε ν)
    {P Q : Graph ν →L[ℝ] Graph ν} {w : Graph ν}
    (h : ∀ x, ∃ a : ℝ, Q x = P x + a • w) (f : FullGraph ν) :
    ∃ c : ℂ, complexGraph s p Q f = complexGraph s p P f + c • graphMap s p w := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  obtain ⟨a,ha⟩ := h X.fst
  obtain ⟨b,hb⟩ := h X.snd
  refine ⟨(a:ℂ)+Complex.I*b,?_⟩
  rw [complexGraph_apply,complexGraph_apply,← graphEquiv_multiple,← map_add]
  change graphEquiv s p (WithLp.toLp 2 (Q X.fst,Q X.snd)) = _
  rw [ha,hb]
  rfl

end GsqgSingular.Riesz
