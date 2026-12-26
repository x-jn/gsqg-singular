/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszStabilized

@[expose] public section

/-!
# Reality of every off-axis eigenvalue

Symmetry of the two blocks gives two scalar constraints on the two
real copies of an eigenvector. Positivity of the odd block then
excludes a nonzero imaginary part.
-/

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace GsqgSingular.Riesz
open Hyperplane (Pair Graph FullGraph graphMap graphEquiv)
open Band (Space Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {α L k R ε g c a b : ℝ}
  {H : Operators ν α L k} {X Y : Graph ν} {z : ℂ}

def Coupled (H : Operators ν α L k) (a b : ℝ) (X Y : Graph ν) : Prop :=
  H.generator X = a • X - b • Y ∧ H.generator Y = a • Y + b • X

theorem coupled_iff (H : Operators ν α L k) (s : Scales (α-1) R ε) (p : Profile ε ν)
    (z : ℂ) (V : Pair (Graph ν)) :
    H.complex s p (graphEquiv s p V) = z • graphEquiv s p V ↔
      Coupled H z.re z.im V.fst V.snd := by
  have he := complexGraph_coordinates s p H.generator z V
  rw [spectralShift_apply,doubledShift_apply,Hyperplane.unitI_apply] at he
  unfold Operators.complex
  constructor
  · intro h
    rw [h,sub_self] at he
    have hh := ((graphEquiv s p).injective ((map_zero _).trans he)).symm
    rw [sub_eq_zero] at hh
    have hx := congrArg WithLp.fst hh.symm
    change H.generator V.fst = z.re • V.fst + z.im • -V.snd at hx
    rw [smul_neg,← sub_eq_add_neg] at hx
    exact ⟨hx,congrArg WithLp.snd hh.symm⟩
  rintro ⟨hx,hy⟩
  have hh : Hyperplane.block H.generator H.generator V =
      z.re • V + z.im • (WithLp.toLp 2 (-V.snd,V.fst) : Pair (Graph ν)) := by
    apply pair_ext
    · change H.generator V.fst = z.re • V.fst + z.im • -V.snd
      rw [smul_neg,← sub_eq_add_neg,hx]
    exact hy
  rw [← hh,sub_self,map_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem Coupled.swap (h : Coupled H a b X Y) : Coupled H a (-b) Y X := by
  constructor
  · rw [h.2,neg_smul,sub_neg_eq_add]
  rw [h.1,neg_smul,sub_eq_add_neg]

theorem Coupled.first (h : Coupled H a b X Y) (u : Space ν) :
    k * H.K X.snd u = a*⟪X.fst,u⟫ - b*⟪Y.fst,u⟫ := by
  have hh : k • op H.K X.snd = a • X.fst - b • Y.fst := congrArg WithLp.fst h.1
  rw [← op_inner,← real_inner_smul_left,hh,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left]

theorem Coupled.second (h : Coupled H a b X Y) (u : Space ν) :
    -k * H.A X.fst u = a*⟪X.snd,u⟫ - b*⟪Y.snd,u⟫ := by
  have hh : k • -op H.A X.fst = a • X.snd - b • Y.snd := congrArg WithLp.snd h.1
  rw [← op_inner,neg_mul,← mul_neg,← inner_neg_left,← real_inner_smul_left,hh,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left]

theorem Coupled.real (h : Coupled H a b X Y) (hk : 0 < k) (ha : a ≠ 0)
    (hs : Stabilized H g c) (hc : 0 < c) (hne : X ≠ 0 ∨ Y ≠ 0) :
    b = 0 := by
  by_contra hb
  have h₁ := h.first Y.snd
  have h₂ := h.swap.first X.snd
  have h₃ := h.second Y.fst
  have h₄ := h.swap.second X.fst
  rw [H.K_symm] at h₂
  rw [real_inner_comm Y.fst X.snd,real_inner_comm Y.fst Y.snd] at h₃
  rw [H.A_symm,real_inner_comm X.fst Y.snd,real_inner_comm X.fst X.snd] at h₄
  have hp : ⟪X.fst,X.snd⟫ + ⟪Y.fst,Y.snd⟫ = 0 :=
    (mul_eq_zero.mp (show b*(⟪X.fst,X.snd⟫ + ⟪Y.fst,Y.snd⟫) = 0 by
      linarith only [h₁,h₂,h₃,h₄])).resolve_left hb
  have hq : ⟪X.fst,Y.snd⟫ - ⟪Y.fst,X.snd⟫ = 0 :=
    (mul_eq_zero.mp (show a*(⟪X.fst,Y.snd⟫ - ⟪Y.fst,X.snd⟫) = 0 by
      linarith only [h₁,h₂,h₃,h₄])).resolve_left ha
  have hh : H.K X.snd X.snd + H.K Y.snd Y.snd = 0 := by
    apply (mul_eq_zero.mp (show k*(H.K X.snd X.snd + H.K Y.snd Y.snd)=0 by
      linarith only [h.first X.snd,h.swap.first Y.snd,congrArg (a * ·) hp,congrArg (b * ·) hq]
      )).resolve_left hk.ne'
  have hK := op_coercive hc hs.1
  have hx : X.snd = 0 := by
    by_contra hx
    exact (add_pos_of_pos_of_nonneg (Band.Hilbert.coercive_pos hK hx)
      (Band.Hilbert.coercive_nonneg hK Y.snd)).ne hh.symm
  have hy : Y.snd = 0 := by
    by_contra hy
    exact (add_pos_of_nonneg_of_pos (Band.Hilbert.coercive_nonneg hK X.snd)
      (Band.Hilbert.coercive_pos hK hy)).ne hh.symm
  have he (u : Space ν) : ⟪X.fst,u⟫ = 0 ∧ ⟪Y.fst,u⟫ = 0 := by
    have h₅ := h.first u
    have h₆ := h.swap.first u
    rw [hx,map_zero] at h₅
    rw [hy,map_zero] at h₆
    change k*(0:ℝ) = _ at h₅ h₆
    have hd : a^2+b^2 ≠ 0 := (by positivity : 0 < a^2+b^2).ne'
    constructor
    · exact (mul_eq_zero.mp (show (a^2+b^2)*⟪X.fst,u⟫=0 by
        linarith only [congrArg (a * ·) h₅,congrArg (b * ·) h₆])).resolve_left hd
    exact (mul_eq_zero.mp (show (a^2+b^2)*⟪Y.fst,u⟫=0 by
      linarith only [congrArg (b * ·) h₅,congrArg (a * ·) h₆])).resolve_left hd
  rcases hne with hne|hne
  · exact hne (pair_ext (ext_inner_right ℝ fun u => (he u).1.trans (inner_zero_left _).symm) hx)
  exact hne (pair_ext (ext_inner_right ℝ fun u => (he u).2.trans (inner_zero_left _).symm) hy)

theorem Stabilized.real {H : Operators ν α L k} (h : Stabilized H g c) (hc : 0 < c)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (hk : 0 < k)
    (hz : z.re ≠ 0) (hsp : z ∈ spectrum ℂ (H.complex s p)) : z.im = 0 := by
  obtain ⟨f,hf,he⟩ := (h.alternative hc s p hz).mp hsp
  obtain ⟨V,rfl⟩ := (graphEquiv s p).surjective f
  refine ((coupled_iff H s p z V).mp he).real hk hz h hc ?_
  by_contra! hv
  exact hf (by rw [show V = 0 from pair_ext hv.1 hv.2,map_zero])

end GsqgSingular.Riesz
