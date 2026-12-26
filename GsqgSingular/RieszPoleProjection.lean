/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPoleSplit
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

/-!
# A bounded spectral projection and reduced inverse

The shifted range is not assumed closed. A bounded orthogonal projection
onto the kernel makes the shift bijective. The bounded inverse theorem
gives the oblique projection along the range.
-/

noncomputable section
namespace GsqgSingular.Riesz

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {S A P Q G R : F →L[ℂ] F} {z : ℂ}

def Residue (A P R : F →L[ℂ] F) : Prop :=
  P*P = P ∧ A*P = 0 ∧ P*A = 0 ∧ R*P = 0 ∧ P*R = 0 ∧
  A*R = 1-P ∧ R*A = 1-P

theorem shift_bijective (hs : SimpleEigen S z) (hp : SplitShift S z)
    (hq : ∀ x, spectralShift S z (Q x) = 0)
    (hi : ∀ x, spectralShift S z x = 0 → Q x = x) :
    Function.Bijective (spectralShift S z + Q) := by
  let A := spectralShift S z
  have inj (x : F) (hx : (A+Q) x = 0) : x = 0 := by
    change A x + Q x = 0 at hx
    have he : S (Q x) = z • Q x := by
      have h := hq x
      rw [spectralShift_apply,sub_eq_zero] at h
      exact h.symm
    have hj : A (-x) = Q x := by rw [map_neg,neg_eq_iff_add_eq_zero.mpr hx]
    have hz := hs.2 (Q x) (-x) he hj
    rw [hz,add_zero] at hx
    exact (hi x hx).symm.trans hz
  refine ⟨fun x y h => sub_eq_zero.mp (inj _ (by rw [map_sub,h,sub_self])),?_⟩
  intro f
  obtain ⟨u,v,hu,rfl⟩ := hp f
  refine ⟨u+(v-Q v),?_⟩
  change spectralShift S z (u+(v-Q v)) + Q (u+(v-Q v)) = _
  rw [map_add,map_add,map_sub,map_sub,hu,hq,hi u hu,
    hi _ (hq v)]
  abel

theorem residue_of_shift (hq : A*Q = 0) (hqq : Q*Q = Q)
    (hg : (A+Q)*G = 1) (hg' : G*(A+Q) = 1) : Residue A (Q*G) ((1-Q*G)*G) := by
  let P := Q*G
  have h₁ : G*Q = Q := by
    calc
      G*Q = G*((A+Q)*Q) := by rw [add_mul,hq,hqq,zero_add]
      _ = Q := by rw [← mul_assoc,hg',one_mul]
  have h₂ : A*G = 1-P := eq_sub_of_add_eq (by unfold P; rw [← add_mul,hg])
  have h₃ : G*A = 1-Q := eq_sub_of_add_eq (by rw [mul_add,h₁] at hg'; exact hg')
  have h₄ : P*Q = Q := by unfold P; rw [mul_assoc,h₁,hqq]
  have h₆ : P*P = P := by
    change P*(Q*G) = Q*G
    rw [← mul_assoc,h₄]
  have h₇ : A*P = 0 := by unfold P; rw [← mul_assoc,hq,zero_mul]
  have h₈ : P*A = 0 := by unfold P; rw [mul_assoc,h₃,mul_sub,mul_one,hqq,sub_self]
  change Residue A P ((1-P)*G)
  refine ⟨h₆,h₇,h₈,?_,?_,?_,?_⟩
  · have hp : G*P = P := by unfold P; rw [← mul_assoc,h₁]
    rw [mul_assoc,hp,sub_mul,one_mul,h₆,sub_self]
  · rw [← mul_assoc,mul_sub,mul_one,h₆,sub_self,zero_mul]
  · rw [← mul_assoc,mul_sub,mul_one,h₇,sub_zero,h₂]
  rw [mul_assoc,h₃,mul_sub,mul_one,sub_mul,one_mul,h₄,sub_self,sub_zero]

theorem residue_exists [CompleteSpace F] (hs : SimpleEigen S z) (hp : SplitShift S z) :
    ∃ P R, Residue (spectralShift S z) P R := by
  let A := spectralShift S z
  let Q := A.ker.starProjection
  have hq (x : F) : A (Q x) = 0 := A.ker.starProjection_apply_mem x
  have hi (x : F) (hx : A x = 0) : Q x = x := A.ker.starProjection_eq_self_iff.mpr hx
  have h := ContinuousLinearMap.isUnit_iff_bijective.mpr (shift_bijective hs hp hq hi)
  let G : F →L[ℂ] F := ↑(h.unit⁻¹)
  have h₁ : (A+Q)*G = 1 := h.unit.mul_inv
  have h₂ : G*(A+Q) = 1 := h.unit.inv_mul
  have h₃ : A*Q = 0 := ContinuousLinearMap.ext hq
  have h₄ : Q*Q = Q := ContinuousLinearMap.ext fun x => hi _ (hq x)
  exact ⟨_,_,residue_of_shift h₃ h₄ h₁ h₂⟩

theorem Residue.range (h : Residue A P R) (x : F) : P x = x ↔ A x = 0 := by
  constructor
  · intro hx
    rw [← hx]
    exact DFunLike.congr_fun h.2.1 x
  intro hx
  have hm : R (A x) = x - P x := DFunLike.congr_fun h.2.2.2.2.2.2 x
  rw [hx,map_zero] at hm
  exact (sub_eq_zero.mp hm.symm).symm

theorem Residue.rank_one (h : Residue (spectralShift S z) P R) (he : Eigenline S z) :
    ∃ x ≠ 0, P x = x ∧ ∀ y, ∃ c : ℂ, P y = c • x := by
  obtain ⟨x,hx,he₁,he₂⟩ := he
  refine ⟨x,hx,(h.range x).mpr (by rw [spectralShift_apply,he₁,sub_self]),fun y => ?_⟩
  have hh : spectralShift S z (P y) = 0 := DFunLike.congr_fun h.2.1 y
  rw [spectralShift_apply,sub_eq_zero] at hh
  exact he₂ _ hh.symm

end GsqgSingular.Riesz
