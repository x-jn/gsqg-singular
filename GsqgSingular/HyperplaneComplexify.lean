module

public import GsqgSingular.HyperplaneIsotropic
public import GsqgSingular.HyperplaneEquation

@[expose] public section

/-! # The complexification of the real Hamiltonian system -/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open Band (Scales Profile)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a t b N : ℝ}

def doubleRotation (J : Rotation E) : Rotation (Pair E) where
  op := block J.op J.op
  sq x := by
    change WithLp.toLp 2 (J.op (J.op x.fst),J.op (J.op x.snd)) = -x
    rw [J.sq,J.sq]
    rfl
  skew x y := by
    change ⟪J.op x.fst,y.fst⟫ + ⟪J.op x.snd,y.snd⟫ =
      -(⟪x.fst,J.op y.fst⟫ + ⟪x.snd,J.op y.snd⟫)
    rw [J.skew,J.skew,neg_add]

def unitI (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Rotation (Pair E) where
  op := -(pairRotation E).op
  sq x := by
    change -(pairRotation E).op (-(pairRotation E).op x) = -x
    rw [map_neg,(pairRotation E).sq,neg_neg]
  skew x y := by
    change ⟪-(pairRotation E).op x,y⟫ = -⟪x,-(pairRotation E).op y⟫
    rw [inner_neg_left,inner_neg_right,(pairRotation E).skew]

theorem unitI_apply (x : Pair E) :
    (unitI E).op x = WithLp.toLp 2 (-x.snd,x.fst) := by
  change WithLp.toLp 2 (-x.snd,- -x.fst) = _
  rw [neg_neg]

def realCopy (x : E) : Pair E := WithLp.toLp 2 (x,0)

theorem realCopy_trace (J : Rotation E) (y : E) (x : Pair E) :
    hBracket (doubleRotation J) (unitI E) (realCopy y) x = complexTrace J y x := by
  rw [hBracket,unitI_apply]
  change Complex.mk (⟪J.op (-0),x.fst⟫ + ⟪J.op y,x.snd⟫)
    (-(⟪J.op y,x.fst⟫ + ⟪J.op 0,x.snd⟫)) = _
  simp only [neg_zero,map_zero,inner_zero_left,zero_add,add_zero]
  rfl

theorem realCopy_isotropic (J : Rotation E) (y : E) :
    hBracket (doubleRotation J) (unitI E) (realCopy y) (realCopy y) = 0 := by
  rw [realCopy_trace,complexTrace_eq]
  change bracket J y y = -0 ∧ ⟪J.op y,(0:E)⟫ = 0
  rw [bracket_self,inner_zero_right,neg_zero]
  exact ⟨rfl,rfl⟩

namespace Evolution

def complexified (S : Evolution E a t b) : Evolution (Pair E) a t b where
  J := doubleRotation S.J
  κ := S.κ
  H r := block (S.H r) (S.H r)
  contκ := S.contκ
  contH := block_continuousOn S.contH S.contH
  symm r hr := block_symmetric (S.symm r hr) (S.symm r hr)
  decreasing := block_decreasing S.decreasing S.decreasing

theorem complexified_A (S : Evolution E a t b) (r : ℝ) :
    S.complexified.A r = S.doubled r := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem compatible (S : Evolution E a t b) : Compatible S.complexified (unitI E) where
  commJ x := by
    rw [unitI_apply,unitI_apply]
    change WithLp.toLp 2 (-S.J.op x.snd,S.J.op x.fst) =
      WithLp.toLp 2 (S.J.op (-x.snd),S.J.op x.fst)
    rw [map_neg]
  commH r _ x := by
    rw [unitI_apply,unitI_apply]
    change WithLp.toLp 2 (-S.H r x.snd,S.H r x.fst) =
      WithLp.toLp 2 (S.H r (-x.snd),S.H r x.fst)
    rw [map_neg]

variable {S : Evolution E a t b}

theorem Bounds.complexified (h : S.Bounds N) : S.complexified.Bounds N := by
  refine ⟨h.pos,h.one,?_,fun r hr => block_norm (h.normH r hr) (h.normH r hr)⟩
  intro r hr
  rw [S.complexified_A]
  exact block_norm (h.normA r hr) (h.normA r hr)

theorem NonnegOnPlane.complexified {y : E} (h : S.NonnegOnPlane t y) :
    S.complexified.NonnegOnComplexPlane (unitI E) t (realCopy y) := by
  intro x hx
  change hBracket (doubleRotation S.J) _ _ _ = 0 at hx
  rw [realCopy_trace,complexTrace_eq,Complex.zero_im,neg_zero,Complex.zero_re] at hx
  exact add_nonneg (h _ hx.1) (h _ hx.2)

end Evolution

variable {ν : Measure ℝ} {q R ε : ℝ}

theorem graphEquiv_I (s : Scales q R ε) (p : Profile ε ν) (X : Pair (Graph ν)) :
    graphEquiv s p ((unitI _).op X) = Complex.I • graphEquiv s p X := by
  rw [unitI_apply]
  change graphMap s p (-X.snd) + Complex.I • graphMap s p X.fst =
    Complex.I • (graphMap s p X.fst + Complex.I • graphMap s p X.snd)
  rw [map_neg,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,add_comm]

theorem graphEquiv_realCopy (s : Scales q R ε) (p : Profile ε ν) (X : Graph ν) :
    graphEquiv s p (realCopy X) = graphMap s p X := by
  change graphMap s p X + Complex.I • graphMap s p 0 = _
  rw [map_zero,smul_zero,add_zero]

end GsqgSingular.Hyperplane
