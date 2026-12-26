module

public import GsqgSingular.HyperplaneBoundary

@[expose] public section

/-!
# Full graph projections and their bracket kernels

The two real copies of the frozen projection give a complex-linear
operator on the graph space. Prescribing the component on the
growing line is exactly one complex bracket constraint.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter
open scoped ComplexConjugate
open Band (Scales Profile both)

variable {ν : Measure ℝ} {q R ε : ℝ}

theorem graphMap_reflection (s : Scales q R ε) (p : Profile ε ν) (x : Graph ν) :
    ∀ᵐ z ∂both ν, graphMap s p x (-z) = -conj (graphMap s p x z) := by
  apply both_pair.mpr
  filter_upwards [both_pair.mp (graphMap_ae s p x)] with z hz
  constructor
  · rw [hz.1,hz.2,Band.parity_neg]
  · rw [neg_neg,hz.1,hz.2,Band.parity_neg,map_neg,starRingEnd_self_apply,neg_neg]

theorem graphBracket_sub (s : Scales q R ε) (p : Profile ε ν) (y f g : FullGraph ν) :
    graphBracket s p y (f - g) = graphBracket s p y f - graphBracket s p y g := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [mul_sub,← graphBracket_inner,← graphBracket_inner,← graphBracket_inner,inner_sub_right]

theorem graphBracket_real (s : Scales q R ε) (p : Profile ε ν) (y x : Graph ν) :
    graphBracket s p (graphMap s p y) (graphMap s p x) =
      Complex.mk 0 (-bracket (pairRotation _) y x) := by
  rw [← graphEquiv_realCopy,← graphEquiv_realCopy,graphBracket_pair,realCopy_trace]
  change Complex.mk (inner ℝ ((pairRotation _).op y) (0 : Graph ν)) _ = _
  rw [inner_zero_right]
  rfl

def graphProjection (s : Scales q R ε) (p : Profile ε ν) (P : Graph ν →L[ℝ] Graph ν) :
    FullGraph ν →L[ℝ] FullGraph ν :=
  (graphEquiv s p).toContinuousLinearMap.comp ((block P P).comp
    (graphEquiv s p).symm.toContinuousLinearMap)

theorem graphProjection_apply (s : Scales q R ε) (p : Profile ε ν)
    (P : Graph ν →L[ℝ] Graph ν) (X : Pair (Graph ν)) :
    graphProjection s p P (graphEquiv s p X) = graphEquiv s p (block P P X) := by
  change graphEquiv s p (block P P ((graphEquiv s p).symm (graphEquiv s p X))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem graphProjection_real (s : Scales q R ε) (p : Profile ε ν)
    (P : Graph ν →L[ℝ] Graph ν) (x : Graph ν) :
    graphProjection s p P (graphMap s p x) = graphMap s p (P x) := by
  rw [← graphEquiv_realCopy,graphProjection_apply]
  change graphEquiv s p (WithLp.toLp 2 (P x,P 0)) = _
  rw [map_zero]
  exact graphEquiv_realCopy s p _

theorem graphProjection_I (s : Scales q R ε) (p : Profile ε ν)
    (P : Graph ν →L[ℝ] Graph ν) (f : FullGraph ν) :
    graphProjection s p P (Complex.I • f) = Complex.I • graphProjection s p P f := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  rw [← graphEquiv_I,graphProjection_apply,graphProjection_apply,← graphEquiv_I,
    unitI_apply,unitI_apply]
  change graphEquiv s p (WithLp.toLp 2 (P (-X.snd),P X.fst)) =
    graphEquiv s p (WithLp.toLp 2 (-(P X.snd),P X.fst))
  rw [map_neg]

theorem graphProjection_smul (s : Scales q R ε) (p : Profile ε ν)
    (P : Graph ν →L[ℝ] Graph ν) (c : ℂ) (f : FullGraph ν) :
    graphProjection s p P (c • f) = c • graphProjection s p P f := by
  have he (z : ℂ) (x : FullGraph ν) :
      z • x = z.re • x + z.im • (Complex.I • x) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul,← add_smul]
    exact congrArg (fun u : ℂ => u • x) (Complex.re_add_im z).symm
  rw [he c f,map_add,map_smul,map_smul,graphProjection_I,← he]

variable {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}

theorem graphProjection_ker (s : Scales q R ε) (p : Profile ε ν)
    (hP : ∀ x, P x = 0 ↔ bracket (pairRotation _) Y x = 0) (f : FullGraph ν) :
    graphProjection s p P f = 0 ↔ graphBracket s p (graphMap s p Y) f = 0 := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  rw [graphProjection_apply,← graphEquiv_realCopy,graphBracket_pair,realCopy_trace,
    complexTrace_eq,Complex.zero_im,Complex.zero_re,neg_zero,← hP,← hP]
  have hi := (graphEquiv s p).injective
  constructor
  · intro h
    have he := hi (h.trans (map_zero _).symm)
    exact ⟨congrArg WithLp.fst he,congrArg WithLp.snd he⟩
  rintro ⟨hx,hy⟩
  change graphEquiv s p (WithLp.toLp 2 (P X.fst,P X.snd)) = 0
  rw [hx,hy]
  exact map_zero _

theorem graphProjection_terminal (s : Scales q R ε) (p : Profile ε ν)
    (hP : ∀ x, P x = 0 ↔ bracket (pairRotation _) Y x = 0)
    {g : FullGraph ν} (hg : graphProjection s p P g = g) (f : FullGraph ν) :
    graphProjection s p P f = g ↔
      graphBracket s p (graphMap s p Y) f = graphBracket s p (graphMap s p Y) g := by
  have he := graphProjection_ker s p hP (f-g)
  rwa [map_sub,hg,sub_eq_zero,graphBracket_sub,sub_eq_zero] at he

end GsqgSingular.Hyperplane
