module

public import GsqgSingular.HyperplaneGraphSelection

@[expose] public section

/-!
# The bracket in the physical graph coordinates

The flat operation is multiplication by the sign of the strip. The
factor two in the inner product records that the reference energy
is computed on just one strip.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Filter
open scoped ComplexConjugate
open Band (Scales Profile both parity)

variable {ν : Measure ℝ} {q R ε : ℝ}

def graphFlat (s : Scales q R ε) (p : Profile ε ν) : FullGraph ν →L[ℝ] FullGraph ν :=
  (graphEquiv s p).toContinuousLinearMap.comp
    (((unitI _).op.comp (doubleRotation (pairRotation _)).op).comp
      (graphEquiv s p).symm.toContinuousLinearMap)

theorem graphFlat_apply (s : Scales q R ε) (p : Profile ε ν) (X : Pair (Graph ν)) :
    graphFlat s p (graphEquiv s p X) =
      Complex.I • graphEquiv s p ((doubleRotation (pairRotation _)).op X) := by
  change graphEquiv s p ((unitI _).op ((doubleRotation (pairRotation _)).op
    ((graphEquiv s p).symm (graphEquiv s p X)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,graphEquiv_I]

theorem graphFlat_real (s : Scales q R ε) (p : Profile ε ν) (x : Graph ν) :
    graphFlat s p (graphMap s p x) = Complex.I • graphMap s p ((pairRotation _).op x) := by
  rw [← graphEquiv_realCopy,graphFlat_apply]
  change Complex.I • graphEquiv s p
    (WithLp.toLp 2 ((pairRotation _).op x,(pairRotation _).op 0)) = _
  rw [map_zero]
  exact congrArg (fun u => Complex.I • u) (graphEquiv_realCopy s p _)

theorem graphFlat_norm (s : Scales q R ε) (p : Profile ε ν) (f : FullGraph ν) :
    ‖graphFlat s p f‖ = ‖f‖ := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  rw [graphFlat_apply,norm_smul,Complex.norm_I,one_mul,graphEquiv_norm,Rotation.norm,
    graphEquiv_norm]

private theorem parity_flat {z : ℝ} (hz : z ≠ 0) (x : Graph ν)
    (hx : (-x.fst : Band.Space ν) |z| = -(x.fst |z|)) :
    Complex.I * parity ((pairRotation _).op x).fst ((pairRotation _).op x).snd z =
      (Real.sign z : ℂ) * parity x.fst x.snd z := by
  change Complex.I * parity x.snd (-x.fst) z = _
  rw [parity,parity,hx]
  rcases hz.lt_or_gt with hn | hp
  · apply Complex.ext <;> simp [Real.sign_of_neg hn]
  · apply Complex.ext <;> simp [Real.sign_of_pos hp]

theorem graphFlat_ae (s : Scales q R ε) (p : Profile ε ν) (f : FullGraph ν) :
    ∀ᵐ z ∂both ν, graphFlat s p f z = (Real.sign z : ℂ) * f z := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  let Z := (doubleRotation (pairRotation _)).op X
  have hn : ∀ᵐ z ∂both ν, z ≠ 0 := by
    have h : ∀ᵐ z ∂ν, 0 < z := by
      filter_upwards [p.strip] with z hz
      linarith only [(s.point hz).1]
    filter_upwards [both_abs s p h] with z hz
    exact abs_pos.mp hz
  have h₁ := both_abs s p (Lp.coeFn_neg X.fst.fst)
  have h₂ := both_abs s p (Lp.coeFn_neg X.snd.fst)
  rw [graphFlat_apply]
  filter_upwards [hn,h₁,h₂,Lp.coeFn_smul Complex.I (graphEquiv s p Z),pairGraph_ae s p X,
    pairGraph_ae s p Z] with z hz h₁' h₂' hi hx hZ
  change (Complex.I • graphEquiv s p Z) z = (Real.sign z : ℂ) * pairGraph s p X z
  rw [hi,Pi.smul_apply,smul_eq_mul,hx]
  change Complex.I * pairGraph s p Z z = _
  rw [hZ,mul_add]
  change Complex.I * parity ((pairRotation _).op X.fst).fst ((pairRotation _).op X.fst).snd z +
    Complex.I * (Complex.I * parity ((pairRotation _).op X.snd).fst
      ((pairRotation _).op X.snd).snd z) = _
  rw [parity_flat hz X.fst h₁',parity_flat hz X.snd h₂']
  ring

theorem graphFlat_smul (s : Scales q R ε) (p : Profile ε ν) (c : ℂ) (f : FullGraph ν) :
    graphFlat s p (c • f) = c • graphFlat s p f := by
  apply Lp.ext
  filter_upwards [graphFlat_ae s p (c • f),Lp.coeFn_smul c f,
    Lp.coeFn_smul c (graphFlat s p f),graphFlat_ae s p f] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h₄,mul_left_comm]

theorem graphFlat_sq (s : Scales q R ε) (p : Profile ε ν) (f : FullGraph ν) :
    graphFlat s p (graphFlat s p f) = f := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  rw [graphFlat_apply,graphFlat_smul,graphFlat_apply,Rotation.sq,map_neg,smul_smul,
    Complex.I_mul_I,neg_one_smul,neg_neg]

theorem graphEquiv_inner_re (s : Scales q R ε) (p : Profile ε ν) (X Y : Pair (Graph ν)) :
    (inner ℂ (graphEquiv s p X) (graphEquiv s p Y)).re = 2 * inner ℝ X Y := by
  have h := @norm_add_sq ℂ _ _ _ _ (graphEquiv s p X) (graphEquiv s p Y)
  rw [← map_add,graphEquiv_norm,graphEquiv_norm,graphEquiv_norm,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),norm_add_sq_real] at h
  change _ = _ + 2 * (inner ℂ (graphEquiv s p X) (graphEquiv s p Y)).re + _ at h
  linarith only [h]

/-- In particular the graph bracket does not depend on any of the
bounds used to establish the equivalence of the two coordinates. -/
theorem graphBracket_inner (s : Scales q R ε) (p : Profile ε ν) (y x : FullGraph ν) :
    inner ℂ (graphFlat s p y) x = 2 * graphBracket s p y x := by
  obtain ⟨Y,rfl⟩ := (graphEquiv s p).surjective y
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective x
  let J := doubleRotation (pairRotation (Band.Space ν))
  let I := unitI (Graph ν)
  have hc : I.op (J.op Y) = J.op (I.op Y) := by
    unfold I
    rw [unitI_apply,unitI_apply]
    change WithLp.toLp 2 (-((pairRotation _).op Y.snd),(pairRotation _).op Y.fst) =
      WithLp.toLp 2 ((pairRotation _).op (-Y.snd),(pairRotation _).op Y.fst)
    rw [map_neg]
  have hr := graphEquiv_inner_re s p (I.op (J.op Y)) X
  rw [show graphEquiv s p (I.op (J.op Y)) = Complex.I • graphEquiv s p (J.op Y) from
    graphEquiv_I s p _,hc] at hr
  have hi := graphEquiv_inner_re s p (J.op Y) X
  rw [graphFlat_apply,graphBracket_pair]
  change inner ℂ (Complex.I • graphEquiv s p (J.op Y)) (graphEquiv s p X) =
    2 * Complex.mk (inner ℝ (J.op (I.op Y)) X) (-(inner ℝ (J.op Y) X))
  apply Complex.ext
  · simpa using hr
  · rw [inner_smul_left]
    change (conj Complex.I * inner ℂ (graphEquiv s p (J.op Y)) (graphEquiv s p X)).im = _
    simp [hi]
    ring

theorem graphBracket_flat (s : Scales q R ε) (p : Profile ε ν) (c : ℂ) (y : FullGraph ν) :
    2 * graphBracket s p y (c • graphFlat s p y) = c * (‖y‖ : ℂ) ^ 2 := by
  rw [← graphBracket_inner,inner_smul_right,inner_self_eq_norm_sq_to_K,graphFlat_norm]
  rfl

theorem graphBracket_flat_injective (s : Scales q R ε) (p : Profile ε ν)
    {y : FullGraph ν} (hy : y ≠ 0) {c d : ℂ}
    (h : graphBracket s p y (c • graphFlat s p y) = graphBracket s p y (d • graphFlat s p y)) :
    c = d := by
  have hs : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  exact mul_right_cancel₀ (pow_ne_zero 2 hs)
    (by rw [← graphBracket_flat s p c y,← graphBracket_flat s p d y,h])

end GsqgSingular.Hyperplane
